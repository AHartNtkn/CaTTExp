//! Pasting contexts (spec §1.3). The entries may be listed in any order in
//! which each follows the variables of its type (sheet §5; `pasting` in
//! `rocq/Kernel/Coherence.v` asks for a tree up to a permutation).

use crate::fxmap::{HashMap, New};
use crate::syntax::*;

/// Γ ⊢ps on a closed context: in the order of the rules, or in another one
pub fn is_pasting(st: &Store, c: CtxId) -> Result<(), String> {
    in_rule_order(st, c).or_else(|e| if any_order(st, c) { Ok(()) } else { Err(format!("no order of its entries is one. In the order listed, {}", e)) })
}

/// The entries are those of a globular pasting context, in some order. The
/// entries of one type A form a chain y₀, …, y_r: each yᵢ → yᵢ₊₁ over A is the
/// type of some entry, no other type over A is, and the same holds of those.
fn any_order(st: &Store, c: CtxId) -> bool {
    let es = st.ctxs.get(c);
    if es.is_empty() {
        return false;
    }
    let mut of: HashMap<TyId, Vec<u32>> = HashMap::new();
    let mut over: HashMap<TyId, Vec<(TyId, u32, u32)>> = HashMap::new();
    for (i, e) in es.iter().enumerate() {
        let own = of.entry(e.ty).or_default();
        own.push(i as u32);
        let new = own.len() == 1;
        match st.tyd(e.ty) {
            Ty::Star => {}
            Ty::Arr(a, s, t) => match (st.tmd(*s), st.tmd(*t)) {
                // each entry follows the variables of its type
                (Tm::Lvl(s), Tm::Lvl(t)) if (*s as usize) < i && (*t as usize) < i => {
                    if new {
                        over.entry(*a).or_default().push((e.ty, *s, *t));
                    }
                }
                _ => return false,
            },
            _ => return false,
        }
    }
    let mut todo: Vec<TyId> = of.keys().copied().filter(|&a| matches!(st.tyd(a), Ty::Star)).collect();
    let mut seen = 0;
    while let Some(a) = todo.pop() {
        let Some(own) = of.get(&a) else { return false };
        let steps = over.get(&a).map(|v| v.as_slice()).unwrap_or(&[]);
        let Some(ch) = chain(own, steps.iter().map(|&(_, s, t)| (s, t))) else { return false };
        seen += ch.len();
        todo.extend(steps.iter().map(|&(b, _, _)| b));
    }
    // what was not reached lies over a type without entries
    seen == es.len()
}

/// The points in the order of the steps, if these form one chain through all
pub fn chain(points: &[u32], steps: impl Iterator<Item = (u32, u32)>) -> Option<Vec<u32>> {
    let mut next: HashMap<u32, u32> = HashMap::new();
    let mut prev: HashMap<u32, u32> = HashMap::new();
    for (s, t) in steps {
        if !points.contains(&s) || !points.contains(&t) || next.insert(s, t).is_some() || prev.insert(t, s).is_some() {
            return None;
        }
    }
    let mut x = *points.iter().find(|x| !prev.contains_key(x))?;
    let mut out = vec![x];
    while let Some(&y) = next.get(&x) {
        out.push(y);
        x = y;
    }
    (out.len() == points.len()).then_some(out)
}

/// Finster–Mimram's judgment, left to right
fn in_rule_order(st: &Store, c: CtxId) -> Result<(), String> {
    let es = st.ctxs.get(c);
    if es.is_empty() || !matches!(st.tyd(es[0].ty), Ty::Star) {
        return Err("a pasting context starts with an object".into());
    }
    if es.len() % 2 == 0 {
        return Err("a pasting context has an odd number of entries".into());
    }
    let mut cur: u32 = 0;
    let mut i = 1;
    while i < es.len() {
        let b = es[i].ty;
        // descend with (psd) until the dangling variable's type is b
        loop {
            let ct = es[cur as usize].ty;
            if ct == b {
                break;
            }
            match st.tyd(ct) {
                Ty::Multi(..) | Ty::Eqv(..) | Ty::Gap(..) => return Err("multimap or ≡-type in a pasting context".into()),
                Ty::Arr(_, _, t) => match st.tmd(*t) {
                    Tm::Lvl(j) => cur = *j,
                    _ => return Err("boundary is not a variable".into()),
                },
                Ty::Star => {
                    return Err(format!("entry {} cannot be attached: its type matches no target on the dangling chain", i))
                }
            }
        }
        let f = &es[i + 1];
        match st.tyd(f.ty) {
            Ty::Arr(a, s, t)
                if *a == b
                    && matches!(st.tmd(*s), Tm::Lvl(j) if *j == cur)
                    && matches!(st.tmd(*t), Tm::Lvl(j) if *j == i as u32) => {}
            _ => return Err(format!("entry {} must go from the dangling variable to entry {}", i + 1, i)),
        }
        cur = (i + 1) as u32;
        i += 2;
    }
    Ok(())
}
