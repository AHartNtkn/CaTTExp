//! Pasting contexts (spec §1.3).

use crate::syntax::*;

/// Γ ⊢ps on a closed context, Finster–Mimram's judgment, left to right.
pub fn is_pasting(st: &Store, c: CtxId) -> Result<(), String> {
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
