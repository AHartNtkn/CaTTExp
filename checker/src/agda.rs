//! Export every coherence head of a run to Agda, for the cross-check of the
//! native 𝔉 port against the certified checker (ledger S62(b)).
//!
//! Each head coh_{Θ, t →_A u} becomes a pair of top-level Agda definitions
//! (its context and type, in de Bruijn levels, nested heads by name), and two
//! claims are emitted, each proved by `refl` (that is, by evaluation):
//!
//!   * `SV.sideG Θ A t u ≡ b`, where b is this checker's verdict on the side
//!     condition alone and SV = `Gray/SupportG ∅ ccV` (the variable-form
//!     coherence case of spec ch. 2, nested coherence-case cohs read as
//!     identities, closure-form operation case; `CohCaseVarSound.soundV`);
//!   * `is-just (V.infer Θ (coh Θ (arr A t u) id)) ≡ b′`, where V is
//!     CheckWith at SV.sideG and b′ is this checker's verdict on the whole
//!     head (pasting, well-formedness and side condition). For b′ = true the
//!     `just` carries a typing derivation, so the head is certified.
//!
//! Marks play no part in the side condition, so they are not exported.

use crate::check::Checker;
use crate::pasting;
use crate::syntax::*;
use std::collections::HashMap;
use std::fmt::Write;

pub struct Export {
    defs: String,
    claims: String,
    done: HashMap<(String, HeadId), String>,
    pub n_heads: usize,
    pub n_accepted: usize,
}

impl Export {
    pub fn new() -> Export {
        Export { defs: String::new(), claims: String::new(), done: HashMap::new(), n_heads: 0, n_accepted: 0 }
    }

    fn tm(&mut self, ck: &mut Checker, prefix: &str, t: TmId) -> Result<String, String> {
        match ck.st.tmd(t).clone() {
            Tm::Lvl(i) => Ok(format!("(var {})", i)),
            Tm::Coh(h, args) => {
                let n = self.head(ck, prefix, h, false)?;
                let mut s = String::from("⟨⟩");
                for a in args {
                    let x = self.tm(ck, prefix, a)?;
                    s = format!("({} ,ₛ {})", s, x);
                }
                Ok(format!("(coh {n}-Θ {n}-A {s})"))
            }
            _ => Err("not a pure coherence term".into()),
        }
    }

    fn ty(&mut self, ck: &mut Checker, prefix: &str, a: TyId) -> Result<String, String> {
        match ck.st.tyd(a).clone() {
            Ty::Star => Ok("⋆".into()),
            Ty::Arr(b, t, u) => {
                let b = self.ty(ck, prefix, b)?;
                let t = self.tm(ck, prefix, t)?;
                let u = self.tm(ck, prefix, u)?;
                Ok(format!("(arr {} {} {})", b, t, u))
            }
        }
    }

    /// Emit the definitions of head h (and of every head it mentions) and,
    /// when `claim`, its two claims. Returns its Agda name.
    pub fn head(&mut self, ck: &mut Checker, prefix: &str, h: HeadId, claim: bool) -> Result<String, String> {
        let name = match self.done.get(&(prefix.to_string(), h)) {
            Some(n) => n.clone(),
            None => {
                let hd = ck.st.heads.get(h).clone();
                let es = ck.st.ctxs.get(hd.ctx).clone();
                let mut ctx = String::from("ε");
                for e in &es {
                    let a = self.ty(ck, prefix, e.ty)?;
                    ctx = format!("({} ▸ {})", ctx, a);
                }
                let ty = self.ty(ck, prefix, hd.ty)?;
                let n = format!("{}h{}", prefix, h);
                writeln!(self.defs, "{n}-Θ : Ctx\n{n}-Θ = {ctx}\n{n}-A : Ty\n{n}-A = {ty}\n").unwrap();
                self.done.insert((prefix.to_string(), h), n.clone());
                n
            }
        };
        if claim {
            let hd = ck.st.heads.get(h).clone();
            let (a, t, u) = match ck.st.tyd(hd.ty).clone() {
                Ty::Arr(a, t, u) => (a, t, u),
                _ => return Err("a coherence's type must be an arrow type".into()),
            };
            let side = ck.gray.side(&ck.st, h)?.is_some();
            let ps = pasting::is_pasting(&ck.st, hd.ctx).is_ok();
            // well-formedness of the head's type over Θ, as the checker sees it
            let wf = ck.head_type_wf(h);
            let whole = side && ps && wf;
            let (a, t, u) = (self.ty(ck, prefix, a)?, self.tm(ck, prefix, t)?, self.tm(ck, prefix, u)?);
            let label = ck.st.head_names.get(&h).cloned().unwrap_or_default();
            let len = ck.st.ctxs.get(hd.ctx).len();
            let mut id = String::from("⟨⟩");
            for i in 0..len {
                id = format!("({} ,ₛ var {})", id, i);
            }
            writeln!(
                self.claims,
                "-- {label}\n_ : SV.sideG {name}-Θ {a} {t} {u} ≡ {}\n_ = refl\n_ : is-just (V.infer {name}-Θ (coh {name}-Θ {name}-A {id})) ≡ {}\n_ = refl\n",
                side, whole
            )
            .unwrap();
            self.n_heads += 1;
            if whole {
                self.n_accepted += 1;
            }
        }
        Ok(name)
    }

    pub fn module(&self, name: &str, sources: &[String]) -> String {
        let mut s = String::new();
        writeln!(s, "------------------------------------------------------------------------").unwrap();
        writeln!(s, "-- Generated by `kcheck --agda` from:").unwrap();
        for f in sources {
            writeln!(s, "--   {}", f).unwrap();
        }
        writeln!(s, "-- Cross-check of the native 𝔉 port (checker/) against the certified").unwrap();
        writeln!(s, "-- checker at SupportG ∅ ccV's sideG: {} heads, {} accepted. Every claim is the", self.n_heads, self.n_accepted).unwrap();
        writeln!(s, "-- native checker's verdict, proved by evaluation. Do not edit.").unwrap();
        writeln!(s, "------------------------------------------------------------------------").unwrap();
        writeln!(s, "module {} where\n", name).unwrap();
        writeln!(s, "open import CaTTExp.Prelude").unwrap();
        writeln!(s, "open import CaTTExp.Gray.Pure hiding (infer)").unwrap();
        writeln!(s, "open import CaTTExp.Gray.CohCaseVarSound using (ccV)").unwrap();
        writeln!(s, "import CaTTExp.Gray.SupportG ∅ ccV as SV").unwrap();
        writeln!(s, "import CaTTExp.CheckWith ∅ SV.sideG as V\n").unwrap();
        s.push_str(&self.defs);
        s.push_str(&self.claims);
        s
    }
}
