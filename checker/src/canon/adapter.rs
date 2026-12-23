//! The one place where the evaluator reads the kernel's syntax
//! (agreed with the checker's thread: match on Coh, Opq, Var and Lvl, and
//! route every other term former through `view`). When the term formers
//! of syntax.rs change, this file is what changes.

use crate::check::Checker;
use crate::syntax::{OpqId, Tm, TmId};

/// What the evaluator needs to know about a term's head.
#[derive(Clone, Debug)]
pub enum View {
    /// a variable of the ambient context: a neutral value
    Var,
    /// a coherence application: head and full argument list
    Coh(crate::syntax::HeadId, Vec<TmId>),
    /// an opaque head (a `via` head, its (coh-β), or an opaque definition)
    Opq(OpqId, Vec<TmId>),
    /// every other former: not evaluated yet (kept as it is, as B1 asks
    /// of cells; the clauses for first and last structures go here)
    Other,
}

pub fn view(ck: &Checker, t: TmId) -> View {
    match ck.st.tmd(t).clone() {
        Tm::Var(_) | Tm::Lvl(_) => View::Var,
        Tm::Coh(h, a) => View::Coh(h, a),
        Tm::Opq(o, a) => View::Opq(o, a),
        _ => View::Other,
    }
}

/// Rebuild a term with the same head and new arguments.
pub fn rebuild(ck: &mut Checker, t: TmId, args: Vec<TmId>) -> TmId {
    match ck.st.tmd(t).clone() {
        Tm::Coh(h, _) => ck.st.tm(Tm::Coh(h, args)),
        Tm::Opq(o, _) => ck.st.tm(Tm::Opq(o, args)),
        _ => t,
    }
}
