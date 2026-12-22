(* Raw syntax of CaTT (port of Syntax.agda, Signature.agda). *)
From Stdlib Require Import NArith List Bool Lia.
Import ListNotations.
Open Scope N_scope.

Inductive ty (K : Type) :=
| star | arr (A : ty K) (t u : tm K)
with tm (K : Type) :=
| var (i : N) | coh (G : ctx K) (A : ty K) (s : sub K) | cst (k : K)
with ctx (K : Type) :=
| emp | ext (G : ctx K) (A : ty K)
with sub (K : Type) :=
| snil | scons (s : sub K) (t : tm K).
Arguments star {K}. Arguments arr {K}. Arguments var {K}. Arguments coh {K}.
Arguments cst {K}. Arguments emp {K}. Arguments ext {K}. Arguments snil {K}. Arguments scons {K}.

Scheme ty_mi := Induction for ty Sort Prop
with tm_mi := Induction for tm Sort Prop
with ctx_mi := Induction for ctx Sort Prop
with sub_mi := Induction for sub Sort Prop.
Combined Scheme syn_mi from ty_mi, tm_mi, ctx_mi, sub_mi.

Section Ops.
Context {K : Type}.

Fixpoint len (G : ctx K) : N := match G with emp => 0 | ext G _ => N.succ (len G) end.
Fixpoint lens (s : sub K) : N := match s with snil => 0 | scons s _ => N.succ (lens s) end.
Fixpoint lookup (G : ctx K) i := match G with
  | emp => None | ext G A => if i =? len G then Some A else lookup G i end.
Fixpoint lookups (s : sub K) i : tm K := match s with
  | snil => var i | scons s t => if i =? lens s then t else lookups s i end.

Fixpoint sbty (A : ty K) s := match A with
  | star => star | arr A t u => arr (sbty A s) (sbtm t s) (sbtm u s) end
with sbtm (t : tm K) s := match t with
  | var i => lookups s i | coh G A r => coh G A (comp r s) | cst k => cst k end
with comp (r : sub K) s := match r with
  | snil => snil | scons r t => scons (comp r s) (sbtm t s) end.

Fixpoint dim (A : ty K) : N := match A with star => 0 | arr A _ _ => N.succ (dim A) end.
Fixpoint dimc (G : ctx K) : N := match G with emp => 0 | ext G A => N.max (dim A) (dimc G) end.

Fixpoint fvty (A : ty K) : list N := match A with
  | star => [] | arr A t u => fvty A ++ fvtm t ++ fvtm u end
with fvtm (t : tm K) := match t with var i => [i] | coh _ _ s => fvsub s | cst _ => [] end
with fvsub (s : sub K) := match s with snil => [] | scons s t => fvsub s ++ fvtm t end.

Fixpoint vars (G : ctx K) : list N := match G with emp => [] | ext G _ => len G :: vars G end.

Fixpoint srcv i (G : ctx K) : list N := match G with
  | emp => [] | ext emp _ => [0]
  | ext (ext G A as G') _ =>
      if i <? N.succ (dim A) then srcv i G else srcv i G ++ [len G; len G'] end.
Fixpoint tgtv i (G : ctx K) : list N := match G with
  | emp => [] | ext emp _ => [0]
  | ext (ext G A as G') _ =>
      if i <? dim A then tgtv i G
      else if dim A =? i then removelast (tgtv i G) ++ [len G]
      else tgtv i G ++ [len G; len G'] end.
Definition bdm G := srcv (N.pred (dimc G)) G.
Definition bdp G := tgtv (N.pred (dimc G)) G.
End Ops.

Record Sig := {
  sK :> Type;
  keqb : sK -> sK -> bool;
  keqb_ok : forall k l, keqb k l = true <-> k = l;
  kty : sK -> ty sK;
  kvalid : sK -> bool }.

Section Eq.
Context (S : Sig).
Fixpoint eqty (A B : ty S) := match A, B with
  | star, star => true | arr A t u, arr B v w => eqty A B && eqtm t v && eqtm u w | _, _ => false end
with eqtm (t u : tm S) := match t, u with
  | var i, var j => i =? j | coh G A s, coh H B r => eqctx G H && eqty A B && eqsub s r
  | cst k, cst l => keqb S k l | _, _ => false end
with eqctx (G H : ctx S) := match G, H with
  | emp, emp => true | ext G A, ext H B => eqctx G H && eqty A B | _, _ => false end
with eqsub (s r : sub S) := match s, r with
  | snil, snil => true | scons s t, scons r u => eqsub s r && eqtm t u | _, _ => false end.

Lemma eq_ok :
  (forall A B, eqty A B = true <-> A = B) /\ (forall t u, eqtm t u = true <-> t = u) /\
  (forall G H, eqctx G H = true <-> G = H) /\ (forall s r, eqsub s r = true <-> s = r).
Proof.
  apply syn_mi; intros;
    match goal with |- _ <-> _ = ?y => destruct y end; simpl;
    rewrite ?andb_true_iff, ?N.eqb_eq, ?keqb_ok;
    repeat match goal with H : forall x, _ <-> _ |- _ => rewrite H; clear H end;
    split; intros; try discriminate; intuition congruence.
Qed.
Lemma eqty_ok A B : eqty A B = true <-> A = B. Proof. apply eq_ok. Qed.
Lemma eqctx_ok A B : eqctx A B = true <-> A = B. Proof. apply eq_ok. Qed.
End Eq.
