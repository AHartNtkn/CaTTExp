(* Relabelling the names in raw syntax along any map. It commutes with
   substitution, and preserves the equality tests along a map that does. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Side.
Import ListNotations.

Section Relabel.
Context {K L : Type} (name : K -> L).

Fixpoint relabel_ty (A : Ty K) : Ty L :=
  match A with
  | star => star
  | arrg B u v g => arrg (relabel_ty B) (relabel_tm u) (relabel_tm v) g
  | eqv B u v => eqv (relabel_ty B) (relabel_tm u) (relabel_tm v)
  end
with relabel_tm (t : Tm K) : Tm L :=
  match t with
  | var k => var k
  | coh G A s => coh (relabel_ctx G) (relabel_ty A) (relabel_sub s)
  | former h ix s => former (name h) (relabel_data ix) (relabel_sub s)
  end
with relabel_ctx (G : Ctx K) : Ctx L :=
  match G with empty => empty | extend D A => extend (relabel_ctx D) (relabel_ty A) end
with relabel_sub (s : Sub K) : Sub L :=
  match s with sub_empty => sub_empty | sub_extend r t => sub_extend (relabel_sub r) (relabel_tm t) end
with relabel_data (ix : Data K) : Data L :=
  match ix with
  | d_nil => d_nil
  | d_ctx G ls d => d_ctx (relabel_ctx G) ls (relabel_data d)
  | d_ty A d => d_ty (relabel_ty A) (relabel_data d)
  | d_tm t d => d_tm (relabel_tm t) (relabel_data d)
  | d_sub s d => d_sub (relabel_sub s) (relabel_data d)
  end.
End Relabel.

Section RelabelSubstitution.
Context {K L : Type} (label : K -> L).

Lemma relabel_sub_len s : sub_len (relabel_sub label s) = sub_len s.
Proof. induction s; cbn [relabel_sub sub_len]; auto. Qed.

Lemma relabel_sub_lookup s n :
  relabel_tm label (sub_lookup s n) = sub_lookup (relabel_sub label s) n.
Proof.
  induction s as [|s IH t]; cbn [relabel_sub sub_lookup]; [reflexivity|].
  rewrite relabel_sub_len. now destruct (Nat.eqb n (sub_len s)).
Qed.

Theorem relabel_substitution :
  (forall A s, relabel_ty label (subst_ty A s) = subst_ty (relabel_ty label A) (relabel_sub label s)) /\
  (forall t s, relabel_tm label (subst_tm t s) = subst_tm (relabel_tm label t) (relabel_sub label s)) /\
  (forall r s, relabel_sub label (compose r s) = compose (relabel_sub label r) (relabel_sub label s)).
Proof.
  apply syntax_ind; intros;
    cbn [relabel_ty relabel_tm relabel_sub subst_ty subst_tm compose];
    try apply relabel_sub_lookup;
    repeat match goal with IH : forall _, _ = _ |- _ => progress rewrite IH end;
    reflexivity.
Qed.
End RelabelSubstitution.

Section Equality.
Context {M N : Type} (f : M -> N) (same_M : M -> M -> bool) (same_N : N -> N -> bool).
Hypothesis preserves_names : forall a b, same_N (f a) (f b) = same_M a b.

Theorem relabel_eqb :
  (forall A B, eqb_ty N same_N (relabel_ty f A) (relabel_ty f B) = eqb_ty M same_M A B) /\
  (forall t u, eqb_tm N same_N (relabel_tm f t) (relabel_tm f u) = eqb_tm M same_M t u) /\
  (forall G D, eqb_ctx N same_N (relabel_ctx f G) (relabel_ctx f D) = eqb_ctx M same_M G D) /\
  (forall s r, eqb_sub N same_N (relabel_sub f s) (relabel_sub f r) = eqb_sub M same_M s r) /\
  (forall d e, eqb_data N same_N (relabel_data f d) (relabel_data f e) = eqb_data M same_M d e).
Proof.
  apply syntax_data_ind; intros;
    match goal with
    | |- _ = eqb_ty _ _ _ ?x => destruct x
    | |- _ = eqb_tm _ _ _ ?x => destruct x
    | |- _ = eqb_ctx _ _ _ ?x => destruct x
    | |- _ = eqb_sub _ _ _ ?x => destruct x
    | |- _ = eqb_data _ _ _ ?x => destruct x
    end;
    cbn [relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data eqb_ty eqb_tm eqb_ctx eqb_sub eqb_data];
    try rewrite preserves_names;
    repeat match goal with IH : forall _, _ = _ |- _ => progress rewrite IH end;
    reflexivity.
Qed.
End Equality.

Lemma relabel_len {M N : Type} (f : M -> N) G : len (relabel_ctx f G) = len G.
Proof. induction G; cbn; auto. Qed.

Lemma relabel_lookup {M N : Type} (f : M -> N) G i :
  lookup (relabel_ctx f G) i = option_map (relabel_ty f) (lookup G i).
Proof.
  induction G; cbn [relabel_ctx lookup]; [reflexivity|].
  rewrite relabel_len. now destruct (Nat.eqb i (len G)).
Qed.

Theorem plain_relabel {M N : Type} (f : M -> N) :
  (forall A, plain_ty (relabel_ty f A) = plain_ty A) /\
  (forall t, plain_tm (relabel_tm f t) = plain_tm t) /\
  (forall G, plain_ctx (relabel_ctx f G) = plain_ctx G) /\
  (forall s, plain_sub (relabel_sub f s) = plain_sub s).
Proof.
  pose proof (@syntax_data_ind M
    (fun A => plain_ty (relabel_ty f A) = plain_ty A)
    (fun t => plain_tm (relabel_tm f t) = plain_tm t)
    (fun G => plain_ctx (relabel_ctx f G) = plain_ctx G)
    (fun s => plain_sub (relabel_sub f s) = plain_sub s)
    (fun _ => True)) as structural.
  assert (all : ((forall A, plain_ty (relabel_ty f A) = plain_ty A) /\
    (forall t, plain_tm (relabel_tm f t) = plain_tm t) /\
    (forall G, plain_ctx (relabel_ctx f G) = plain_ctx G) /\
    (forall s, plain_sub (relabel_sub f s) = plain_sub s) /\
    (forall d : Data M, True))).
  { apply structural; intros; try exact I;
      repeat match goal with |- context [arrg _ _ _ ?g] => is_var g; destruct g end;
      cbn [relabel_ty relabel_tm relabel_ctx relabel_sub plain_ty plain_tm plain_ctx plain_sub];
      now f_equal. }
  intuition.
Qed.

(* Relabelling respects composites and identities of maps of names, so a renaming
   with an inverse can be undone. *)
Theorem relabel_comp {A B C : Type} (f : A -> B) (g : B -> C) :
  let h := fun x => g (f x) in
  (forall X, relabel_ty g (relabel_ty f X) = relabel_ty h X) /\
  (forall X, relabel_tm g (relabel_tm f X) = relabel_tm h X) /\
  (forall X, relabel_ctx g (relabel_ctx f X) = relabel_ctx h X) /\
  (forall X, relabel_sub g (relabel_sub f X) = relabel_sub h X) /\
  (forall X, relabel_data g (relabel_data f X) = relabel_data h X).
Proof.
  apply syntax_data_ind; intros;
    cbn [relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data]; f_equal; auto.
Qed.
Theorem relabel_id {A : Type} (f : A -> A) (fixes : forall x, f x = x) :
  (forall X, relabel_ty f X = X) /\ (forall X, relabel_tm f X = X) /\
  (forall X, relabel_ctx f X = X) /\ (forall X, relabel_sub f X = X) /\
  (forall X, relabel_data f X = X).
Proof.
  apply syntax_data_ind; intros;
    cbn [relabel_ty relabel_tm relabel_ctx relabel_sub relabel_data]; try rewrite fixes; f_equal; auto.
Qed.

Print Assumptions relabel_substitution.
Print Assumptions relabel_eqb.
Print Assumptions plain_relabel.
Print Assumptions relabel_comp.
Print Assumptions relabel_id.
