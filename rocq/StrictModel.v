(* The strict values are closed under the rules of CaTT with the one-cell side condition, over
   any set of names: a term built by the rules is a cell ([model_coh], [model_snoc]).
   StrictSoundness.v has this for typed terms without names. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Subst Weakening GraySupport StrictInterpret StrictTypedMap StrictFaces StrictSoundness.
Import ListNotations.

Section Model.
Context {K : Type}.
Fixpoint scoped_ctx (D : Ctx K) : Prop := match D with empty => True | extend D A => scoped_ctx D /\ scoped_ty (len D) A end.
Lemma scoped_entry (D : Ctx K) i A : scoped_ctx D -> lookup D i = Some A -> scoped_ty (len D) A.
Proof.
  induction D as [|D IH B]; [discriminate|]. intros [hD hB] h. cbn [lookup len] in *. apply (proj1 (scoped_mono (len D) (S (len D)))); [|lia].
  destruct (Nat.eqb i (len D)); [now injection h as <-|auto].
Qed.
Lemma pasting_scoped (D : Ctx K) : pasting D -> scoped_ctx D.
Proof.
  intros [E z d]. clear D. revert d. generalize (@star K) as A. intros A d. induction d as [|D i A d IH|D i A x y d IH]; [cbn; auto| |exact IH].
  destruct (pasting_dangling_invariant D i A d) as [_ found]. pose proof (scoped_entry D i A IH found) as hA. pose proof (lookup_bound D i A found) as low.
  cbn. repeat split; auto; try lia. now apply (proj1 (scoped_mono (len D) (S (len D)))); [|lia].
Qed.

Definition is_term (G : Ctx K) (t : Tm K) (A : Ty K) : Prop := scoped_ty (len G) A /\ scoped_tm (len G) t /\ cell_term G t A.
Definition is_type (G : Ctx K) (A : Ty K) : Prop := match A with star => True | arr B t u => is_term G t B /\ is_term G u B end.
Definition is_map (G : Ctx K) (s : Sub K) (D : Ctx K) : Prop := scoped_sub (len G) s /\ sub_len K s = len D /\ (scoped_ctx D -> cellular D G s).
Lemma model_var G i A : pasting G -> lookup G i = Some A -> is_term G (var i) A.
Proof.
  intros p found. split; [exact (scoped_entry G i A (pasting_scoped G p) found)|]. split; [exact (lookup_bound G i A found)|]. exact (variable_cell G A (pasting_context_invariant G p) i found).
Qed.
Lemma model_arr G A t u : is_term G t A -> is_term G u A -> is_type G (arr A t u).
Proof. now split. Qed.
Lemma model_nil G : is_map G sub_empty empty.
Proof. split; [exact I|]. split; [reflexivity|]. intros _ i A h. discriminate. Qed.
Lemma model_snoc G s D t A : is_map G s D -> is_term G t (subst_ty A s) -> is_map G (sub_extend s t) (extend D A).
Proof.
  intros (hs & l & c) (_ & ht & ct). split; [now split|]. split; [cbn; congruence|]. intros [hD hA] i B found. specialize (c hD). cbn [sub_lookup]. cbn [lookup] in found. rewrite l.
  destruct (Nat.eqb i (len D)); [injection found as <-; now rewrite subst_ty_extend by now rewrite l|]. rewrite subst_ty_extend; [now apply c|]. rewrite l. exact (scoped_entry D i B hD found).
Qed.
Lemma model_coh G D A t u s : pasting D -> is_type D (arr A t u) -> gray_side D A t u = true -> is_map G s D -> is_term G (coh D (arr A t u) s) (subst_ty (arr A t u) s).
Proof.
  intros p [(hA & ht & ct) (_ & hu & cu)] ok (hs & l & c). pose proof (conj hA (conj ht hu)) as h. change (scoped_ty (len D) (arr A t u)) in h.
  split; [apply (proj1 (subst_scoped (len G) s hs)); now rewrite l|]. split; [exact hs|]. apply transport_coherence; auto. now apply c, pasting_scoped.
Qed.
End Model.
