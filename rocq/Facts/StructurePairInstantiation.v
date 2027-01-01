(* Substituting the equality component of a structure pair. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SourceSubstitution StructurePairSubstitution Substitution.
Import ListNotations.

Lemma substitute_weakened_pair_with_head z args p :
  sub_pair (at_ (z :: args)) (wk_pair 1 p) = sub_pair (at_ args) p.
Proof.
  unfold sub_pair, wk_pair. cbn [pT pS fst_ snd_]. f_equal.
  - unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp.
    intro i. reflexivity.
  - rewrite ren_ty_as_sub. apply sub_ty_comp.
    intros [|i]; [reflexivity|].
    unfold wk_in, up_ren. cbn [Nat.ltb Nat.leb Nat.add Nat.sub]. rewrite Nat.sub_0_r.
    change (up_sub 1 (at_ (z :: args)) (1 + S i) = up_sub 1 (at_ args) (1 + i)).
    rewrite !up_sub_shift. reflexivity.
  - rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity.
  - rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity.
Qed.

Lemma instantiate_eq_snd_over z args left right :
  sub_ty (at_ (z :: args)) (eq_snd_over left right) =
  eq_snd (sub_pair (at_ args) left) (sub_pair (at_ args) right) z.
Proof.
  unfold eq_snd_over. rewrite eq_snd_substitution, !substitute_weakened_pair_with_head. reflexivity.
Qed.
