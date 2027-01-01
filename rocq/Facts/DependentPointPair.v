(* Specialize equality-point pair transport to a first family and an
   over family that depend on the moving point. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DependentEqualityFields EqualityActionComputation EqualityPathTransport
  EqualityPointElimination EqualityPointPairComputation EqualityPointPairs EqualityTelescopeFormation Presupposition
  RenamingInduction RenamingSound RenamingSyntax SignatureContextSubstitution SourceSubstitution TypedRenaming.
Import ListNotations.

Section Pair.
Context (g : nat) (A C R : ty) (x e r : tm).
Local Definition E := [eq_point_type true g A x;A].
Local Definition lifted_C := wk_ty 1 C.
Local Definition shift i := var (1+i).
Local Definition lifted_R := sub_ty (up_sub 1 shift) R.
Local Definition id := refl (inverse_hom g A) x.
Definition dependent_point_pair y p :=
  equality_point_pair true g A x lifted_C e lifted_R r g y p.

Local Lemma first_type y p : lifted_C[^ [p;y]] = C[^ [y]].
Proof. exact (EqualityPointElimination.substitute_over_equality_point C y p). Qed.
Local Lemma over_type t y p : lifted_R[^ [t;p;y]] = R[^ [t;y]].
Proof.
  unfold lifted_R, shift. apply sub_ty_comp.
  intros [|i]; [reflexivity|]. rewrite up_sub_shift. reflexivity.
Qed.

Local Lemma center_over_type :
  sub_ty (up_sub 1 (at_ [id;x])) lifted_R =
  sub_ty (up_sub 1 (at_ [x])) R.
Proof.
  unfold lifted_R, shift, eq_point_data. apply sub_ty_comp, up_sub_comp.
  intros [|i]; reflexivity.
Qed.

Theorem dependent_point_pair_typed Sigma Gamma y p :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma e (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r (R[^ [e;x]])) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma p (cell Eq g A x y)) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_side (s_gap Eq g (C[^ [x]]))) ->
  (forall u v, eqT (C[^ [x]]) u v = cell Eq g (C[^ [x]]) u v) ->
  C <> star ->
  R <> star ->
  derivable Sigma (j_tm Gamma (fst (dependent_point_pair y p)) (C[^ [y]])) /\
  derivable Sigma (j_tm Gamma (snd (dependent_point_pair y p)) (R[^ [fst (dependent_point_pair y p);y]])).
Proof.
  intros checked At Ct Rt xt et rt yt pt A_gap C_gap C_shape C_cell R_cell.
  destruct (equality_point_argument_action Sigma Gamma true g A x y p checked At xt A_gap yt pt) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  assert (lifted_C_t : derivable Sigma (j_ty (E ++ Gamma) lifted_C)).
  { exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma (A :: Gamma)
      [eq_point_type true g A x] C checked frame Ct). }
  pose proof (derivable_renaming_aligned Sigma checked _ Rt (A :: Gamma) (E ++ Gamma) [C] (Nat.add 1)
    eq_refl (typed_renaming_weaken Sigma (A :: Gamma) [eq_point_type true g A x] frame)) as R'.
  change (derivable Sigma (j_ty (sub_ty (up_sub 0 shift) C :: E ++ Gamma) (ren_ty (up_ren 1 (Nat.add 1)) R))) in R'.
  rewrite ren_ty_as_sub, <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 1))) in R'.
  fold shift lifted_R in R'.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)) in R'.
  assert (shift_C : sub_ty shift C = lifted_C).
  { unfold shift,lifted_C,wk_ty. now rewrite ren_ty_as_sub. }
  rewrite shift_C in R'.
  assert (C_guard : derivable Sigma (j_side (s_cells lifted_C))).
  { eapply derive; [apply r_side|constructor]. unfold lifted_C,wk_ty. destruct C; [contradiction|discriminate|discriminate]. }
  assert (R_guard : lifted_R <> star).
  { unfold lifted_R. destruct R; [contradiction|discriminate|discriminate]. }
  assert (seed_gap : derivable Sigma (j_side (s_gap Eq g (lifted_C[^ eq_point_data g A x])))).
  { unfold eq_point_data. now rewrite first_type. }
  assert (seed_e : derivable Sigma (j_tm Gamma e (lifted_C[^ eq_point_data g A x]))).
  { unfold eq_point_data. now rewrite first_type. }
  assert (seed_r : derivable Sigma (j_tm Gamma r (lifted_R[^ e :: eq_point_data g A x]))).
  { unfold eq_point_data. now rewrite over_type. }
  pose proof (equality_point_pair_typed true g A x lifted_C e lifted_R r Sigma Gamma y p g
    checked At xt A_gap yt pt lifted_C_t C_guard R' R_guard seed_e seed_r seed_gap
    ltac:(unfold EqualityPointPairs.D, eq_point_data; rewrite first_type; exact C_shape)) as actual.
  destruct (dependent_point_pair y p) as [f s] eqn:pair_value.
  unfold dependent_point_pair in pair_value. rewrite pair_value in actual. cbn [fst snd].
  rewrite first_type, over_type in actual. exact actual.
Qed.

Definition dependent_point_pair_beta :=
  equality_point_pair_first_beta true g A x lifted_C e.
Definition dependent_point_pair_over_beta :=
  equality_point_pair_over_beta true g A x lifted_C e lifted_R r g.
Local Definition first_center := fst (dependent_point_pair x id).
Local Definition over_center := snd (dependent_point_pair x id).
Definition dependent_point_pair_over_at_center :=
  equality_point_transport false g (C[^ [x]]) e first_center dependent_point_pair_beta
    (sub_ty (up_sub 1 (at_ [x])) R) r.

Theorem dependent_point_pair_beta_typed Sigma Gamma :
  derivable Sigma (j_tm Gamma first_center (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma over_center (R[^ [first_center;x]])) ->
  derivable Sigma (j_tm Gamma dependent_point_pair_beta (eqT (C[^ [x]]) first_center e)) /\
  derivable Sigma (j_tm Gamma dependent_point_pair_over_beta
    (eqT (R[^ [first_center;x]]) over_center dependent_point_pair_over_at_center)).
Proof.
  intros et rt.
  destruct (equality_point_pair_beta_from_typing true g A x lifted_C e lifted_R r g Sigma Gamma _ _ et rt)
    as [eb rb].
  fold dependent_point_pair_beta dependent_point_pair_over_beta first_center over_center in eb,rb.
  unfold EqualityPointPairComputation.D, eq_point_data in eb.
  rewrite first_type in eb. split; [exact eb|].
  change (derivable Sigma (j_tm Gamma dependent_point_pair_over_beta
    (eqT (lifted_R[^ [first_center;id;x]]) over_center
      (dependent_equality_center g A x lifted_C lifted_R
        (equality_point_open_first true g A x lifted_C e) g e dependent_point_pair_beta r)))) in rb.
  rewrite over_type in rb.
  unfold dependent_equality_center in rb. unfold DependentEqualityFields.C0, DependentEqualityFields.delta in rb.
  unfold eq_point_data in rb. fold id in rb. rewrite first_type in rb.

  unfold DependentEqualityFields.R0, DependentEqualityFields.delta, eq_point_data in rb. fold id in rb. rewrite center_over_type in rb.
  unfold DependentEqualityFields.first0, DependentEqualityFields.delta in rb. unfold eq_point_data in rb. fold id in rb.
  rewrite EqualityPointPairs.equality_point_open_first_instance in rb.
  exact rb.
Qed.
End Pair.

Lemma dependent_point_pair_substitution rho g A C R x e r y p :
  let pair := dependent_point_pair g A C R x e r y p in
  (sub rho (fst pair), sub rho (snd pair)) =
  dependent_point_pair g (sub_ty rho A) (sub_ty (up_sub 1 rho) C) (sub_ty (up_sub 2 rho) R)
    (sub rho x) (sub rho e) (sub rho r) (sub rho y) (sub rho p).
Proof.
  unfold dependent_point_pair. cbv zeta.
  rewrite equality_point_pair_substitution.
  unfold DependentPointPair.lifted_C, DependentPointPair.lifted_R, DependentPointPair.shift.
  assert (first :
    sub_ty (up_sub 2 rho) (wk_ty 1 C) = wk_ty 1 (sub_ty (up_sub 1 rho) C)).
  { unfold wk_ty. rewrite !ren_ty_as_sub.
    transitivity (sub_ty (fun i => wk 1 (up_sub 1 rho i)) C).
    - apply sub_ty_comp. intros [|i]; [reflexivity|].
      change (up_sub 2 rho (2+i) = wk 1 (up_sub 1 rho (1+i))).
      rewrite !up_sub_shift, wk_add. reflexivity.
    - symmetry. apply sub_ty_comp. intros i. now rewrite wk_as_sub. }
  rewrite first. f_equal.
  transitivity (sub_ty (fun i => sub (up_sub 1 (fun j => var (1+j))) (up_sub 2 rho i)) R).
  - apply sub_ty_comp. intros [|[|i]]; [reflexivity|reflexivity|].
    change (up_sub 1 (up_sub 2 rho) (3+i) =
      sub (up_sub 1 (fun j => var (1+j))) (up_sub 2 rho (2+i))).
    change (up_sub 1 (up_sub 2 rho) (1+(2+i)) = sub (up_sub 1 (fun j => var (1+j))) (up_sub 2 rho (2+i))).
    rewrite !up_sub_shift.
    change (wk 1 (wk 2 (rho i)) = sub (up_sub 1 (fun j => var (1+j))) (wk 2 (rho i))).
    change (wk 1 (wk 2 (rho i)) = sub (up_sub 1 (fun j => var (1+j))) (wk (1+1) (rho i))).
    rewrite <- (wk_add 1 1 (rho i)), sub_wk_ambient, <- wk_as_sub.
    now rewrite !wk_add.
  - symmetry. apply sub_ty_comp. reflexivity.
Qed.
