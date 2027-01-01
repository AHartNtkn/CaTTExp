(* The level-one pair of entries over the original projection. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField ConeSubstitution DiagonalComparedFields OrdinaryProjectedCarrier
  RelativeOneForward RelativeOneProjectedType RelativeOneReverse RelativeTruncationProjectedFields ReflexivityEquality RenamingSubstitution RenamingSyntax
  SourceSubstitution SubstitutionJudgment UnaryPostWhiskSyntax.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Definition append_relative_one es i B p :=
  let X := var i in
  append_projected_unary_field es (relative_one_projected_type X B p) (relative_one_projected_base X B p).

Theorem append_relative_one_formed Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_relative_one es i B p).
Proof.
  intros checked formed placement projection.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [X_type [B_type p_type]].
  destruct (relative_one_projected_fields_typed (var i) B p Sigma (sg_ctx es ++ Gamma)
    checked X_type B_type p_type) as [field_type base_type].
  unfold append_relative_one, relative_one_projected_type, relative_one_projected_hom, diagonal_compared_hom, diagonal_compared_seeded_hom.
  eapply (iterated_diagonal_comparison_fields_formed Sigma Gamma es i B p 3 1).
  - exact checked.
  - exact formed.
  - exact placement.
  - exact projection.
  - repeat constructor.
  - discriminate.
  - exact field_type.
  - exact base_type.
Qed.


Local Definition relative_one_over_type X B p e :=
  diagonal_compared_over B p (relative_one_projected_hom X B p) (relative_one_projected_base X B p) e.

Local Lemma append_relative_one_context es i B p :
  proj_of es i = Some (p,B) ->
  sg_ctx (append_relative_one es i B p) =
    relative_one_over_type (wk 1 (var i)) (wk 1 B) (wk 1 p) (var 0) ::
      relative_one_projected_type (var i) B p :: sg_ctx es.
Proof.
  intros projection.
  unfold append_relative_one.
  rewrite (append_projected_unary_field_context es (relative_one_projected_type (var i) B p)
    (fst (diagonals 3 (var i) B p)) i B p _ I eq_refl projection).
  unfold followed, relative_one_projected_type, wk_ty, relative_one_over_type, diagonal_compared_over.
  rewrite ren_ty_as_sub, <- ty_of_substitution, relative_one_projected_hom_substitution.
  rewrite <- !wk_as_sub.
  rewrite positive_view_ty_of by (change (0 < 3); lia).
  rewrite unary_post_whisk_hom by discriminate.
  rewrite (wk_as_sub 1 (relative_one_projected_base (var i) B p)),
    relative_one_projected_base_substitution, <- !wk_as_sub.
  reflexivity.
Qed.

Local Lemma relative_one_projected_type_substitution rho X B p :
  sub_ty rho (relative_one_projected_type X B p) =
  relative_one_projected_type (sub rho X) (sub rho B) (sub rho p).
Proof.
  unfold relative_one_projected_type.
  now rewrite <- ty_of_substitution, relative_one_projected_hom_substitution.
Qed.

Local Lemma relative_one_over_instance args X B p e :
  sub_ty (at_ (e :: args)) (relative_one_over_type (wk 1 X) (wk 1 B) (wk 1 p) (var 0)) =
  relative_one_over_type (sub (at_ args) X) (sub (at_ args) B) (sub (at_ args) p) e.
Proof.
  unfold relative_one_over_type.
  rewrite diagonal_compared_over_substitution by discriminate.
  rewrite relative_one_projected_hom_substitution, relative_one_projected_base_substitution.
  assert (drop : forall t, sub (at_ (e :: args)) (wk 1 t) = sub (at_ args) t).
  { intro t. rewrite wk_as_sub. now apply sub_tm_comp. }
  now rewrite !drop.
Qed.

Theorem append_relative_one_arguments_iff Sigma Gamma es i B p args e r :
  proj_of es i = Some (p,B) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_one es i B p))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (relative_one_projected_type X' B' p')) /\
  derivable Sigma (j_tm Gamma r (relative_one_over_type X' B' p' e)).
Proof.
  intros projection X' B' p'.
  rewrite append_relative_one_context by exact projection.
  rewrite !arguments_ext_iff, relative_one_projected_type_substitution, relative_one_over_instance.
  tauto.
Qed.

Theorem append_relative_one_from_raw Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 3 X' B' p'))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 3 X' B' p') s)) ->
  exists e r, derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_one es i B p))).
Proof.
  intros checked projection model X' B' p' (s & equations & s_type & equations_type).
  destruct (ordinary_projected_carrier_argument_images Sigma Gamma es i p B args checked projection model)
    as [X_type [B_type p_type]].
  destruct (relative_one_raw_to_fields Sigma Gamma X' B' p' s equations checked
    X_type B_type p_type s_type equations_type) as (e & r & e_type & r_type).
  exists e,r. apply (append_relative_one_arguments_iff _ _ _ _ _ _ _ _ _ projection).
  exact (conj model (conj e_type r_type)).
Qed.

Theorem append_relative_one_truncation_iff Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 3 X' B' p'))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 3 X' B' p') s)) <->
  (exists e r, derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_one es i B p)))).
Proof.
  intros checked projection model X' B' p'. split.
  - exact (append_relative_one_from_raw Sigma Gamma es i B p args checked projection model).
  - intros (e & r & extended).
    destruct (ordinary_projected_carrier_argument_images Sigma Gamma es i p B args checked projection model)
      as [X_type [B_type p_type]].
    apply (append_relative_one_arguments_iff _ _ _ _ _ _ _ _ _ projection) in extended.
    destruct extended as [_ [e_type r_type]].
    exact (relative_one_fields_to_raw Sigma Gamma X' B' p' e r checked X_type B_type p_type e_type r_type).
Qed.
