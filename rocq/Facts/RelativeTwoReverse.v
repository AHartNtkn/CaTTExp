(* Recover the level-two raw witnesses over the original projection. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalComparedCubeReflection DiagonalComparedFields OrdinaryProjectedCarrier
  PullbackFormation RelativeOneProjectedType RelativeOneReverse RelativeTwoForward RelativeTwoProjectedType RelativeTwoSignatureArguments.
Local Opaque thenm postc glue pull_sg cone_beta.

Theorem relative_two_fields_to_raw Sigma Gamma X B p e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma e (relative_two_projected_type X B p)) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p
    (relative_two_projected_hom X B p) (relative_two_projected_base X B p) e)) ->
  exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 4 X B p))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 4 X B p) s).
Proof.
  intros checked Xt Bt pt et rt.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as D1t.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as d1t.
  destruct (relative_two_boundary_data_typed X B p Sigma Gamma checked Xt Bt pt)
    as (Wt & at' & bt & ht & kt & mt & nt & cube_t).
  destruct (diagonal_compared_cube_reflects
    (RelativeTwoProjectedType.W X B p) X B p (RelativeTwoProjectedType.a X B p) (RelativeTwoProjectedType.b X B p)
    (RelativeTwoProjectedType.h X B p) (RelativeTwoProjectedType.k X B p) (RelativeTwoProjectedType.m X B p)
    (RelativeTwoProjectedType.n X B p) (RelativeTwoProjectedType.cube X B p) e r Sigma Gamma checked
    Wt Xt Bt pt at' bt ht kt mt nt cube_t et rt) as [chosen_t [over over_t]].
  change (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 3 X (pull X X B p p) (diagonal X B p)))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations
      (snd (trunc_over 3 X (pull X X B p p) (diagonal X B p)) s)).
  eapply (relative_one_fields_to_raw Sigma Gamma X (pull X X B p p) (diagonal X B p)) with (r := over).
  - exact checked.
  - exact Xt.
  - exact D1t.
  - exact d1t.
  - exact chosen_t.
  - exact over_t.
Qed.

Theorem append_relative_two_truncation_iff Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 4 X' B' p'))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 4 X' B' p') s)) <->
  (exists e r, derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_two es i B p)))).
Proof.
  intros checked projection model X' B' p'. split.
  - exact (append_relative_two_from_raw Sigma Gamma es i B p args checked projection model).
  - intros (e & r & extended).
    destruct (ordinary_projected_carrier_argument_images Sigma Gamma es i p B args checked projection model)
      as [X_type [B_type p_type]].
    apply (append_relative_two_arguments_iff _ _ _ _ _ _ _ _ _ projection) in extended.
    destruct extended as [_ [e_type r_type]].
    exact (relative_two_fields_to_raw Sigma Gamma X' B' p' e r checked X_type B_type p_type e_type r_type).
Qed.
