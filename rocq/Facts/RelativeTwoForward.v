(* Convert a relative level-two section into original-projection fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DiagonalComparedCubes DiagonalComparedCubePairTransport
  DiagonalComparedFields DiagonalComparedPostedCube OrdinaryProjectedCarrier PostUnaryCube PostUnaryEqComparison PullbackFormation.
From CaTTExp.Facts Require Import RelativeOneForward RelativeOneProjectedType RelativeTwoProjectedType RelativeTwoSignatureArguments.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Forward.
Context (Sigma : list opaque) (Gamma : list ty) (X B p : tm).
Local Definition D1 := RelativeTwoProjectedType.D1 X B p.
Local Definition d1 := RelativeTwoProjectedType.d1 X B p.
Local Definition W := RelativeTwoProjectedType.W X B p.
Local Definition a := RelativeTwoProjectedType.a X B p.
Local Definition b := RelativeTwoProjectedType.b X B p.
Local Definition h := RelativeTwoProjectedType.h X B p.
Local Definition k := RelativeTwoProjectedType.k X B p.
Local Definition m := RelativeTwoProjectedType.m X B p.
Local Definition n := RelativeTwoProjectedType.n X B p.
Local Definition cube := RelativeTwoProjectedType.cube X B p.
Local Definition sphere := DiagonalComparedCubes.A W X B p a b h k.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition cube_type := eqT sphere (image m) (image n).
Local Definition native e := term (post_unary_cube W X D1 a b h k m n e d1).

Theorem relative_two_raw_to_fields s equations :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma s (fst (trunc_over 4 X B p))) ->
  Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 4 X B p) s) ->
  exists e r, derivable Sigma (j_tm Gamma e (relative_two_projected_type X B p)) /\
    derivable Sigma (j_tm Gamma r (diagonal_compared_over B p
      (relative_two_projected_hom X B p) (relative_two_projected_base X B p) e)).
Proof.
  intros checked Xt Bt pt st et.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as D1t.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as d1t.
  destruct (relative_two_boundary_data_typed X B p Sigma Gamma checked Xt Bt pt)
    as (Wt & at' & bt & ht & kt & mt & nt & cube_t).
  change (derivable Sigma (j_tm Gamma s (fst (trunc_over 3 X D1 d1)))) in st.
  change (Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 3 X D1 d1) s)) in et.
  destruct (relative_one_raw_to_fields Sigma Gamma X D1 d1 s equations checked Xt D1t d1t st et)
    as (witness & comparison & witness_t & comparison_t).
  change (derivable Sigma (j_tm Gamma witness (eqT (eqq W X a b h k) m n))) in witness_t.
  unfold diagonal_compared_over in comparison_t.
  change (derivable Sigma (j_tm Gamma comparison (eqT cube_type (native witness) cube))) in comparison_t.
  pose proof (post_unary_cube_typed Sigma Gamma W X D1 a b h k m n witness d1
    checked Wt Xt D1t d1t at' bt ht kt mt nt witness_t) as native_t.
  cbv zeta in native_t. rewrite post_unary_cube_type, post_unary_eq_comparison_type in native_t.
  change (derivable Sigma (j_tm Gamma (native witness) cube_type)) in native_t.
  destruct (diagonal_compared_posted_cube_pair_inhabited W X B p a b h k m Sigma Gamma n witness
    checked Wt Xt Bt pt at' bt ht kt mt nt witness_t) as (e & r & et' & rt').
  pose proof (diagonal_compared_cube_pair_transport_typed true W X B p a b h k m n (native witness) cube
    Sigma Gamma comparison e r checked Wt Xt Bt pt at' bt ht kt mt nt native_t cube_t comparison_t et' rt') as result.
  cbn zeta in result.
  destruct (diagonal_compared_cube_pair_transport true W X B p a b h k m n (native witness) cube
    comparison e r) as [f s'].
  now exists f,s'.
Qed.
End Forward.


Theorem append_relative_two_from_raw Sigma Gamma es i B p args :
  definitions_ok Sigma ->
  proj_of es i = Some (p,B) ->
  derivable Sigma (j_args Gamma args (sg_ctx es)) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  (exists s equations, derivable Sigma (j_tm Gamma s (fst (trunc_over 4 X' B' p'))) /\
    Forall2 (fun t A => derivable Sigma (j_tm Gamma t A)) equations (snd (trunc_over 4 X' B' p') s)) ->
  exists e r, derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_two es i B p))).
Proof.
  intros checked projection model X' B' p' (s & equations & s_type & equations_type).
  destruct (ordinary_projected_carrier_argument_images Sigma Gamma es i p B args checked projection model)
    as [X_type [B_type p_type]].
  destruct (relative_two_raw_to_fields Sigma Gamma X' B' p' s equations checked
    X_type B_type p_type s_type equations_type) as (e & r & e_type & r_type).
  exists e,r. apply (append_relative_two_arguments_iff _ _ _ _ _ _ _ _ _ projection).
  exact (conj model (conj e_type r_type)).
Qed.
