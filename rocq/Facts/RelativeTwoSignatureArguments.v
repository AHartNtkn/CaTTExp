(* Literal substitution and model arguments for the two level-two fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubeSubstitution DiagonalComparedFields
  RelativeOneProjectedType PullbackFormation RelativeTruncationProjectedFields RelativeTwoProjectedType
  RelativeZeroInnerTransport SourceSubstitution.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Substitution.
Context (rho : nat -> tm) (X B p : tm).
Local Abbreviation X' := (sub rho X).
Local Abbreviation B' := (sub rho B).
Local Abbreviation p' := (sub rho p).

Local Lemma components_action :
  sub rho (RelativeTwoProjectedType.W X B p) = RelativeTwoProjectedType.W X' B' p' /\
  sub rho (RelativeTwoProjectedType.a X B p) = RelativeTwoProjectedType.a X' B' p' /\
  sub rho (RelativeTwoProjectedType.b X B p) = RelativeTwoProjectedType.b X' B' p' /\
  sub rho (RelativeTwoProjectedType.h X B p) = RelativeTwoProjectedType.h X' B' p' /\
  sub rho (RelativeTwoProjectedType.k X B p) = RelativeTwoProjectedType.k X' B' p' /\
  sub rho (RelativeTwoProjectedType.m X B p) = RelativeTwoProjectedType.m X' B' p' /\
  sub rho (RelativeTwoProjectedType.n X B p) = RelativeTwoProjectedType.n X' B' p' /\
  sub rho (RelativeTwoProjectedType.cube X B p) = RelativeTwoProjectedType.cube X' B' p'.
Proof.
  pose proof (relative_one_projected_hom_substitution rho X
    (RelativeTwoProjectedType.D1 X B p) (RelativeTwoProjectedType.d1 X B p)) as action.
  unfold RelativeTwoProjectedType.D1, RelativeTwoProjectedType.d1 in action.
  rewrite pull_substitution, diagonal_substitution in action.
  change (Hom (Some ([sub rho (RelativeTwoProjectedType.W X B p)],X')) 1
    [(Eq,sub rho (RelativeTwoProjectedType.a X B p),sub rho (RelativeTwoProjectedType.b X B p));
     (Eq,sub rho (RelativeTwoProjectedType.h X B p),sub rho (RelativeTwoProjectedType.k X B p));
     (Eq,sub rho (RelativeTwoProjectedType.m X B p),sub rho (RelativeTwoProjectedType.n X B p))] =
    Hom (Some ([RelativeTwoProjectedType.W X' B' p'],X')) 1
    [(Eq,RelativeTwoProjectedType.a X' B' p',RelativeTwoProjectedType.b X' B' p');
     (Eq,RelativeTwoProjectedType.h X' B' p',RelativeTwoProjectedType.k X' B' p');
     (Eq,RelativeTwoProjectedType.m X' B' p',RelativeTwoProjectedType.n X' B' p')]) in action.
  split.
  { exact (f_equal (fun H => hd (var 0) (inputs H)) action). }
  split.
  { exact (f_equal (fun H => snd (fst (nth 0 (faces H) dface))) action). }
  split.
  { exact (f_equal (fun H => snd (nth 0 (faces H) dface)) action). }
  split.
  { exact (f_equal (fun H => snd (fst (nth 1 (faces H) dface))) action). }
  split.
  { exact (f_equal (fun H => snd (nth 1 (faces H) dface)) action). }
  split.
  { exact (f_equal (fun H => snd (fst (nth 2 (faces H) dface))) action). }
  split.
  { exact (f_equal (fun H => snd (nth 2 (faces H) dface)) action). }
  unfold RelativeTwoProjectedType.cube, RelativeTwoProjectedType.D1, RelativeTwoProjectedType.d1.
  now rewrite relative_one_projected_base_substitution, pull_substitution, diagonal_substitution.
Qed.

Lemma relative_two_projected_hom_substitution :
  sub_hom rho (relative_two_projected_hom X B p) = relative_two_projected_hom X' B' p'.
Proof.
  destruct components_action as (domain & first & second & left & right & initial & terminal & base).
  unfold relative_two_projected_hom.
  now rewrite diagonal_compared_cube_hom_substitution, domain, first, second, left, right, initial, terminal, base.
Qed.

Lemma relative_two_projected_base_substitution :
  sub rho (relative_two_projected_base X B p) = relative_two_projected_base X' B' p'.
Proof.
  destruct components_action as (domain & first & second & left & right & initial & terminal & base).
  unfold relative_two_projected_base.
  now rewrite diagonal_compared_cube_base_substitution, domain, first, second, left, right, initial, terminal, base.
Qed.
End Substitution.

Theorem append_relative_two_arguments_iff Sigma Gamma es i B p args e r :
  proj_of es i = Some (p,B) ->
  let X' := sub (at_ args) (var i) in let B' := sub (at_ args) B in let p' := sub (at_ args) p in
  derivable Sigma (j_args Gamma (r :: e :: args) (sg_ctx (append_relative_two es i B p))) <->
  derivable Sigma (j_args Gamma args (sg_ctx es)) /\
  derivable Sigma (j_tm Gamma e (relative_two_projected_type X' B' p')) /\
  derivable Sigma (j_tm Gamma r
    (diagonal_compared_over B' p' (relative_two_projected_hom X' B' p') (relative_two_projected_base X' B' p') e)).
Proof.
  intros projection X' B' p'.
  unfold append_relative_two, relative_two_projected_type.
  pose proof (append_projected_equality_arguments_iff Sigma Gamma es
    (RelativeTwoProjectedType.W (var i) B p) i B p 1
    (faces (relative_two_projected_hom (var i) B p))
    (relative_two_projected_base (var i) B p) args e r projection ltac:(discriminate))
    as arguments.
  change (Hom (Some ([RelativeTwoProjectedType.W (var i) B p],var i)) 1
    (faces (relative_two_projected_hom (var i) B p))) with
    (relative_two_projected_hom (var i) B p) in arguments.
  cbv zeta in arguments.
  rewrite relative_two_projected_hom_substitution, relative_two_projected_base_substitution in arguments.
  exact arguments.
Qed.
