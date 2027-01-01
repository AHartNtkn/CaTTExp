(* Transport both original-base fields of a compared cube along an exact
   equality of its prescribed input cubes. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubes DiagonalComparedCubeSubstitution
  DiagonalComparedFields DiagonalPathSubstitution DiagonalRetractionPasting EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation PasteSubstitution PostUnaryEqComparison
  Presupposition ProjectedComparisonPairAction PullbackFormation RenamingSound RenamingSyntax
  ResultTypeFormation SourceSubstitution TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Transport.
Context (left : bool) (W X B p a b h k m n cube0 cube1 : tm).
Local Definition C0 := DiagonalComparedCubes.A W X B p a b h k.
Local Definition A := eqT C0 (DiagonalComparedCubes.image W X B p a b h k m)
  (DiagonalComparedCubes.image W X B p a b h k n).
Local Definition E := [eq_point_type left 1 A cube0;A].
Local Definition H c := diagonal_compared_cube_hom W X B p a b h k m n c.
Local Definition base c := diagonal_compared_cube_base W X B p a b h k m n c.
Local Definition over c e := diagonal_compared_over B p (H c) (base c) e.
Local Definition M :=
  diagonal_compared_cube_hom (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
    (wk 2 m) (wk 2 n) (var 1).
Local Definition P :=
  diagonal_compared_cube_base (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k)
    (wk 2 m) (wk 2 n) (var 1).
Local Definition R := diagonal_compared_over (wk 1 (wk 2 B)) (wk 1 (wk 2 p))
  (sub_hom (fun i => var (1+i)) M) (wk 1 P) (var 0).

Definition diagonal_compared_cube_pair_transport change e r :=
  projected_comparison_pair_action left A cube0 (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p) (faces M) P e r cube1 change.

Local Lemma first_at t c : (ty_of M)[^ [t;c]] = ty_of (H c).
Proof.
  unfold M,H. rewrite <- ty_of_substitution, diagonal_compared_cube_hom_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t;c]).
Qed.

Local Lemma over_at e t c : R[^ [e;t;c]] = over c e.
Proof.
  unfold R,over. rewrite diagonal_compared_over_substitution by discriminate.
  assert (drop : forall v, sub (at_ [e;t;c]) (wk 1 v) = sub (at_ [t;c]) v).
  { intro v. rewrite wk_as_sub. now apply sub_tm_comp. }
  assert (drop_hom : sub_hom (at_ [e;t;c]) (sub_hom (fun i => var (1+i)) M) = sub_hom (at_ [t;c]) M).
  { now apply RelativeOnePairSubstitution.sub_hom_comp. }
  rewrite !drop, drop_hom.
  unfold M,P,H,base.
  rewrite diagonal_compared_cube_hom_substitution, diagonal_compared_cube_base_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t;c]).
Qed.

Local Lemma A_shift :
  wk_ty 2 A = eqT (DiagonalComparedCubes.A (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k))
    (DiagonalComparedCubes.image (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
      (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 m))
    (DiagonalComparedCubes.image (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
      (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 n)).
Proof.
  unfold A,C0,wk_ty. rewrite ren_ty_as_sub, subst_eqT, !DiagonalComparedCubeSubstitution.image_action.
  unfold DiagonalComparedCubes.A,DiagonalComparedCubes.D,DiagonalComparedCubes.d,DiagonalRetractionPasting.post.
  now rewrite subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    !pull_substitution, !diagonal_substitution, <- !wk_as_sub.
Qed.

Theorem diagonal_compared_cube_pair_transport_typed Sigma Gamma change e r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma m (eqq W X a b h k)) ->
  derivable Sigma (j_tm Gamma n (eqq W X a b h k)) ->
  derivable Sigma (j_tm Gamma cube0 A) ->
  derivable Sigma (j_tm Gamma cube1 A) ->
  derivable Sigma (j_tm Gamma change
    (if left then eqT A cube0 cube1 else eqT A cube1 cube0)) ->
  derivable Sigma (j_tm Gamma e (ty_of (H cube0))) ->
  derivable Sigma (j_tm Gamma r (over cube0 e)) ->
  let (f,s) := diagonal_compared_cube_pair_transport change e r in
  derivable Sigma (j_tm Gamma f (ty_of (H cube1))) /\
  derivable Sigma (j_tm Gamma s (over cube1 f)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt c0t c1t delta_t et rt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked c0t)) as A_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  destruct (equality_point_argument_action Sigma Gamma left 1 A cube0 cube1 change
    checked A_type c0t gap c1t delta_t) as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma E t T checked frame typed) as shifted.
  pose proof (shifted _ _ pt) as p'.
  pose proof (shifted _ _ at') as a'.
  pose proof (shifted _ _ bt) as b'.
  pose proof (shifted _ _ ht) as h'.
  pose proof (shifted _ _ kt) as k'.
  pose proof (shifted _ _ mt) as m'.
  pose proof (shifted _ _ nt) as n'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 A frame eq_refl) as cube'.
  cbn [E length] in p',a',b',h',k',m',n'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 A))) in cube'.
  rewrite A_shift in cube'.
  assert (map_shift : forall u v, wk_ty 2 (mapT u v) = mapT (wk 2 u) (wk 2 v)).
  { intros u v. unfold wk_ty. rewrite ren_ty_as_sub.
    change (mapT (sub (fun i => var (2+i)) u) (sub (fun i => var (2+i)) v) =
      mapT (wk 2 u) (wk 2 v)). now rewrite <- !wk_as_sub. }
  rewrite map_shift in p',a',b'.
  unfold wk_ty in h', k', m', n'.
  rewrite !ren_ty_as_sub, !subst_eqm, <- !wk_as_sub in h', k'.
  rewrite !ren_ty_as_sub, !subst_eqq, <- !wk_as_sub in m', n'.
  destruct (diagonal_compared_cube_fields_typed (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 k) (wk 2 m) (wk 2 n) (var 1) Sigma (E ++ Gamma)
    checked (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' a' b' h' k' m' n' cube')
    as [Mt Pt].
  assert (e' : derivable Sigma (j_tm Gamma e ((ty_of M)[^ eq_point_data 1 A cube0]))).
  { unfold eq_point_data. now rewrite first_at. }
  assert (r' : derivable Sigma (j_tm Gamma r (R[^ e :: eq_point_data 1 A cube0]))).
  { unfold eq_point_data. now rewrite over_at. }
  pose proof (projected_comparison_pair_action_typed left A cube0 (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (faces M) P e r Sigma Gamma cube1 change checked ltac:(discriminate) ltac:(repeat constructor)
    A_type c0t gap c1t delta_t (shifted _ _ Wt) (shifted _ _ Xt) (shifted _ _ Bt) p' Mt Pt e' r') as result.
  unfold diagonal_compared_cube_pair_transport.
  destruct (projected_comparison_pair_action left A cube0 (wk 2 W) (wk 2 X) (wk 2 B) (wk 2 p)
    (faces M) P e r cube1 change) as [f s].
  change (derivable Sigma (j_tm Gamma f ((ty_of M)[^ [change;cube1]])) /\
    derivable Sigma (j_tm Gamma s (R[^ [f;change;cube1]]))) in result.
  now rewrite first_at, over_at in result.
Qed.
End Transport.
