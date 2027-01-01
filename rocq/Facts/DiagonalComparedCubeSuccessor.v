(* The existing cube fields are an instance of the projected successor. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedCubes DiagonalComparedFields
  DiagonalComparedPairNaturality DiagonalComparedPairOpen EqualityPathTransport PostUnaryEqComparison Presupposition ProjectedSuccessorFields ProjectedSuccessorOpen RelativeOnePairSubstitution RenamingSound SourceSubstitution
  PullbackFormation RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroOverTransport ResultTypeFormation UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Cube.
Context (W X B p a b h k m n cube e0 r0 : tm).
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition C := diagonal_compared_pair_open_first W X B p a b h k e0 r0.
Local Definition R := diagonal_compared_pair_open_over W X B p a b h k e0 r0.
Local Definition x := DiagonalComparedCubes.image W X B p a b h k m.
Local Definition y := DiagonalComparedCubes.image W X B p a b h k n.
Local Definition initial := relative_one_posted_square_fields W X B p a b h k m e0 r0.
Local Definition terminal := relative_one_posted_square_fields W X B p a b h k n e0 r0.
Local Definition H := diagonal_compared_seeded_hom W X B p a b h k y e0 r0.
Local Definition base := diagonal_compared_seeded_base W X B p a b h k y e0 r0.
Local Definition next_hom :=
  projected_successor_hom A C R x y (fst initial) (snd initial) (fst terminal) cube H.
Local Definition next_base :=
  projected_successor_base B p A C R x y (fst initial) (snd initial) (fst terminal) (snd terminal) cube H base.

Lemma diagonal_compared_cube_successor_shapes :
  diagonal_compared_seeded_cube_hom W X B p a b h k m n cube e0 r0 = next_hom /\
  diagonal_compared_seeded_cube_base W X B p a b h k m n cube e0 r0 = next_base.
Proof.
  unfold diagonal_compared_seeded_cube_hom, diagonal_compared_seeded_cube_base,
    next_hom,next_base,projected_successor_hom,projected_successor_base,
    ProjectedSuccessorFields.moved,DiagonalComparedCubes.transported.
  pose proof (DiagonalComparedPairNaturality.pair_shape W X B p a b h k e0 r0 x (fst initial) (snd initial) y cube)
    as action. unfold DiagonalComparedPairNaturality.pair in action.
  unfold x,y,initial in action. unfold DiagonalComparedCubes.initial,DiagonalComparedCubes.at_image. rewrite action.
  split; reflexivity.
Qed.

Local Definition cube_path := cell Eq 1 A x y.

Definition diagonal_compared_cube_open_hom :=
  projected_successor_open_hom W X (faces H) A C R x y (fst initial) (snd initial) (fst terminal).
Definition diagonal_compared_cube_open_base :=
  projected_successor_open_base W X B p (faces H) base A C R x y
    (fst initial) (snd initial) (fst terminal) (snd terminal).
Definition diagonal_compared_cube_open_first := ty_of diagonal_compared_cube_open_hom.
Definition diagonal_compared_cube_open_over :=
  diagonal_compared_over (wk 2 B) (wk 2 p)
    (sub_hom (fun i => var (1+i)) diagonal_compared_cube_open_hom) (wk 1 diagonal_compared_cube_open_base) (var 0).

Local Lemma face_data : base_of H = Some ([W],X) /\ gap_of H = 1 /\
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces H) /\ faces H <> [].
Proof. unfold H, diagonal_compared_seeded_hom. repeat split; try reflexivity; try discriminate; repeat constructor. Qed.
Local Lemma H_rebuild : Hom (Some ([W],X)) 1 (faces H) = H.
Proof. unfold H,diagonal_compared_seeded_hom. reflexivity. Qed.

Lemma diagonal_compared_cube_open_at :
  sub_hom (at_ [cube]) diagonal_compared_cube_open_hom =
    diagonal_compared_seeded_cube_hom W X B p a b h k m n cube e0 r0 /\
  sub (at_ [cube]) diagonal_compared_cube_open_base =
    diagonal_compared_seeded_cube_base W X B p a b h k m n cube e0 r0.
Proof.
  destruct face_data as (_ & _ & _ & positive).
  pose proof (projected_successor_open_at W X B p (faces H) base A C R x y
    (fst initial) (snd initial) (fst terminal) (snd terminal) cube positive) as [first over].
  unfold ProjectedSuccessorOpen.H in first,over. rewrite H_rebuild in first,over.
  destruct diagonal_compared_cube_successor_shapes as [hom_shape base_shape].
  rewrite hom_shape,base_shape. exact (conj first over).
Qed.

Local Lemma lower_over_at :
  sub_ty (up_sub 1 (at_ [y])) R =
  diagonal_compared_over (wk 1 B) (wk 1 p) (sub_hom (fun i => var (1+i)) H) (wk 1 base) (var 0).
Proof.
  unfold R,diagonal_compared_pair_open_over.
  rewrite projected_over_family_at.
  - unfold H,base,DiagonalComparedPairOpen.H,DiagonalComparedPairOpen.base.
    rewrite diagonal_compared_seeded_hom_substitution, diagonal_compared_seeded_base_substitution.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [y]).
  - unfold DiagonalComparedPairOpen.H, diagonal_compared_seeded_hom. discriminate.
  - unfold DiagonalComparedPairOpen.H, diagonal_compared_seeded_hom. discriminate.
Qed.

Theorem diagonal_compared_cube_open_formed Sigma Gamma :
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
  let center := RelativeOnePairTransport.open_center W X B p a in
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_ty (cube_path :: Gamma) diagonal_compared_cube_open_first) /\
  derivable Sigma (j_ty (diagonal_compared_cube_open_first :: cube_path :: Gamma) diagonal_compared_cube_open_over).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt center e0t r0t.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  assert (image_typed : forall t, derivable Sigma (j_tm Gamma t (eqq W X a b h k)) ->
    derivable Sigma (j_tm Gamma (DiagonalComparedCubes.image W X B p a b h k t) A)).
  { intros t tt.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X _ a b h k t _
      checked Wt Xt Dt dt at' bt ht kt tt) as posted.
    cbv zeta in posted. rewrite post_unary_eq_comparison_type in posted. exact posted. }
  pose proof (image_typed m mt) as xt. pose proof (image_typed n nt) as yt.
  fold x in xt. fold y in yt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  destruct (diagonal_compared_pair_open_formed W X B p a b h k e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt At e0t r0t) as [Ct Rt].
  assert (posted_pair : forall t, derivable Sigma (j_tm Gamma t (eqq W X a b h k)) ->
    let z := DiagonalComparedCubes.image W X B p a b h k t in
    let pair := relative_one_posted_square_fields W X B p a b h k t e0 r0 in
    derivable Sigma (j_tm Gamma (fst pair) (C[^ [z]])) /\
    derivable Sigma (j_tm Gamma (snd pair) (R[^ [fst pair;z]]))).
  { intros t tt z pair. unfold C,R. rewrite diagonal_compared_pair_first_at, diagonal_compared_pair_over_at.
    pose proof (relative_one_posted_square_fields_typed W X B p a b h k t e0 r0 Sigma Gamma
      checked Wt Xt Bt pt at' bt ht kt tt e0t r0t) as typed.
    fold pair in typed. destruct pair. exact typed. }
  destruct (posted_pair m mt) as [e_mt r_mt].
  destruct (posted_pair n nt) as [e_nt r_nt].
  pose proof (diagonal_compared_seeded_fields_typed W X B p a b h k y e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt yt e0t r0t) as [_ base_t].
  fold H base in base_t.
  assert (C_at : C[^ [y]] = ty_of H) by (unfold C,H; apply diagonal_compared_pair_first_at).
  assert (A_shape : exists T f t, A = cell Eq 1 T f t) by (eexists _,_,_; reflexivity).
  assert (C_shape : exists T f t, C[^ [x]] = cell Eq 1 T f t).
  { unfold C. rewrite DiagonalComparedPairNaturality.point_first_shape. eexists _,_,_. reflexivity. }
  assert (C_cells : C <> star).
  { unfold C,diagonal_compared_pair_open_first,DiagonalComparedPairOpen.H,diagonal_compared_seeded_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate. }
  assert (R_cells : R <> star).
  { unfold R,diagonal_compared_pair_open_over,diagonal_compared_over,eqT. discriminate. }
  destruct face_data as (_ & _ & all & positive).
  pose proof (projected_successor_open_fields_typed W X B p (faces H) base A C R x y
    (fst initial) (snd initial) (fst terminal) (snd terminal) Sigma Gamma) as upper.
  unfold ProjectedSuccessorOpen.H,ProjectedSuccessorOpen.H' in upper. rewrite H_rebuild in upper.
  destruct (upper checked positive all At Ct Rt xt yt e_mt r_mt e_nt r_nt base_t C_at lower_over_at
    A_shape C_shape C_cells R_cells) as [first_t over_t].
  fold cube_path in first_t,over_t.
  fold diagonal_compared_cube_open_hom diagonal_compared_cube_open_first diagonal_compared_cube_open_base in first_t,over_t.
  split; [exact first_t|].
  assert (frame : derivable Sigma (j_ctx (cube_path :: Gamma))).
  { exact (Presupposition.type_context _ _ _ first_t). }
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma [cube_path] t T checked frame typed) as weak.
  assert (first_shape : diagonal_compared_cube_open_hom =
    Hom (Some ([wk 1 W],wk 1 X)) 1 (faces diagonal_compared_cube_open_hom)).
  { unfold diagonal_compared_cube_open_hom, projected_successor_open_hom, projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom, ProjectedSuccessorOpen.H',
      ProjectedSuccessorOpen.H, ProjectedSuccessorOpen.shift.
    now rewrite !wk_as_sub. }
  assert (face_shape : exists f t, faces diagonal_compared_cube_open_hom =
    map (fun '(k,l,r) => (k,wk 1 l,wk 1 r)) (faces H) ++ [(Eq,f,t)]).
  { unfold diagonal_compared_cube_open_hom, projected_successor_open_hom, projected_successor_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom, ProjectedSuccessorOpen.H',
      ProjectedSuccessorOpen.H, ProjectedSuccessorOpen.shift.
    assert (map_shape : map (fun '(k,l,r) => (k,sub (fun i => var (1+i)) l,sub (fun i => var (1+i)) r)) (faces H) =
      map (fun '(k,l,r) => (k,wk 1 l,wk 1 r)) (faces H)).
    { apply map_ext. intros [[label l] r]. now rewrite !wk_as_sub. }
    cbn [sub_hom with_face faces]. rewrite map_shape. eexists _,_. reflexivity. }
  destruct face_shape as (f & t & face_shape).
  assert (all' : Forall (fun face : kind * tm * tm => fst (fst face) = Eq) (faces diagonal_compared_cube_open_hom)).
  { rewrite face_shape. apply Forall_app. split; [|repeat constructor].
    apply Forall_map. eapply Forall_impl; [|exact all]. intros [[label l] r]. exact (fun eq => eq). }
  assert (positive' : faces diagonal_compared_cube_open_hom <> []).
  { rewrite face_shape. intro no_face. apply app_eq_nil in no_face. destruct no_face as [_ no_face]. discriminate. }
  unfold diagonal_compared_cube_open_first in first_t |- *.
  unfold diagonal_compared_cube_open_over. rewrite first_shape in first_t,over_t |- *.
  change (derivable Sigma (j_ty (ty_of (Hom (Some ([wk 1 W], wk 1 X)) 1 (faces diagonal_compared_cube_open_hom)) :: cube_path :: Gamma)
    (diagonal_compared_over (wk 2 B) (wk 2 p) (sub_hom (fun i => var (1+i))
      (Hom (Some ([wk 1 W], wk 1 X)) 1 (faces diagonal_compared_cube_open_hom)))
      (wk 1 diagonal_compared_cube_open_base) (var 0)))).
  replace (wk 2 B) with (wk 1 (wk 1 B)) by exact (wk_add 1 1 B).
  replace (wk 2 p) with (wk 1 (wk 1 p)) by exact (wk_add 1 1 p).
  exact (diagonal_compared_over_formed Sigma (cube_path :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (faces diagonal_compared_cube_open_hom) diagonal_compared_cube_open_base checked all' positive'
    (weak _ _ Wt) (weak _ _ Xt) (weak _ _ Bt) (weak _ _ pt) first_t over_t).
Qed.
End Cube.
