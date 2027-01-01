(* Form the level-three fields over the original projection. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AppendedProjectedUnaryField ConeSubstitution DependentPairEvaluation DiagonalComparedCubeSuccessor DiagonalComparedCubes DiagonalComparedFields
  DiagonalComparedPostedCube EqualityCongruenceTyping EqualityPathTransport PostUnaryCube OrdinaryProjectedCarrier Presupposition ProjectedSuccessorFields ProjectedSuccessorOpen
  RelativeOnePairSubstitution RelativeOnePairTransport RelativeThreeProjectedBoundary RelativeTruncationProjectedFields RelativeTruncationComparisonStep RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport
  ResultTypeFormation SourceSubstitution Substitution UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section RelativeThree.
Context (X B p : tm).
Local Definition W := RelativeThreeProjectedBoundary.W X B p.
Local Definition a := RelativeThreeProjectedBoundary.a X B p.
Local Definition b := RelativeThreeProjectedBoundary.b X B p.
Local Definition h := RelativeThreeProjectedBoundary.h X B p.
Local Definition k := RelativeThreeProjectedBoundary.k X B p.
Local Definition m := RelativeThreeProjectedBoundary.m X B p.
Local Definition n := RelativeThreeProjectedBoundary.n X B p.
Local Definition f := RelativeThreeProjectedBoundary.first X B p.
Local Definition t := RelativeThreeProjectedBoundary.last X B p.
Local Definition post := RelativeThreeProjectedBoundary.post X B p.
Local Definition q := RelativeThreeProjectedBoundary.q X B p.
Local Definition A := RelativeThreeProjectedBoundary.posted X B p.
Local Definition x := post f.
Local Definition y := post t.
Local Definition seed := carrier_fields_base W X B p a.
Local Definition e0 := fst seed.
Local Definition r0 := snd seed.
Local Definition C := diagonal_compared_cube_open_first W X B p a b h k m n e0 r0.
Local Definition R := diagonal_compared_cube_open_over W X B p a b h k m n e0 r0.
Local Definition initial := diagonal_compared_posted_cube_pair W X B p a b h k m n f.
Local Definition terminal := diagonal_compared_posted_cube_pair W X B p a b h k m n t.
Local Definition H := diagonal_compared_cube_hom W X B p a b h k m n y.
Local Definition base := diagonal_compared_cube_base W X B p a b h k m n y.
Definition relative_three_projected_hom :=
  projected_successor_hom A C R x y (fst initial) (snd initial) (fst terminal) q H.
Definition relative_three_projected_base :=
  projected_successor_base B p A C R x y (fst initial) (snd initial) (fst terminal) (snd terminal) q H base.

Local Lemma fibre_hom z :
  sub_hom (at_ [z]) (diagonal_compared_cube_open_hom W X B p a b h k m n e0 r0) =
  diagonal_compared_cube_hom W X B p a b h k m n z.
Proof. exact (Logic.proj1 (diagonal_compared_cube_open_at W X B p a b h k m n z e0 r0)). Qed.
Local Lemma fibre_base z :
  sub (at_ [z]) (diagonal_compared_cube_open_base W X B p a b h k m n e0 r0) =
  diagonal_compared_cube_base W X B p a b h k m n z.
Proof. exact (Logic.proj2 (diagonal_compared_cube_open_at W X B p a b h k m n z e0 r0)). Qed.
Local Lemma C_at z : C[^ [z]] = ty_of (diagonal_compared_cube_hom W X B p a b h k m n z).
Proof.
  unfold C,diagonal_compared_cube_open_first. now rewrite <- ty_of_substitution,fibre_hom.
Qed.
Local Lemma R_at z r :
  R[^ [r;z]] = diagonal_compared_over B p (diagonal_compared_cube_hom W X B p a b h k m n z)
    (diagonal_compared_cube_base W X B p a b h k m n z) r.
Proof.
  rewrite <- dependent_pair_over_at_point_type.
  unfold dependent_pair_over_at_point,R,diagonal_compared_cube_open_over.
  rewrite projected_over_family_at.
  - rewrite fibre_hom,fibre_base.
    rewrite diagonal_compared_over_substitution.
    + rewrite !(SourceSubstitution.subst_args_cancel_wk [r]).
      set (M := diagonal_compared_cube_hom W X B p a b h k m n z).
      assert (drop : sub_hom (at_ [r]) (sub_hom (fun i => var (1+i)) M) = M).
      { transitivity (sub_hom var M).
        - apply RelativeOnePairSubstitution.sub_hom_comp. intro i.
          exact (SourceSubstitution.subst_args_cancel_wk [r] (var i)).
        - assert (faces_same : forall chain : list (kind * tm * tm), map (fun '(k,u,v) => (k,sub var u,sub var v)) chain = chain).
          { induction chain as [|[[k u] v] rest IH]; [reflexivity|].
            cbn [map]. rewrite IH, !sub_tm_identity by (intro i; reflexivity). reflexivity. }
          destruct M as [[[inputs output]|] gap chain].
          + unfold sub_hom. cbn [base_of gap_of faces option_map].
            rewrite faces_same, sub_args_identity, sub_tm_identity by (intro i; reflexivity). reflexivity.
          + unfold sub_hom. cbn [base_of gap_of faces option_map]. now rewrite faces_same. }
      unfold ProjectedSuccessorOpen.shift.
      now rewrite drop.
    + unfold diagonal_compared_cube_hom,diagonal_compared_seeded_cube_hom,relative_comparison_hom,
        diagonal_compared_seeded_hom. discriminate.
    + unfold diagonal_compared_cube_hom,diagonal_compared_seeded_cube_hom,relative_comparison_hom,
        diagonal_compared_seeded_hom. discriminate.
  - unfold diagonal_compared_cube_open_hom,projected_successor_open_hom,
      projected_successor_hom,relative_comparison_hom,ProjectedSuccessorOpen.H',ProjectedSuccessorOpen.H. discriminate.
  - unfold diagonal_compared_cube_open_hom,projected_successor_open_hom,
      projected_successor_hom,relative_comparison_hom,ProjectedSuccessorOpen.H',ProjectedSuccessorOpen.H. discriminate.
Qed.

Theorem relative_three_projected_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma (ty_of relative_three_projected_hom)) /\
  derivable Sigma (j_tm Gamma relative_three_projected_base
    (ty_of (unary_post_result_hom B p relative_three_projected_hom))).
Proof.
  intros checked Xt Bt pt.
  destruct (relative_three_boundary_typed X B p Sigma Gamma checked Xt Bt pt)
    as (Wt & at' & bt & ht & kt & mt & nt & ft & tt & qt).
  fold x y A in qt.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked qt)))
    as [xt yt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed_t.
  assert (seed_both : derivable Sigma (j_tm Gamma e0
    (relative_zero_field_type W X B p a a (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a
      (RelativeOnePairTransport.open_center W X B p a) e0))).
  { unfold e0,r0,seed. destruct (carrier_fields_base W X B p a). exact seed_t. }
  destruct seed_both as [e0t r0t].
  destruct (diagonal_compared_cube_open_formed W X B p a b h k m n e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt e0t r0t) as [Ct Rt].
  change (derivable Sigma (j_ty (A :: Gamma) C)) in Ct.
  change (derivable Sigma (j_ty (C :: A :: Gamma) R)) in Rt.
  destruct (diagonal_compared_posted_cube_pair_typed W X B p a b h k m Sigma Gamma n f
    checked Wt Xt Bt pt at' bt ht kt mt nt ft) as [e_xt r_xt].
  destruct (diagonal_compared_posted_cube_pair_typed W X B p a b h k m Sigma Gamma n t
    checked Wt Xt Bt pt at' bt ht kt mt nt tt) as [e_yt r_yt].
  fold initial x in e_xt,r_xt. fold terminal y in e_yt,r_yt.
  rewrite <- C_at in e_xt,e_yt.
  change (derivable Sigma (j_tm Gamma (snd initial) (diagonal_compared_over B p
    (diagonal_compared_cube_hom W X B p a b h k m n x)
    (diagonal_compared_cube_base W X B p a b h k m n x) (fst initial)))) in r_xt.
  change (derivable Sigma (j_tm Gamma (snd terminal) (diagonal_compared_over B p H base (fst terminal)))) in r_yt.
  unfold H,base in r_yt. rewrite <- R_at in r_xt,r_yt.
  pose proof (diagonal_compared_cube_fields_typed W X B p a b h k m n y Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt yt) as [_ base_t].
  fold H base in base_t.
  assert (C_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [x]])))).
  { rewrite C_at. unfold diagonal_compared_cube_hom,diagonal_compared_seeded_cube_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (C_shape : forall u v, eqT (C[^ [x]]) u v = cell Eq 1 (C[^ [x]]) u v).
  { intros. rewrite C_at in e_xt |- *.
    unfold diagonal_compared_cube_hom, diagonal_compared_seeded_cube_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom in e_xt |- *.
    rewrite !ReflexivityTemplate.reflexivity_type_add_face in e_xt |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked e_xt))). }
  unfold relative_three_projected_hom,relative_three_projected_base.
  eapply (projected_successor_fields_typed B p A C R x y _ _ _ _ q H base Sigma Gamma
    checked At Ct Rt xt yt qt e_xt r_xt e_yt r_yt (C_at y) (R_at y)).
  - unfold H,diagonal_compared_cube_hom,diagonal_compared_seeded_cube_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - intros. unfold H,diagonal_compared_cube_hom,diagonal_compared_seeded_cube_hom,
      RelativeTruncationComparisonStep.relative_comparison_hom in base_t |- *.
    rewrite !unary_post_result_type_snoc in base_t |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked base_t))).
  - unfold A,RelativeThreeProjectedBoundary.posted.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - exact C_gap.
  - exact C_shape.
  - unfold C,diagonal_compared_cube_open_first,diagonal_compared_cube_open_hom,projected_successor_open_hom,
      projected_successor_hom,RelativeTruncationComparisonStep.relative_comparison_hom.
    rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate.
  - unfold R,diagonal_compared_cube_open_over,diagonal_compared_over,eqT. discriminate.
Qed.
End RelativeThree.

Definition relative_three_projected_type X B p := ty_of (relative_three_projected_hom X B p).
Definition append_relative_three es i B p :=
  append_projected_unary_field es (relative_three_projected_type (var i) B p)
    (relative_three_projected_base (var i) B p).

Theorem append_relative_three_formed Sigma Gamma es i B p :
  definitions_ok Sigma ->
  first_signature_over Sigma Gamma es ->
  placed FirstOnly [] [] None (Sg First es) ->
  proj_of es i = Some (p,B) ->
  first_signature_over Sigma Gamma (append_relative_three es i B p).
Proof.
  intros checked formed placed0 projection.
  destruct (ordinary_projected_carrier_typed Sigma Gamma es i p B checked formed projection)
    as [X_t [B_t p_t]].
  destruct (relative_three_projected_fields_typed (var i) B p Sigma (sg_ctx es ++ Gamma)
    checked X_t B_t p_t) as [first_t base_t].
  unfold append_relative_three,relative_three_projected_type.
  eapply (iterated_diagonal_comparison_fields_formed Sigma Gamma es i B p 5 1
    (faces (relative_three_projected_hom (var i) B p))).
  - exact checked.
  - exact formed.
  - exact placed0.
  - exact projection.
  - repeat constructor.
  - discriminate.
  - exact first_t.
  - exact base_t.
Qed.
