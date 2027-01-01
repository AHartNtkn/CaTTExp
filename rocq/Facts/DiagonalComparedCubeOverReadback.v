From Stdlib Require Import List.
(* Read the supplied higher over witness against the actual
   transported and terminal level-one over witnesses. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DiagonalComparedCubes DiagonalComparedFields DiagonalRetractionPasting
  ConeSubstitution DiagonalComparedPairOpen EqualityPathTransport EqualityPointElimination PostUnaryEqComparison Presupposition PullbackFormation RelativeComparisonOverReadback
  RelativeOnePairTransport RelativeZeroFieldTransport RelativeZeroInnerTransport RelativeZeroOverTransport
  ResultTypeFormation RelativeTruncationComparisonStep RenamingSound RenamingSyntax RelativeOnePairSubstitution SourceSubstitution
  UnaryComparedFieldsCenter UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Readback.
Context (W X B p a b h k m n cube e r : tm).
Local Definition A := DiagonalComparedCubes.A W X B p a b h k.
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition image := DiagonalComparedCubes.image W X B p a b h k.
Local Definition seed := carrier_fields_base W X B p a.
Local Definition e0 := fst seed.
Local Definition r0 := snd seed.
Local Definition pair t := relative_one_posted_square_fields W X B p a b h k t e0 r0.
Local Definition transported :=
  relative_one_pair_transport true W X B p a b h k (image m) (image n) e0 r0 cube (fst (pair m)) (snd (pair m)).
Local Definition H := diagonal_compared_seeded_hom W X B p a b h k (image n) e0 r0.
Local Definition base := diagonal_compared_seeded_base W X B p a b h k (image n) e0 r0.
Local Definition K := ty_of (unary_post_result_hom B p H).
Local Definition e_type := diagonal_compared_cube_hom W X B p a b h k m n cube.
Local Definition r_base := diagonal_compared_cube_base W X B p a b h k m n cube.
Local Definition target := diagonal_compared_over B p H base (fst transported).
Local Definition moved :=
  relative_comparison_over_transport B p H base (fst transported) (fst (pair n)) (snd (pair n)) e.
Definition diagonal_compared_cube_over_readback :=
  relative_comparison_over_readback B p H base (fst transported) (fst (pair n)) (snd transported) (snd (pair n)) e r.

Local Lemma cube_pair_payload_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma cube (eqT A (image m) (image n))) ->
  derivable Sigma (j_tm Gamma (fst transported) (ty_of H)) /\
  derivable Sigma (j_tm Gamma (snd transported) target) /\
  derivable Sigma (j_tm Gamma (fst (pair n)) (ty_of H)) /\
  derivable Sigma (j_tm Gamma (snd (pair n)) (diagonal_compared_over B p H base (fst (pair n)))) /\
  derivable Sigma (j_tm Gamma base K).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct.
  pose proof (carrier_fields_base_typed W X B p a Sigma Gamma checked Wt Xt Bt pt at') as seed_t.
  change (derivable Sigma (j_tm Gamma e0
    (relative_zero_field_type W X B p a a (RelativeOnePairTransport.open_center W X B p a))) /\
    derivable Sigma (j_tm Gamma r0
    (relative_zero_over_type W X B p a a (RelativeOnePairTransport.open_center W X B p a) e0))) in seed_t.
  destruct seed_t as [e0t r0t].
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k m e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt e0t r0t) as mt_pair.
  pose proof (relative_one_posted_square_fields_typed W X B p a b h k n e0 r0 Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt nt e0t r0t) as nt_pair.
  change (let (f,s) := pair m in
    derivable Sigma (j_tm Gamma f (ty_of (diagonal_compared_seeded_hom W X B p a b h k (image m) e0 r0))) /\
    derivable Sigma (j_tm Gamma s (diagonal_compared_over B p
      (diagonal_compared_seeded_hom W X B p a b h k (image m) e0 r0)
      (diagonal_compared_seeded_base W X B p a b h k (image m) e0 r0) f))) in mt_pair.
  change (let (f,s) := pair n in derivable Sigma (j_tm Gamma f (ty_of H)) /\
    derivable Sigma (j_tm Gamma s (diagonal_compared_over B p H base f))) in nt_pair.
  pose proof (pull_typed _ _ _ _ _ _ _ checked Xt Xt Bt pt pt) as Dt.
  pose proof (diagonal_typed _ _ _ _ _ checked Xt Bt pt) as dt.
  assert (image_t : forall t, derivable Sigma (j_tm Gamma t (eqq W X a b h k)) ->
    derivable Sigma (j_tm Gamma (image t) A)).
  { intros t tt.
    pose proof (post_unary_eq_comparison_typed Sigma Gamma W X D a b h k t d
      checked Wt Xt Dt dt at' bt ht kt tt) as ip.
    cbv zeta in ip. rewrite post_unary_eq_comparison_type in ip. exact ip. }
  destruct (pair m) as [me mr] eqn:pair_m.
  cbn zeta in mt_pair. destruct mt_pair as [met mrt].
  pose proof (relative_one_pair_transport_typed true W X B p a b h k (image m) (image n) e0 r0
    Sigma Gamma cube me mr checked Wt Xt Bt pt at' bt ht kt (image_t _ mt) (image_t _ nt) ct e0t r0t)
    as transported_t.
  specialize (transported_t met mrt).
  assert (pair_eq : transported =
    relative_one_pair_transport true W X B p a b h k (image m) (image n) e0 r0 cube me mr).
  { unfold transported. now rewrite pair_m. }
  assert (moved_over : derivable Sigma (j_tm Gamma (snd transported) target)).
  { unfold target. rewrite pair_eq.
    destruct (relative_one_pair_transport true W X B p a b h k (image m) (image n) e0 r0 cube me mr).
    exact (Logic.proj2 transported_t). }
  assert (terminal_over : derivable Sigma (j_tm Gamma (snd (pair n))
      (diagonal_compared_over B p H base (fst (pair n))))).
  { destruct (pair n). exact (Logic.proj2 nt_pair). }
  assert (base_type : derivable Sigma (j_tm Gamma base K)).
  { destruct (diagonal_compared_seeded_fields_typed W X B p a b h k (image n) e0 r0 Sigma Gamma
      checked Wt Xt Bt pt at' bt ht kt (image_t _ nt) e0t r0t) as [_ base_t].
    exact base_t. }
  split.
  - rewrite pair_eq. destruct (relative_one_pair_transport true W X B p a b h k (image m) (image n) e0 r0 cube me mr).
    exact (Logic.proj1 transported_t).
  - split; [exact moved_over|]. split.
    + destruct (pair n). exact (Logic.proj1 nt_pair).
    + exact (conj terminal_over base_type).
Qed.

Theorem diagonal_compared_cube_over_readback_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma cube (eqT A (image m) (image n))) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p e_type r_base e)) ->
  derivable Sigma (j_tm Gamma diagonal_compared_cube_over_readback
    (eqT target moved (snd transported))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct rt.
  destruct (cube_pair_payload_typed Sigma Gamma checked Wt Xt Bt pt at' bt ht kt mt nt ct)
    as (_ & moved_over & _ & terminal_over & base_type).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked base_type)) as K_t.
  unfold target, diagonal_compared_over in moved_over, terminal_over.
  fold K in moved_over, terminal_over.
  assert (K_shape : forall x y, eqT K x y = cell Eq (unary_post_gap H) K x y).
  { intros x y. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ K_t). }
  rewrite K_shape in moved_over, terminal_over.
  pose proof (relative_comparison_over_readback_typed B p H base (fst transported) (fst (pair n))
    (snd transported) (snd (pair n)) e r Sigma Gamma checked moved_over terminal_over rt) as result.
  unfold target, diagonal_compared_over. fold K. rewrite K_shape.
  exact result.
Qed.
Local Definition last := DiagonalComparedFields.f W X B p a b k e0 r0.
Local Definition first := DiagonalComparedFields.e W X B p a b h k (image n) e0 r0.
Local Definition l := DiagonalComparedFields.l W X B p a b k.
Local Definition u := DiagonalComparedFields.r W X B p a b k.
Local Definition faces0 := [(Eq,a,b);(Eq,l,u)].
Local Definition P := UnaryPostCongruence.F W X B p (faces0 ++ [(Eq,first,last)]).
Local Definition R := sub_ty (up_sub 1 (at_ [image n])) (diagonal_compared_pair_open_over W X B p a b h k e0 r0).
Local Definition back := equality_point_transport false 1 (ty_of H) (fst (pair n)) (fst transported) e R (snd (pair n)).

Local Lemma over_family_shape : R = cell Eq 1 (wk_ty 1 K) P (wk 1 base).
Proof.
  unfold R, diagonal_compared_pair_open_over, DiagonalComparedPairOpen.H, DiagonalComparedPairOpen.base.
  rewrite diagonal_compared_over_substitution by discriminate.
  assert (ambient : forall t, sub (up_sub 1 (at_ [image n])) (wk 2 t) = wk 1 t).
  { intro t. change (sub (up_sub 1 (at_ [image n])) (wk (1+1) t) = wk 1 t).
    rewrite <- wk_add, sub_wk_ambient. now rewrite (SourceSubstitution.subst_args_cancel_wk [image n]). }
  rewrite !ambient.
  assert (hom_shift : forall J,
    sub_hom (up_sub 1 (at_ [image n])) (sub_hom (fun i => var (1+i)) J) =
    sub_hom (fun i => var (1+i)) (sub_hom (at_ [image n]) J)).
  { intro J. transitivity (sub_hom (fun i => wk 1 (sub (at_ [image n]) (var i))) J).
    - apply RelativeOnePairSubstitution.sub_hom_comp. intros i.
      change (up_sub 1 (at_ [image n]) (1+i) = wk 1 (sub (at_ [image n]) (var i))). now rewrite up_sub_shift.
    - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp. intro i. now rewrite <- wk_as_sub. }
  rewrite hom_shift, sub_wk_ambient.
  rewrite diagonal_compared_seeded_hom_substitution, diagonal_compared_seeded_base_substitution.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [image n]).
  fold H base.
  assert (P_shape : P = term (postc (Cel (sub_hom (fun i => var (1+i)) H) (var 0)) (wk 1 B) (wk 1 p))).
  { reflexivity. }
  rewrite P_shape.
  assert (K_shift : wk_ty 1 K = ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) (sub_hom (fun i => var (1+i)) H))).
  { unfold wk_ty, K. rewrite ren_ty_as_sub, <- ty_of_substitution.
    rewrite unary_post_result_hom_substitution by (unfold H, diagonal_compared_seeded_hom; discriminate || reflexivity).
    now rewrite <- !wk_as_sub. }
  unfold diagonal_compared_over. rewrite K_shift.
  reflexivity.
Qed.

Theorem diagonal_compared_cube_pair_over_comparison_typed Sigma Gamma :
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
  derivable Sigma (j_tm Gamma cube (eqT A (image m) (image n))) ->
  derivable Sigma (j_tm Gamma e (ty_of e_type)) ->
  derivable Sigma (j_tm Gamma r (diagonal_compared_over B p e_type r_base e)) ->
  derivable Sigma (j_tm Gamma (fst transported) (ty_of H)) /\
  derivable Sigma (j_tm Gamma (snd transported) target) /\
  derivable Sigma (j_tm Gamma (fst (pair n)) (ty_of H)) /\
  derivable Sigma (j_tm Gamma (snd (pair n)) (diagonal_compared_over B p H base (fst (pair n)))) /\
  exists path, derivable Sigma (j_tm Gamma path (eqT target back (snd transported))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt mt nt ct et rt.
  destruct (cube_pair_payload_typed Sigma Gamma checked Wt Xt Bt pt at' bt ht kt mt nt ct)
    as (moved_first & moved_over & terminal_first & terminal_over & base_type).
  split; [exact moved_first|]. split; [exact moved_over|].
  split; [exact terminal_first|]. split; [exact terminal_over|].
  pose proof (diagonal_compared_cube_over_readback_typed Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt mt nt ct rt) as readback.
  assert (H_shape : H = with_face (Hom (Some ([W], X)) 1 faces0) Eq first last) by reflexivity.
  assert (T_shape : ty_of H = cell Eq 1 (ty_of (Hom (Some ([W], X)) 1 faces0)) first last).
  { rewrite H_shape, ReflexivityTemplate.reflexivity_type_add_face. reflexivity. }
  assert (K_shape : K = cell Eq 1 (ty_of (unary_post_result_hom B p (Hom (Some ([W], X)) 1 faces0)))
    (term (postc (Cel (Hom (Some ([W], X)) 1 faces0) first) B p))
    (term (postc (Cel (Hom (Some ([W], X)) 1 faces0) last) B p))).
  { unfold K. now rewrite H_shape, unary_post_result_type_snoc. }
  assert (e_shape : ty_of e_type = cell Eq 1 (ty_of H) (fst transported) (fst (pair n))).
  { unfold e_type, diagonal_compared_cube_hom, diagonal_compared_seeded_cube_hom, relative_comparison_hom.
    now rewrite ReflexivityTemplate.reflexivity_type_add_face. }
  assert (target_shape : target = cell Eq 1 K (term (postc (Cel H (fst transported)) B p)) base).
  { unfold target, diagonal_compared_over. fold K. rewrite K_shape. reflexivity. }
  assert (terminal_shape : diagonal_compared_over B p H base (fst (pair n)) =
    cell Eq 1 K (term (postc (Cel H (fst (pair n))) B p)) base).
  { unfold diagonal_compared_over. fold K. rewrite K_shape. reflexivity. }
  rewrite e_shape in et.
  pose proof moved_over as rm. pose proof terminal_over as rs.
  rewrite target_shape in rm. rewrite terminal_shape in rs.
  destruct (unary_compared_over_transport_inhabited W X B p faces0 first last base
    (fst transported) (fst (pair n)) (snd transported) (snd (pair n)) e Sigma Gamma
    checked ltac:(repeat constructor) Wt Xt Bt pt base_type moved_first terminal_first rm rs et)
    as [_ [comparison comparison_t]].
  assert (comparison_aligned : derivable Sigma (j_tm Gamma comparison (eqT target back moved))).
  { unfold back. rewrite over_family_shape.
    rewrite T_shape, K_shape, target_shape, H_shape. exact comparison_t. }
  assert (target_t : derivable Sigma (j_ty Gamma target)).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked moved_over)). }
  assert (shape : forall x y, eqT target x y = cell Eq 1 target x y).
  { intros. rewrite target_shape in target_t |- *. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ target_t). }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 target))).
  { rewrite target_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  rewrite shape in comparison_aligned, readback.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked comparison_aligned))) as [back_t moved_t].
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 target back moved (snd transported)
    comparison diagonal_compared_cube_over_readback checked target_t gap back_t moved_t moved_over
    comparison_aligned readback) as path_t.
  rewrite <- shape in path_t. eexists; exact path_t.
Qed.
End Readback.
