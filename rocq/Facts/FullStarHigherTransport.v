(* Type the exact two-dimensional transport used in the filler annotation (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DependentCellPairContext DependentPairPathTyping EqualityPointElimination
  EqualityTelescopeFormation FamilyPairContextFormation FamilyPairEqualityTransport FamilyPairEqualityTransportSyntax
  FibrationPremiseTyping StructurePairComparisonActions FullStarClassifierFormation FullStarTransportValueTyping
  ProductProjectionTyping PullbackFormation PullbackPairProjection Presupposition RenamingSound ResultTypeFormation SignatureOverCellPartsSubstitution
  SourceSubstitution StructurePairSubstitution TypedRenaming.
Import ListNotations.

Local Lemma unary_transport_substitution f v s G W X l r a :
  length G = fib_size ->
  let A := cell To (gap_at s) (mapT W X) l r in
  let A' := cell To (gap_at s) (mapT (sub f W) (sub f X)) (sub f l) (sub f r) in
  sub_pair f (transport 1 (Fam v s G) (view A) a) =
  transport 1 (Fam v s (sub_args f G)) (view A') (sub f a).
Proof.
  intros width A A'. destruct v.
  - change (sub_pair f (comma_pair (Fam Cocart s G) W X To l r a) = transport 1 (Fam Cocart s (sub_args f G)) (view A') (sub f a)).
    now rewrite SignatureOverCellPartsSubstitution.comma_pair_substitution.
  - change (sub_pair f (comma_pair (Fam Cart s G) W X To r l a) = transport 1 (Fam Cart s (sub_args f G)) (view A') (sub f a)).
    now rewrite SignatureOverCellPartsSubstitution.comma_pair_substitution.
Qed.

Local Lemma unary_transport_weaken n v s G W X l r a :
  length G = fib_size ->
  let A := cell To (gap_at s) (mapT W X) l r in
  wk_pair n (transport 1 (Fam v s G) (view A) a) =
  transport 1 (wk_fam n (Fam v s G)) (view (wk_ty n A)) (wk n a).
Proof.
  intros width A.
  unfold A.
  rewrite StructurePairComparisonActions.weaken_pair_as_sub, unary_transport_substitution by exact width.
  assert (parts : sub_args (fun i => var (n+i)) G = map (wk n) G).
  { apply map_ext. intro t. symmetry. apply wk_as_sub. }
  now rewrite parts, <- !wk_as_sub.
Qed.

Local Lemma unary_transport_endpoint_action v s G W X l r x h :
  length G = fib_size ->
  let A := cell To (gap_at s) (mapT W X) l r in
  sub_pair (at_ [h;x])
    (transport 1 (wk_fam 2 (Fam v s G)) (view (wk_ty 2 A)) (var 1)) =
  transport 1 (Fam v s G) (view A) x.
Proof.
  intros width A.
  change (sub_pair (at_ [h;x]) (transport 1 (Fam v s (map (wk 2) G))
    (view (cell To (gap_at s) (mapT (wk 2 W) (wk 2 X)) (wk 2 l) (wk 2 r))) (var 1)) = transport 1 (Fam v s G) (view A) x).
  rewrite unary_transport_substitution by now rewrite length_map.
  assert (parts : sub_args (at_ [h;x]) (map (wk 2) G) = G).
  { unfold sub_args. rewrite map_map.
    transitivity (map (fun t => t) G); [apply map_ext|apply map_id].
    exact (SourceSubstitution.subst_args_cancel_wk [h;x]). }
  assert (cancel : forall t, sub (at_ [h;x]) (wk 2 t) = t)
    by exact (SourceSubstitution.subst_args_cancel_wk [h;x]).
  now rewrite parts, !cancel.
Qed.

Local Lemma typed_unary_comparison Σ Γ v s G W X l r a b :
  definitions_ok Σ -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ l (mapT W X)) -> derivable Σ (j_tm Γ r (mapT W X)) ->
  let A := cell To (gap_at s) (mapT W X) l r in
  derivable Σ (j_tm Γ a A) -> derivable Σ (j_tm Γ b A) ->
  let F := Fam v s G in
  let P := transport 1 F (view A) a in let Q := transport 1 F (view A) b in
  derivable Σ (j_ctx (eq_snd_over P Q :: eq_fst P Q :: Γ)).
Proof.
  intros checked family W_type X_type l_type r_type A a_type b_type F P Q.
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  set (src := match v with Cart => r | Cocart => l end).
  set (tgt := match v with Cart => l | Cocart => r end).
  assert (u_type : derivable Σ (j_tm Γ src (mapT W X))) by (destruct v; assumption).
  assert (w_type : derivable Σ (j_tm Γ tgt (mapT W X))) by (destruct v; assumption).
  assert (a_oriented : derivable Σ (j_tm Γ a (arrv v s W X src tgt))) by (destruct v; exact a_type).
  assert (b_oriented : derivable Σ (j_tm Γ b (arrv v s W X src tgt))) by (destruct v; exact b_type).
  destruct (full_star_transport_value_typed Σ Γ v s G W X src tgt a
    checked family X_type W_type u_type w_type a_oriented) as [f_type c_type].
  destruct (full_star_transport_value_typed Σ Γ v s G W X src tgt b
    checked family X_type W_type u_type w_type b_oriented) as [g_type d_type].
  set (E := fam_total F). set (p := fam_map F).
  set (B := gen (pull_sg E W X p src)). set (M := B 0).
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type u_type) as M_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type u_type)
    as [projection _].
  set (z := thenm M W X (B 2) tgt).
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type W_type X_type projection w_type) as z_type.
  pose proof (family_map_comparison_context_formed Σ Γ M E X p z _ _ _ _
    checked M_type E_type X_type p_type z_type f_type g_type c_type d_type) as formed.
  destruct v; exact formed.
Qed.

Theorem full_star_transport_two_typed Σ Γ v s G W X l r a b h :
  definitions_ok Σ -> length G = fib_size ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ l (mapT W X)) -> derivable Σ (j_tm Γ r (mapT W X)) ->
  let A := cell To (gap_at s) (mapT W X) l r in
  derivable Σ (j_tm Γ a A) -> derivable Σ (j_tm Γ b A) ->
  derivable Σ (j_tm Γ h (cell Eq (gap_at s) A a b)) ->
  let T := transport 2 (Fam v s G) (view (cell Eq (gap_at s) A a b)) h in
  derivable Σ (j_tm Γ (fst_ T) (pT T)) /\
  derivable Σ (j_tm Γ (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intros checked width family W_type X_type l_type r_type A a_type b_type h_type T.
  set (g := gap_at s).
  set (F := Fam v s G).
  set (P := transport 1 F (view A) a).
  set (Q := transport 1 F (view A) b).
  set (Y := transport 1 (wk_fam 2 F) (view (wk_ty 2 A)) (var 1)).
  set (frame := [eq_point_type true g A a;A]).
  assert (frame_type : derivable Σ (j_ctx (frame ++ Γ))).
  { pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as A_type.
    assert (contracted : telescope_contracts Σ Γ (ePt true g A a) frame (eq_point_data g A a)).
    { apply (telescope_contraction _ _ _
        (Contraction [j_ty Γ A;j_tm Γ a A;j_side (s_gap Eq g A)]
          frame (eq_point_data g A a) (fun T => j_side (s_cells T)))).
      - reflexivity.
      - repeat constructor; try assumption.
        eapply derive; [apply r_side|constructor]. unfold A, g. cbn. split; [discriminate|reflexivity]. }
    exact (Logic.proj1 (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted)). }
  pose proof (fun t B typed => weaken_typed_term_aligned Σ Γ frame t B checked frame_type typed) as shift.
  pose proof (full_star_family_weakening Σ Γ frame X v s G checked width frame_type family) as family2.
  pose proof (shift _ _ W_type) as W2.
  pose proof (shift _ _ X_type) as X2.
  pose proof (shift _ _ l_type) as l2.
  pose proof (shift _ _ r_type) as r2.
  pose proof (shift _ _ a_type) as a2.
  pose proof (variable_derivable Σ (frame ++ Γ) 1 A frame_type eq_refl) as y2.
  pose proof (typed_unary_comparison Σ (frame ++ Γ) v s (map (wk 2) G)
    (wk 2 W) (wk 2 X) (wk 2 l) (wk 2 r) (wk 2 a) (var 1)
    checked family2 W2 X2 l2 r2 a2 y2) as open_context.
  cbv zeta in open_context.
  change (wk_fam 2 F) with (Fam v s (map (wk 2) G)).
  pose proof (unary_transport_weaken 2 v s G W X l r a width) as old_shift.
  cbv zeta in old_shift. fold A F P in old_shift.
  change (wk_fam 2 F) with (Fam v s (map (wk 2) G)) in old_shift.
  change (derivable Σ (j_ctx (eq_snd_over
    (transport 1 (Fam v s (map (wk 2) G)) (view (wk_ty 2 A)) (wk 2 a)) Y ::
    eq_fst (transport 1 (Fam v s (map (wk 2) G)) (view (wk_ty 2 A)) (wk 2 a)) Y :: frame ++ Γ))) in open_context.
  rewrite <- old_shift in open_context.
  assert (at_reflexivity : sub_pair (at_ (eq_point_data g A a)) Y = P).
  { unfold eq_point_data, Y, P, F, A. now apply unary_transport_endpoint_action. }
  assert (at_argument : sub_pair (at_ [h;b]) Y = Q).
  { unfold Y, Q, F, A. now apply unary_transport_endpoint_action. }
  (* The canonical point pair and the syntactic readback supply the two raw components. *)
  set (src := match v with Cart => r | Cocart => l end).
  set (tgt := match v with Cart => l | Cocart => r end).
  assert (u_type : derivable Σ (j_tm Γ src (mapT W X))) by (destruct v; assumption).
  assert (w_type : derivable Σ (j_tm Γ tgt (mapT W X))) by (destruct v; assumption).
  assert (a_oriented : derivable Σ (j_tm Γ a (arrv v s W X src tgt))) by (destruct v; exact a_type).
  pose proof (fibration_part_typed Σ Γ X v s G 0 family ltac:(repeat constructor)) as E_type.
  pose proof (fibration_part_typed Σ Γ X v s G 1 family ltac:(repeat constructor)) as p_type.
  set (E := fam_total F). set (p := fam_map F).
  set (B := gen (pull_sg E W X p src)). set (M := B 0).
  set (z := thenm M W X (B 2) tgt).
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type u_type) as M_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type u_type)
    as [projection _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type W_type X_type projection w_type) as z_type.
  assert (P_map : pT P = mapT M E) by (destruct v; reflexivity).
  assert (P_fiber : pS P = PullbackPairProjection.family_condition M E X z p)
    by (destruct v; reflexivity).
  assert (fiber_type : derivable Σ (j_ty (pT P :: Γ) (pS P))).
  { rewrite P_map, P_fiber. exact (family_condition_formed Σ Γ M E X p z
      checked M_type E_type X_type p_type z_type). }
  assert (fiber_cells : pS P <> star) by (rewrite P_fiber; discriminate).
  destruct (full_star_transport_value_typed Σ Γ v s G W X src tgt a checked family X_type W_type u_type w_type a_oriented)
    as [a_map a_fiber].
  assert (f_type : derivable Σ (j_tm Γ (fst_ P) (pT P))) by (destruct v; exact a_map).
  assert (s_type : derivable Σ (j_tm Γ (snd_ P) (ty_at (pS P) (fst_ P)))).
  { rewrite P_fiber. unfold ty_at. rewrite family_condition_instance. destruct v; exact a_fiber. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked a_type)) as A_type.
  assert (gap : derivable Σ (j_side (s_gap Eq g A))).
  { eapply derive; [apply r_side|constructor]. unfold A, g. cbn. split; [discriminate|reflexivity]. }
  pose proof (family_pair_equality_transport_typed A g a b h P Q Y Σ Γ M E checked A_type a_type b_type
    h_type gap P_map fiber_cells fiber_type f_type s_type open_context at_reflexivity at_argument) as result.
  assert (inverse : inverse_hom g A = view A) by reflexivity.
  pose proof (exact_family_pair_equality_step A g a b h P Y at_reflexivity inverse) as exact_step.
  assert (term_shape : family_pair_equality_transport A g a b h P Y = (fst_ T, snd_ T)).
  { exact exact_step. }
  rewrite term_shape in result.
  change (pT T) with (eq_fst P Q).
  change (pS T) with (eq_snd_over P Q).
  now rewrite instantiate_eq_snd_at_first.
Qed.

Theorem full_star_higher_annotation_context Σ Γ v s G W X l r a b h f c :
  definitions_ok Σ -> length G = fib_size ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ l (mapT W X)) -> derivable Σ (j_tm Γ r (mapT W X)) ->
  let A := cell To (gap_at s) (mapT W X) l r in
  derivable Σ (j_tm Γ a A) -> derivable Σ (j_tm Γ b A) ->
  derivable Σ (j_tm Γ h (cell Eq (gap_at s) A a b)) ->
  let T := transport 2 (Fam v s G) (view (cell Eq (gap_at s) A a b)) h in
  derivable Σ (j_tm Γ f (pT T)) -> derivable Σ (j_tm Γ c (ty_at (pS T) f)) ->
  let V := Pair (pT T) (pS T) f c in
  derivable Σ (j_ctx (eq_snd_over T V :: eq_fst T V :: Γ)).
Proof.
  intros checked width family W_type X_type l_type r_type A a_type b_type h_type T f_type c_type V.
  pose proof (typed_unary_comparison Σ Γ v s G W X l r a b checked family
    W_type X_type l_type r_type a_type b_type) as context.
  cbv zeta in context.
  change (derivable Σ (j_ctx (pS T :: pT T :: Γ))) in context.
  pose proof (TypedRenaming.context_head _ _ _ context) as S_type.
  pose proof (TypedRenaming.context_head _ _ _ (type_context _ _ _ S_type)) as T_type.
  destruct (full_star_transport_two_typed Σ Γ v s G W X l r a b h checked width family
    W_type X_type l_type r_type a_type b_type h_type) as [old_f old_c].
  change (derivable Σ (j_tm Γ (fst_ T) (pT T))) in old_f.
  change (derivable Σ (j_tm Γ (snd_ T) (ty_at (pS T) (fst_ T)))) in old_c.
  assert (cells : pS T <> star) by (destruct v; discriminate).
  destruct T as [M B m e]; exact (dependent_pair_comparison_context_formed Σ Γ M B m f e c
    checked T_type S_type cells old_f f_type old_c c_type).
Qed.
