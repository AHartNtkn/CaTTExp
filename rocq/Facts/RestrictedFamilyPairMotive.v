(* Instantiating the equality contraction for a restricted family comparison (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import TransportSourcePullback EqualityPointElimination EqualityPathTransport EqualityTelescopeFormation FamilyMapPastingTyping Presupposition ProductProjectionTyping PullbackFormation RenamingSound ResultTypeFormation TransportFamilyValueTyping TypedRenaming ConeSubstitution Def19FamilyBoundaryActions DependentPairPathTyping
 EqualityActionComputation EqualityCongruenceTyping FamilyPairContextFormation PasteSubstitution PullbackPairProjection
 RestrictedFamilyMapPathTyping RestrictedFamilyPairPath SourceSubstitution SquareResultCongruence
 StructurePairSubstitution StructureSourceSubstitution Substitution TransportFamilyRestriction.
Import ListNotations.

Local Lemma restriction_body_cancel k g body :
  sub (up_sub 1 (at_ [k;g])) (ren (wk_in 1 2) body) = body.
Proof.
  rewrite StructureSourceSubstitution.ren_as_sub.
  transitivity (sub var body); [|apply sub_tm_identity; intro i; reflexivity].
  apply sub_tm_comp.
  intros [|i]; [reflexivity|].
  assert (index : wk_in 1 2 (S i) = 1 + (2+i)).
  { unfold wk_in, up_ren. cbn [Nat.ltb Nat.leb Nat.sub Nat.add]. now rewrite Nat.sub_0_r. }
  rewrite index.
  change (up_sub 1 (at_ [k;g]) (1 + (2+i)) = var (S i)).
  rewrite up_sub_shift.
  change (wk 1 (sub (at_ [k;g]) (wk 2 (var i))) = var (S i)).
  now rewrite SourceSubstitution.subst_args_cancel_wk.
Qed.

Lemma restricted_family_motive_instance W H E X p a b h f c g k :
  let M := gen (pull_sg E H X p b) 0 in
  let P := gen (pull_sg E H X p b) in let Q := gen (pull_sg E W X p (thenm W H X h b)) in
  let N := Q 0 in let A := mapT M E in let A' := mapT N E in
  let o := thenm M H X (P 2) a in let z := thenm N W X (Q 2) (thenm W H X h a) in
  let B := PullbackPairProjection.family_condition M E X o p in
  let B' := PullbackPairProjection.family_condition N E X z p in
  let F := Fam Cart Before (repeat top 6 ++ [p;E]) in
  let body := restricted_family_map_body W H E X p a b h c in
  let source := restricted_family_map F W H X h a b (Pair star star f c) in
  let cm := moved A B f c g k in
  let target := restricted_family_map F W H X h a b (Pair star star g cm) in
  let point := projected_congruence A A' f body g k in
  (RestrictedFamilyPairPath.restricted_family_path_motive W H E X p a b h f c)[^ [k;g]] =
  eqT (B'[^ [fst_ target]])
    (moved A' B' (fst_ source) (snd_ source) (fst_ target) point) (snd_ target).
Proof.
  intros M P Q N A A' o z B B' F body source cm target point.
  unfold RestrictedFamilyPairPath.restricted_family_path_motive.
  cbv beta zeta.
  fold P Q M N A A' o z B B' F body source.
  lazymatch goal with |- context[projected_congruence ?A0 ?A1 ?x ?F ?y ?q] =>
    change (projected_congruence A0 A1 x F y q) with (square_result_congruence 1 A0 A1 F x y q) end.
  change (eqm (wk 1 M) (wk 1 X) (thenm (wk 1 M) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 o)) with B.
  change (eqm (wk 1 N) (wk 1 X) (thenm (wk 1 N) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z)) with B'.
  unfold B, B'.
  rewrite !family_condition_weaken, subst_eqT, family_condition_instance, subst_eqm, subst_thenm,
    moved_substitution, family_condition_substitution, constant_result_congruence_substitution,
    restriction_body_cancel.
  change (wk_fam 2 F) with (Fam Cart Before (map (wk 2) (repeat top 6 ++ [p; E]))).
  lazymatch goal with |- context[sub (at_ [k;g])
    (fst_ (restricted_family_map ?family ?w ?hh ?xx ?hh_map ?aa ?bb ?pair))] =>
    pose proof (filler_restriction_substitution (at_ [k;g]) Cart Before
      (map (wk 2) (repeat top 6 ++ [p; E])) w hh xx hh_map aa bb pair eq_refl) as instance;
    cbv zeta in instance;
    pose proof (f_equal fst_ instance) as first;
    pose proof (f_equal snd_ instance) as second;
    cbn [sub_pair fst_ snd_] in first, second;
    rewrite first, second
  end.
  assert (F_at : sub_fam (at_ [k;g]) (Fam Cart Before (map (wk 2) (repeat top 6 ++ [p; E]))) = F).
  { unfold F. cbn [sub_fam tr_fam]. f_equal. rewrite map_map.
    transitivity (map (fun x => x) (repeat top 6 ++ [p; E])); [apply map_ext | apply map_id].
    exact (SourceSubstitution.subst_args_cancel_wk [k;g]). }
  rewrite F_at.
  unfold sub_pair. cbn [fst_ snd_ pT pS].
  change (eqm (wk 1 (P 0)) (wk 1 X) (thenm (wk 1 (P 0)) (wk 1 E) (wk 1 X) (var 0) (wk 1 p))
    (wk 1 (thenm (P 0) H X (P 2) a))) with B.
  unfold B.
  rewrite family_condition_weaken, moved_substitution, family_condition_substitution.
  assert (cancel : forall t, sub (at_ [k;g]) (wk 2 t) = t)
    by exact (SourceSubstitution.subst_args_cancel_wk [k;g]).
  assert (cancel_ty : forall T, (wk_ty 2 T)[^ [k;g]] = T)
    by (intro T; exact (EqualityCongruenceTyping.cancel_type_weakening T [k;g])).
  rewrite !cancel_ty, !cancel.
  fold B B' cm target point.
  unfold B'. rewrite family_condition_instance. reflexivity.
Qed.

Local Lemma restricted_family_body_weaken W H E X p a b h c :
  ren (wk_in 1 2) (restricted_family_map_body W H E X p a b h c) =
  restricted_family_map_body (wk 2 W) (wk 2 H) (wk 2 E) (wk 2 X) (wk 2 p)
    (wk 2 a) (wk 2 b) (wk 2 h) (wk 2 c).
Proof.
  set (σ := fun i => var (2+i)).
  rewrite StructureSourceSubstitution.ren_as_sub.
  assert (same : forall i, var (wk_in 1 2 i) = up_sub 1 σ i).
  { intros [|i]; [reflexivity|].
    change (var (wk_in 1 2 (1+i)) = up_sub 1 σ (1+i)).
    rewrite up_sub_shift. unfold wk_in, up_ren, σ.
    cbn [Nat.ltb Nat.leb Nat.sub Nat.add]. now rewrite Nat.sub_0_r. }
  rewrite (SourceSubstitution.sub_agree (restricted_family_map_body W H E X p a b h c) _ _ same).
  rewrite !restricted_family_map_body_shape.
  rewrite !subst_thenm, filler_source_map_substitution, !subst_pull_part, !subst_thenm.
  unfold σ. rewrite !SourceSubstitution.sub_wk_ambient, <- !wk_as_sub.
  now rewrite !wk_add.
Qed.

Lemma restricted_family_motive_formed Σ Γ W H E X p a b h f c :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ H star) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ h (mapT W H)) ->
  derivable Σ (j_tm Γ a (mapT H X)) -> derivable Σ (j_tm Γ b (mapT H X)) ->
  let P := gen (pull_sg E H X p b) in let M := P 0 in let A := mapT M E in
  derivable Σ (j_tm Γ f A) ->
  derivable Σ (j_tm Γ c (eqm M X (thenm M E X f p) (thenm M H X (P 2) a))) ->
  derivable Σ (j_ty (eq_point_type true 1 A f :: A :: Γ)
    (RestrictedFamilyPairPath.restricted_family_path_motive W H E X p a b h f c)).
Proof.
  intros checked E_type X_type H_type W_type p_type h_type a_type b_type P M A f_type c_type.
  set (F := Fam Cart Before (repeat top 6 ++ [p;E])).
  set (ah := thenm W H X h a). set (bh := thenm W H X h b).
  set (Q := gen (pull_sg E W X p bh)). set (N := Q 0). set (A' := mapT N E).
  set (o := thenm M H X (P 2) a). set (z := thenm N W X (Q 2) ah).
  set (B := PullbackPairProjection.family_condition M E X o p).
  set (B' := PullbackPairProjection.family_condition N E X z p).
  set (source := restricted_family_map F W H X h a b (Pair star star f c)).
  set (u := fst_ source). set (C := snd_ source).
  set (body := restricted_family_map_body W H E X p a b h c).
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type a_type) as ah_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type H_type X_type h_type b_type) as bh_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as M_type.
  pose proof (pull_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as N_type.
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type H_type X_type p_type b_type) as [r_type _].
  destruct (pull_second_projection_and_cell_typed _ _ _ _ _ _ _ checked E_type W_type X_type p_type bh_type) as [r'_type _].
  pose proof (thenm_typed _ _ _ _ _ _ _ M_type H_type X_type r_type a_type) as o_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ N_type W_type X_type r'_type ah_type) as z_type.
  pose proof (family_condition_formed Σ Γ M E X p o checked M_type E_type X_type p_type o_type) as B_type.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked f_type)) as A_type.
  pose proof (EqualityPathTransport.equality_point_transport_motive_formed Σ Γ true 1 A f B checked A_type
    f_type (DependentPairPathTyping.unary_equality_gap Σ M E) B_type) as ambient.
  pose proof (type_context _ _ _ ambient) as frame.
  set (D := [eq_point_type true 1 A f; A]).
  pose proof (fun t T typed => weaken_typed_term_aligned Σ Γ D t T checked frame typed) as shift.
  pose proof (variable_derivable Σ (D ++ Γ) 1 A frame eq_refl) as endpoint.
  pose proof (variable_derivable Σ (D ++ Γ) 0 (eq_point_type true 1 A f) frame eq_refl) as path.
  unfold A in path. rewrite FamilyMapPastingTyping.path_composition_motive in path.
  destruct (restricted_family_map_typed Σ Γ F W H X h a b (Pair star star f c) checked E_type X_type H_type W_type
    p_type h_type a_type b_type f_type c_type) as [u_type C_type].
  fold source u C in u_type, C_type.
  set (W2 := wk 2 W). set (H2 := wk 2 H). set (X2 := wk 2 X). set (E2 := wk 2 E).
  set (p2 := wk 2 p). set (a2 := wk 2 a). set (b2 := wk 2 b). set (h2 := wk 2 h).
  set (F2 := wk_fam 2 F).
  set (P2 := gen (pull_sg E2 H2 X2 p2 b2)).
  set (Q2 := gen (pull_sg E2 W2 X2 p2 (thenm W2 H2 X2 h2 b2))).
  assert (P_shift : forall i, wk 2 (P i) = P2 i).
  { intro i. unfold P, P2, E2, H2, X2, p2, b2. rewrite wk_as_sub, subst_pull_part, <- !wk_as_sub. reflexivity. }
  assert (Q_shift : forall i, wk 2 (Q i) = Q2 i).
  { intro i. unfold Q, Q2, E2, W2, H2, X2, p2, b2, h2, bh. rewrite wk_as_sub, subst_pull_part, subst_thenm, <- !wk_as_sub. reflexivity. }
  assert (f2 : derivable Σ (j_tm (D ++ Γ) (wk 2 f) (mapT (P2 0) E2))).
  { rewrite <- P_shift. exact (shift _ _ f_type). }
  assert (endpoint2 : derivable Σ (j_tm (D ++ Γ) (var 1) (mapT (P2 0) E2))).
  { rewrite <- P_shift. exact endpoint. }
  assert (path2 : derivable Σ (j_tm (D ++ Γ) (var 0) (eqm (P2 0) E2 (wk 2 f) (var 1)))).
  { rewrite <- P_shift. exact path. }
  assert (o_shift : wk 2 o = thenm (P2 0) H2 X2 (P2 2) a2).
  { unfold o, M, H2, X2, a2. rewrite wk_as_sub, subst_thenm, <- !wk_as_sub. now rewrite !P_shift. }
  assert (z_shift : wk 2 z = thenm (Q2 0) W2 X2 (Q2 2) (thenm W2 H2 X2 h2 a2)).
  { unfold z, N, ah, W2, H2, X2, h2, a2. rewrite wk_as_sub, !subst_thenm, <- !wk_as_sub. now rewrite !Q_shift. }
  set (B2 := PullbackPairProjection.family_condition (P2 0) E2 X2 (wk 2 o) p2).
  pose proof (family_condition_formed Σ (D ++ Γ) (P2 0) E2 X2 p2 (wk 2 o)
    checked ltac:(rewrite <- P_shift; exact (shift _ _ M_type)) (shift _ _ E_type)
    (shift _ _ X_type) (shift _ _ p_type) ltac:(rewrite <- P_shift; exact (shift _ _ o_type))) as B2_type.
  assert (c2 : derivable Σ (j_tm (D ++ Γ) (wk 2 c) (B2[^ [wk 2 f]]))).
  { unfold B2. rewrite family_condition_instance, <- P_shift. exact (shift _ _ c_type). }
  pose proof (moved_family_map_typed Σ (D ++ Γ) (P2 0) E2 B2 (wk 2 f) (var 1) (wk 2 c) (var 0) checked
    f2 endpoint2 path2 B2_type ltac:(discriminate) c2) as right_input.
  lazymatch type of right_input with derivable _ (j_tm _ ?t _) => set (moved_input := t) in right_input end.
  unfold B2 in right_input. rewrite family_condition_instance, o_shift in right_input.
  destruct (restricted_family_map_typed Σ (D ++ Γ) F2 W2 H2 X2 h2 a2 b2
    (Pair star star (var 1) _) checked (shift _ _ E_type) (shift _ _ X_type) (shift _ _ H_type)
    (shift _ _ W_type) (shift _ _ p_type) (shift _ _ h_type) (shift _ _ a_type) (shift _ _ b_type)
    endpoint2 right_input) as [right_map right].
  destruct (restricted_family_map_path_typed Σ (D ++ Γ) W2 H2 E2 X2 p2 a2 b2 h2 (wk 2 c) (wk 2 f) (var 1) (var 0)
    checked (shift _ _ E_type) (shift _ _ X_type) (shift _ _ H_type) (shift _ _ W_type)
    (shift _ _ p_type) (shift _ _ h_type) (shift _ _ b_type) f2 endpoint2 path2) as [right_path _].
  set (B'2 := PullbackPairProjection.family_condition (Q2 0) E2 X2 (wk 2 z) p2).
  pose proof (family_condition_formed Σ (D ++ Γ) (Q2 0) E2 X2 p2 (wk 2 z) checked
    ltac:(rewrite <- Q_shift; exact (shift _ _ N_type)) (shift _ _ E_type) (shift _ _ X_type)
    (shift _ _ p_type) ltac:(rewrite <- Q_shift; exact (shift _ _ z_type))) as B'2_type.
  assert (u2 : derivable Σ (j_tm (D ++ Γ) (wk 2 u) (mapT (Q2 0) E2))).
  { rewrite <- Q_shift. exact (shift _ _ u_type). }
  assert (C2 : derivable Σ (j_tm (D ++ Γ) (wk 2 C) (B'2[^ [wk 2 u]]))).
  { unfold B'2. rewrite family_condition_instance, <- Q_shift. exact (shift _ _ C_type). }
  assert (u_shift : wk 2 u = thenm (Q2 0) (P2 0) E2 (TransportSourcePullback.pullback_source_map E2 H2 X2 p2 b2 W2 h2) (wk 2 f)).
  { change (wk 2 (thenm N M E (TransportSourcePullback.pullback_source_map E H X p b W h) f) = thenm (Q2 0) (P2 0) E2 (TransportSourcePullback.pullback_source_map E2 H2 X2 p2 b2 W2 h2) (wk 2 f)).
    unfold N, M, E2, H2, X2, p2, b2, W2, h2.
    rewrite wk_as_sub, subst_thenm, filler_source_map_substitution, <- !wk_as_sub, !P_shift, !Q_shift. reflexivity. }
  cbv zeta in right_path. fold P2 Q2 in right_path. rewrite <- u_shift in right_path.
  pose proof (moved_family_map_typed Σ (D ++ Γ) (Q2 0) E2 B'2 (wk 2 u) _ (wk 2 C) _ checked
    u2 right_map right_path B'2_type ltac:(discriminate) C2) as left.
  unfold RestrictedFamilyPairPath.restricted_family_path_motive. cbv beta zeta.
  fold P Q M N A A' o z F body source u C.
  change (eqm (wk 1 M) (wk 1 X) (thenm (wk 1 M) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 o)) with B.
  change (eqm (wk 1 N) (wk 1 X) (thenm (wk 1 N) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z)) with B'.
  unfold B, B'.
  rewrite !family_condition_weaken.
  change (ren_ty (wk_in 1 2) (eqm (wk 1 (Q 0)) (wk 1 X)
    (thenm (wk 1 (Q 0)) (wk 1 E) (wk 1 X) (var 0) (wk 1 p))
    (wk 1 (thenm (Q 0) W X (Q 2) (thenm W H X h a))))) with (ren_ty (wk_in 1 2) B').
  change (fst_ (restricted_family_map (wk_fam 1 F) (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h) (wk 1 a) (wk 1 b)
    (Pair star star (var 0) (wk 1 c)))) with body.
  unfold B'. try rewrite family_condition_weaken. try rewrite family_condition_instance. unfold body. rewrite restricted_family_body_weaken.
  change (wk_ty 2 (mapT (P 0) E)) with (mapT (wk 2 M) E2).
  change (wk_ty 2 (mapT (Q 0) E)) with (mapT (wk 2 N) E2).
  change (wk_ty 2 A) with (mapT (wk 2 M) E2).
  change (wk_ty 2 (mapT (gen (pull_sg E W X p (thenm W H X h b)) 0) E)) with (mapT (wk 2 N) E2).
  unfold M, N. repeat rewrite P_shift; repeat rewrite Q_shift.
  lazymatch goal with |- derivable _ (j_ty _ (eqT (sub_ty _ (ren_ty _ ?relative)) _ _)) =>
    assert (shape : relative = PullbackPairProjection.family_condition N E X z p) by reflexivity;
    rewrite shape, family_condition_weaken, family_condition_instance
  end.
  unfold N. rewrite !Q_shift.
  unfold B'2 in left. rewrite family_condition_instance in left.
  change (fam_total F2) with E2 in right. change (fam_map F2) with p2 in right.
  cbv zeta in right. fold W2 H2 X2 E2 p2 a2 b2 h2 P2 Q2 in right. rewrite <- z_shift in right.
  exact (equality_type_formation_at_last_gap _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked left)) left right).
Qed.
