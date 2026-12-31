(* Def 14 (§6). Native cells over a family on a list of sources.
   The row formation types the canonical transport and forms its dependent comparisons. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivity ContractionReflexivityTyping EqualityCongruenceTyping
  EqualityTelescopeFormation FamilyCommaTransportTyping OrderedTensorFamilyRows OrderedTensorSources Presupposition RenamingSound
  ProductProjectionTyping PullbackFormation ResidualFormation ResultTypeFormation
  SimultaneousWhiskDiskTyping SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Definition bundled_family_cell_type k s sources i m n :=
  let X := var i in
  cell k (gap_at s) (maps [ordered_tensor_source sources] X)
    (bundle_multimap sources X m) (bundle_multimap sources X n).

Definition bundled_family_cell_field k s sources records i m n :=
  field (bundled_family_cell_type k s sources i m n) [bundled_cutoff records].

Definition bundled_family_cell_row k s es sources records i m n w c inverses total_record :=
  over_cell (wk 1 w) (wk 1 c) (map (wk 1) inverses) total_record ::
  bundled_family_cell_field k s sources records i m n :: es.

Local Lemma moved_motive_instance S n e : (under1 S)[^[e;n]] = ty_at S n.
Proof.
  assert (raise : under1 S = wk_ty 1 S).
  { unfold under1, wk_ty. apply ren_ty_ext. intros [|i]; cbn [Nat.add]; lia. }
  unfold ty_at. rewrite raise.
  exact (reflexivity_substitute_outer S [e] [n]).
Qed.

Local Lemma moved_unary_typed Σ Γ X Y S m n p e :
  definitions_ok Σ ->
  let B := maps [X] Y in
  derivable Σ (j_ty Γ B) -> derivable Σ (j_ty (B :: Γ) S) -> S <> star ->
  derivable Σ (j_tm Γ m B) -> derivable Σ (j_tm Γ n B) ->
  derivable Σ (j_tm Γ p (ty_at S m)) ->
  derivable Σ (j_tm Γ e (eqT B m n)) ->
  derivable Σ (j_tm Γ (moved B S m p n e) (ty_at S n)).
Proof.
  intros checked B base dependent_type non_object m_type n_type p_type e_type.
  set (A := cell Eq 1 (wk_ty 1 B) (wk 1 m) (var 0)).
  set (D := [A; B]).
  set (identity := refl_at 1 B m).
  set (K := Contraction [j_ty Γ B; j_tm Γ m B; j_side (s_gap Eq 1 B)] D [identity; m]
    (fun C => j_side (s_cells C))).
  assert (row : contracts_to Γ (path_from B m) = Some K) by reflexivity.
  assert (prem : Forall (derivable Σ) (premises K)).
  { constructor; [exact base|]. constructor; [exact m_type|]. constructor; [|constructor].
    apply (derive Σ _ []); [apply r_side|constructor]. split; [discriminate|apply Nat.le_refl]. }
  assert (contracted : telescope_contracts Σ Γ (ePt true 1 B m) D [identity; m]).
  { exact (telescope_contraction Σ Γ (ePt true 1 B m) K row prem). }
  destruct (equality_telescope_formation Σ Γ true 1 B m D [identity; m] checked contracted) as [frame _].
  assert (motive : derivable Σ (j_ty (D ++ Γ) (under1 S))).
  { assert (raised : under1 S = wk_ty 1 S).
    { unfold under1, wk_ty. apply ren_ty_ext. intros [|i]; cbn [Nat.add]; lia. }
    rewrite raised. exact (SimultaneousWhiskDiskTyping.weaken_type_checked Σ (B :: Γ) [A] S checked frame dependent_type). }
  assert (args : derivable Σ (j_args Γ [e;n] D)).
  { unfold D. apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split.
      + apply arguments_empty_iff. exact (type_context Σ Γ B base).
      + now rewrite EqualityCongruenceTyping.substitute_empty_type.
    - unfold A. change (derivable Σ (j_tm Γ e
        (cell Eq 1 ((wk_ty (length [n]) B)[^[n]]) ((wk 1 m)[![n]]) n))).
      now rewrite EqualityCongruenceTyping.cancel_type_weakening, drop_object_weaken. }
  unfold moved. rewrite <- (moved_motive_instance S n e).
  eapply derive; [apply r_tm; cbn [rule_tm motive_tel]; rewrite row; reflexivity|].
  apply Forall_app. split; [exact prem|].
  change (Forall (derivable Σ) [j_ty (D ++ Γ) (under1 S); j_side (s_cells (under1 S));
    j_tm Γ p ((under1 S)[^ [identity;m]]); j_args Γ [e;n] D]).
  constructor; [exact motive|]. constructor.
  - apply (derive Σ _ []); [apply r_side|constructor]. change (under1 S <> star). destruct S; [contradiction|discriminate|discriminate].
  - constructor; [now rewrite moved_motive_instance|now constructor].
Qed.

Local Lemma weaken_fiber_type S t :
  wk_ty 1 (ty_at S t) = ty_at (ren_ty (wk_in 1 1) S) (wk 1 t).
Proof.
  unfold ty_at, wk_ty. rewrite ren_ty_as_sub, subst_instantiated_type.
  change ((sub_ty (up_sub 1 (fun i => var (1+i))) S)[^[sub (fun i => var (1+i)) t]] =
    (ren_ty (wk_in 1 1) S)[^[wk 1 t]]).
  rewrite <- wk_as_sub. f_equal. rewrite ren_ty_as_sub.
  apply sub_ty_ext, up_sub_ren_as_sub.
Qed.

Local Lemma unary_pair_comparison_formed Σ Γ X Y S p q w c :
  definitions_ok Σ ->
  let B := maps [X] Y in
  derivable Σ (j_ty Γ B) -> derivable Σ (j_ty (B :: Γ) S) -> S <> star ->
  derivable Σ (j_tm Γ p B) -> derivable Σ (j_tm Γ w B) ->
  derivable Σ (j_tm Γ q (ty_at S p)) -> derivable Σ (j_tm Γ c (ty_at S w)) ->
  let a := Pair B S p q in let b := Pair B S w c in
  derivable Σ (j_ctx (eq_snd_over a b :: eq_fst a b :: Γ)).
Proof.
  intros checked B base fiber non_object p_type w_type q_type c_type a b.
  set (A := eq_fst a b).
  assert (A_formed : derivable Σ (j_ty Γ A)) by now apply equality_type_formation_at_last_gap.
  assert (Δ_formed : derivable Σ (j_ctx (A :: Γ))) by now apply reflexivity_context_extend.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Σ Γ [A] B checked Δ_formed base) as B_formed.
  set (Δ := A :: Γ) in *.
  set (B' := wk_ty 1 B) in *.
  set (S' := ren_ty (wk_in 1 1) S).
  assert (fiber' : derivable Σ (j_ty (B' :: Δ) S')).
  { pose proof (typed_renaming_weaken Σ Γ [A] Δ_formed) as raise.
    pose proof (typed_renaming_extend Σ Γ Δ (Nat.add 1) B raise base B_formed) as rename.
    pose proof (derivable_renaming_aligned Σ checked _ fiber (B :: Γ) (B' :: Δ) []
      (wk_in 1 1) eq_refl rename) as shifted.
    change (derivable Σ (j_ty (B' :: Δ) (ren_ty (up_ren 0 (wk_in 1 1)) S))) in shifted.
    now rewrite (ren_ty_ext _ _ (shift_lookup 0 (wk_in 1 1))) in shifted. }
  assert (non_object' : S' <> star) by (unfold S'; destruct S; [contradiction|discriminate|discriminate]).
  pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked Δ_formed p_type) as p'.
  pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked Δ_formed w_type) as w'.
  pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked Δ_formed q_type) as q'.
  pose proof (weaken_typed_term_aligned Σ Γ [A] _ _ checked Δ_formed c_type) as c'.
  change (derivable Σ (j_tm Δ (wk 1 q) (wk_ty 1 (ty_at S p)))) in q'.
  change (derivable Σ (j_tm Δ (wk 1 c) (wk_ty 1 (ty_at S w)))) in c'.
  rewrite weaken_fiber_type in q', c'. fold S' in q', c'.
  apply reflexivity_context_extend.
  change (derivable Σ (j_ty Δ (eqT (ty_at S' (wk 1 w))
    (moved B' S' (wk 1 p) (wk 1 q) (wk 1 w) (var 0)) (wk 1 c)))).
  apply equality_type_formation_at_last_gap; [| |exact c'].
  - apply (substitute_relative_type Σ Δ [B'] [wk 1 w] S' checked); [|exact fiber'].
    apply arguments_ext_iff. split; [now apply arguments_empty_iff|].
    rewrite EqualityCongruenceTyping.substitute_empty_type. exact w'.
  - eapply (moved_unary_typed Σ Δ (wk 1 X) (wk 1 Y)); try eassumption.
    exact (variable_derivable Σ Δ 0 A Δ_formed eq_refl).
Qed.

Local Lemma transport_pair_types_formed Σ Γ k S X v s G u w r :
  definitions_ok Σ ->
  let F := Fam v s G in
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ (fam_total F) star) ->
  derivable Σ (j_tm Γ (fam_map F) (maps [fam_total F] X)) ->
  derivable Σ (j_tm Γ u (maps [S] X)) -> derivable Σ (j_tm Γ w (maps [S] X)) ->
  let T := comma_pair F S X k u w r in
  derivable Σ (j_ty Γ (pT T)) /\ derivable Σ (j_ty (pT T :: Γ) (pS T)).
Proof.
  intros checked F source target total projection u_typed w_typed T.
  set (E := fam_total F) in *.
  set (p := fam_map F) in *.
  set (P := pull_sg E S X p u).
  set (W := gen P 0).
  set (leg := gen P 2).
  pose proof (pull_typed _ _ _ _ _ _ _ checked total source target projection u_typed) as W_typed.
  pose proof (Logic.proj1 (pull_second_projection_and_cell_typed _ _ _ _ _ _ _
    checked total source target projection u_typed)) as leg_typed.
  change (derivable Σ (j_tm Γ W star)) in W_typed.
  change (derivable Σ (j_tm Γ leg (maps [W] S))) in leg_typed.
  pose proof (thenm_typed Σ Γ W S X leg w W_typed source target leg_typed w_typed) as composed.
  set (B := maps [W] E).
  assert (B_formed : derivable Σ (j_ty Γ B)).
  { apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_typed)|].
    split; [exact total|now constructor]. }
  assert (frame : derivable Σ (j_ctx (B :: Γ))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned Σ Γ [B] _ _ checked frame W_typed) as W'.
  pose proof (weaken_typed_term_aligned Σ Γ [B] _ _ checked frame total) as E'.
  pose proof (weaken_typed_term_aligned Σ Γ [B] _ _ checked frame target) as X'.
  pose proof (weaken_typed_term_aligned Σ Γ [B] _ _ checked frame projection) as p'.
  pose proof (variable_derivable Σ (B :: Γ) 0 B frame eq_refl) as variable.
  change (derivable Σ (j_ty Γ B) /\ derivable Σ (j_ty (B :: Γ)
    (eqT (maps [wk 1 W] (wk 1 X)) (thenm (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p))
      (wk 1 (thenm W S X leg w))))).
  split; [exact B_formed|]. apply equality_type_formation_at_last_gap.
  - apply maps_formation_iff. split; [exact frame|]. split; [exact X'|now constructor].
  - exact (thenm_typed Σ (B :: Γ) (wk 1 W) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)
      W' E' X' variable p').
  - exact (weaken_typed_term_aligned Σ Γ [B] _ _ checked frame composed).
Qed.

Local Definition bundled_family_cell_source sources i v s G m n :=
  let X := var i in let S := ordered_tensor_source sources in let F := Fam v s G in
  let start := match v with Cocart => m | Cart => n end in
  pull (fam_total F) S X (fam_map F) (bundle_multimap sources X start).

Local Lemma bundled_family_transport_unfold k es sources records i v s G m n :
  el_of es i = Some (Fam v s G) ->
  let prefix := bundled_family_cell_field k s sources records i m n :: es in
  let S := ordered_tensor_source sources in let X := var i in
  let F := wk_fam 1 (Fam v s G) in
  let u := wk 1 (bundle_multimap sources X m) in let w := wk 1 (bundle_multimap sources X n) in
  cell_transport prefix = match v with
    | Cocart => comma_pair F (wk 1 S) (wk 1 X) k u w (var 0)
    | Cart => comma_pair F (wk 1 S) (wk 1 X) k w u (var 0)
    end.
Proof.
  intros found prefix S X F u w.
  pose proof (RelativeElAtCut.el_of_shifted_present [bundled_family_cell_field k s sources records i m n]
    es i (Fam v s G) found) as shifted.
  change (el_of prefix (1+i) = Some F) in shifted.
  assert (declaration : declared prefix =
    (wk_ty 1 (bundled_family_cell_type k s sources i m n), [bundled_cutoff records], 0)) by reflexivity.
  unfold cell_transport. rewrite declaration. unfold target_fam.
  change (target_of (wk_ty 1 (bundled_family_cell_type k s sources i m n))) with (1+i).
  rewrite shifted. now destruct v.
Qed.

Local Lemma bundled_family_transport_shape k es sources records i v s G m n :
  el_of es i = Some (Fam v s G) ->
  let prefix := bundled_family_cell_field k s sources records i m n :: es in
  let T := cell_transport prefix in
  pT T = maps [wk 1 (bundled_family_cell_source sources i v s G m n)]
    (wk 1 (fam_total (Fam v s G))) /\ pS T <> star.
Proof.
  intros found prefix T.
  set (F := Fam v s G) in *.
  set (S := ordered_tensor_source sources).
  set (X := var i).
  destruct (OrderedTensorFamilyRows.el_projections_weakened _ _ _ 1 found) as [total projection].
  assert (pull_weaken : forall a,
      pull (fam_total (wk_fam 1 F)) (wk 1 S) (wk 1 X) (fam_map (wk_fam 1 F)) (wk 1 a) =
      wk 1 (pull (fam_total F) S X (fam_map F) a)).
  { intro a. rewrite total, projection.
    transitivity (sub (fun j => var (1+j)) (pull (fam_total F) S X (fam_map F) a)).
    - rewrite PullbackFormation.pull_substitution. now rewrite <- !wk_as_sub.
    - symmetry. apply wk_as_sub. }
  unfold T, prefix. rewrite (bundled_family_transport_unfold k es sources records i v s G m n found).
  split.
  - assert (shape : forall a,
        maps [pull (fam_total (wk_fam 1 F)) (wk 1 S) (wk 1 X) (fam_map (wk_fam 1 F)) (wk 1 a)]
          (fam_total (wk_fam 1 F)) =
        maps [wk 1 (pull (fam_total F) S X (fam_map F) a)] (wk 1 (fam_total F))).
    { intro a. now rewrite pull_weaken, total. }
    unfold bundled_family_cell_source. fold F S X.
    destruct v; exact (shape _).
  - destruct v; discriminate.
Qed.

Lemma bundled_family_cell_record_at_prefix k es sources records i v s G m n :
  el_of es i = Some (Fam v s G) ->
  let prefix := bundled_family_cell_field k s sources records i m n :: es in
  Forall (fun X => recorded prefix X (Some (length es))) (inputs (view (pT (cell_transport prefix)))).
Proof.
  intros found prefix.
  destruct (bundled_family_transport_shape k es sources records i v s G m n found) as [shape _].
  fold prefix in shape.
  rewrite shape. constructor; [|constructor].
  split; [unfold prefix; cbn [length]; lia|].
  replace (length prefix - length es) with 1 by (unfold prefix; cbn [length]; lia).
  now exists (bundled_family_cell_source sources i v s G m n).
Qed.

Local Lemma no_projection_after_field A r es i :
  proj_of es i = None -> proj_of (field A r :: es) (1+i) = None.
Proof.
  unfold proj_of, locate.
  change (field A r :: es) with ([field A r] ++ es).
  change (1+i) with (total entry_size [field A r] + i).
  rewrite RelativePlaceLookup.locate_past_prefix.
  change (rev [field A r] ++ []) with [field A r].
  rewrite (RelativePlaceLookup.locate_accumulated [field A r] es i).
  destruct (locate_ [] es i) as [[[[newer d] earlier] offset]|]; [|easy].
  destruct newer as [|head rest], d; try easy.
  destruct head; easy.
Qed.

Theorem bundled_family_cell_row_formed Σ Γ k es sources records i v s G m n w c inverses total_record :
  definitions_ok Σ ->
  placed FirstOnly [] [] None (Sg First es) -> first_signature_over Σ Γ es ->
  Forall (cov es [] None) sources -> Forall2 (recorded es) sources records ->
  carrier_at es i -> proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  let Δ := sg_ctx es ++ Γ in
  Forall (fun X => derivable Σ (j_tm Δ X star)) sources ->
  derivable Σ (j_tm Δ m (maps sources (var i))) ->
  derivable Σ (j_tm Δ n (maps sources (var i))) ->
  let prefix := bundled_family_cell_field k s sources records i m n :: es in
  let annotation := over_cell (wk 1 w) (wk 1 c) (map (wk 1) inverses) total_record in
  length inverses = (match k with Eq => 2 | To => 0 end) ->
  let Ξ := sg_ctx prefix ++ Γ in
  let T := cell_transport prefix in
  derivable Σ (j_tm Ξ (wk 1 w) (pT T)) -> derivable Σ (j_tm Ξ (wk 1 c) (ty_at (pS T) (wk 1 w))) ->
  Forall (derivable Σ) (inverse_ok Ξ prefix annotation) ->
  Forall (fun X => recorded prefix X total_record) (inputs (view (pT T))) ->
  first_signature_over Σ Γ (bundled_family_cell_row k s es sources records i m n w c inverses total_record).
Proof.
  intros checked ordinary formed source_places source_records carrier no_proj el Δ source_types m_type n_type
    prefix annotation inverse_count Ξ T value_map value_proj inverse record.
  inversion formed as [? _ premises]; subst. clear formed.
  inversion ordinary as [mode vis hid bz P entries full closed_prefix]; subst.
  assert (target_type : derivable Σ (j_tm Δ (var i) star)).
  { apply (variable_derivable Σ Δ i star); [exact (Forall_inv premises)|].
    unfold Δ. rewrite nth_error_app1.
    - now apply AmbientOperationFormation.signature_carrier_binding.
    - apply nth_error_Some. now rewrite AmbientOperationFormation.signature_carrier_binding. }
  pose proof (bundle_multimap_typed Σ Δ sources (var i) m checked source_types target_type m_type) as m_lift.
  pose proof (bundle_multimap_typed Σ Δ sources (var i) n checked source_types target_type n_type) as n_lift.
  pose proof (Logic.proj2 (term_presupposition Σ Δ _ _ checked m_lift)) as U_type.
  set (A := bundled_family_cell_type k s sources i m n).
  set (r := bundled_cutoff records).
  assert (A_formed : derivable Σ (j_ty Δ A)).
  { change (derivable Σ (j_ty Δ (cell k (gap_at s) (maps [ordered_tensor_source sources] (var i))
      (bundle_multimap sources (var i) m) (bundle_multimap sources (var i) n)))).
    apply reflexivity_cell_formation; try assumption. split; [now intros _|].
    destruct s; cbn; lia. }
  assert (prefix_context : derivable Σ (j_ctx (A :: Δ))) by now apply reflexivity_context_extend.
  destruct (OrderedTensorFamilyRows.el_typing_from_signature_context Σ Γ es i (Fam v s G)
    (Forall_inv premises) no_proj el) as [E_type p_type].
  apply maps_formation_iff in U_type as [_ [_ sources_formed]].
  destruct (OrderedTensorFamilyRows.el_projections_weakened _ _ _ 1 el) as [total_shift map_shift].
  assert (el_shift : el_of prefix (1+i) = Some (Fam v s (map (wk 1) G))).
  { exact (RelativeElAtCut.el_of_shifted_present [field A [r]] es i (Fam v s G) el). }
  destruct (el_comma_lift_typed Σ Γ prefix (1+i) v s (map (wk 1) G)
    prefix_context (no_projection_after_field A [r] es i no_proj) el_shift) as [α' o'].
  assert (transport_formed : derivable Σ (j_ty Ξ (pT T)) /\ derivable Σ (j_ty (pT T :: Ξ) (pS T)) /\
      derivable Σ (j_tm Ξ (fst_ T) (pT T)) /\ derivable Σ (j_tm Ξ (snd_ T) (ty_at (pS T) (fst_ T)))).
  { unfold T, Ξ, prefix.
    rewrite (bundled_family_transport_unfold k es sources records i v s G m n el). cbn zeta.
    pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked prefix_context (Forall_inv sources_formed)) as source'.
    pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked prefix_context target_type) as target'.
    pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked prefix_context E_type) as E'.
    pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked prefix_context p_type) as p'.
    pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked prefix_context m_lift) as m'.
    pose proof (weaken_typed_term_aligned Σ Δ [A] _ _ checked prefix_context n_lift) as n'.
    pose proof (variable_derivable Σ (A :: Δ) 0 A prefix_context eq_refl) as equation.
    change (derivable Σ (j_tm (A :: Δ) (wk 1 (fam_map (Fam v s G)))
      (maps [wk 1 (fam_total (Fam v s G))] (wk 1 (var i))))) in p'.
    change (derivable Σ (j_tm (A :: Δ) (wk 1 (fam_total (Fam v s G))) star)) in E'.
    rewrite <- total_shift in E', p'. rewrite <- map_shift in p'.
    destruct v.
    - destruct (transport_pair_types_formed Σ (A :: Δ) k _ _ Cocart s (map (wk 1) G) _ _ (var 0)
        checked source' target' E' p' m' n') as [base fiber].
      exact (conj base (conj fiber (comma_map_cell_transport_typed Σ (A :: Δ) k Cocart s (map (wk 1) G) _ _ _ _ _
        checked E' source' target' p' m' n' equation α' o'))).
    - destruct (transport_pair_types_formed Σ (A :: Δ) k _ _ Cart s (map (wk 1) G) _ _ (var 0)
        checked source' target' E' p' n' m') as [base fiber].
      exact (conj base (conj fiber (comma_map_cell_transport_typed Σ (A :: Δ) k Cart s (map (wk 1) G) _ _ _ _ _
        checked E' source' target' p' n' m' equation α' o'))). }
  destruct transport_formed as (base_type & dependent_type & transport_map & transport_proj).
  assert (field_ok : entry_ok FirstOnly [] [] None es (field A [r])).
  { apply ok_field; [exact closed_prefix|exact I| | |intros _; destruct k; now split].
    - constructor; [now apply ordered_tensor_source_recorded|constructor].
    - apply between_first; [reflexivity|rewrite app_nil_r|exact carrier].
      constructor; [now apply ordered_tensor_source_covariant|constructor]. }
  assert (over_ok : entry_ok FirstOnly [] [] None prefix annotation).
  { unfold annotation. eapply ok_over_cell with (k := k) (g := gap_at s) (v := v) (s := s)
      (A := maps [wk 1 (ordered_tensor_source sources)] (var (1+i)))
      (t := wk 1 (bundle_multimap sources (var i) m))
      (u := wk 1 (bundle_multimap sources (var i) n)) (G := map (wk 1) G).
    - discriminate.
    - change (Forall (over_ctx 1) (wk 1 w :: wk 1 c :: map (wk 1) inverses)).
      constructor; [now exists w|]. constructor; [now exists c|].
      apply Forall_map, Forall_forall. intros t _. now exists t.
    - exact no_proj.
    - reflexivity.
    - exact el_shift.
    - reflexivity.
    - now rewrite length_map.
    - exact record. }
  constructor.
  - apply ordinary_signature, placed_sg.
    + exact (more_entries _ _ _ _ _ _ (more_entries _ _ _ _ _ _ entries field_ok) over_ok).
    + now repeat constructor.
    + exact I.
  - change (Forall (derivable Σ)
      (j_ctx (sg_ctx (annotation :: prefix) ++ Γ) :: inverse_ok Ξ prefix annotation ++ entry_premises Γ es)).
    constructor; [|apply Forall_app; split; [exact inverse|exact (Forall_inv_tail premises)]].
    change (derivable Σ (j_ctx (eq_snd_over T (Pair (pT T) (pS T) (wk 1 w) (wk 1 c)) ::
      eq_fst T (Pair (pT T) (pS T) (wk 1 w) (wk 1 c)) :: Ξ))).
    destruct (bundled_family_transport_shape k es sources records i v s G m n el) as [shape non_object].
    fold prefix T in shape, non_object.
    destruct T as [B S f q]. cbn [pT pS fst_ snd_] in *.
    subst B. eapply unary_pair_comparison_formed; eassumption.
Qed.
