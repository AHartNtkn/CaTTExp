(* Bound the structure-specific recorded source map by its displayed data. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ValueHeadBuilders MorphismAtomHeadBounds
  MorphismBuilderHeadBounds RecordedSourceMapHeadBounds.

Local Lemma bounded_value_fields n w :
  value_head_bound w <= n ->
  term_head_bound (val_total w) <= n /\ term_head_bound (val_map w) <= n /\ term_head_bound (val_source w) <= n.
Proof.
  intro w_bound.
  destruct (Logic.proj1 (bounded_values_and_families n) w w_bound) as [total map_bound].
  exact (conj total (conj map_bound (bounded_value_source n w w_bound))).
Qed.

Theorem structured_source_maps_head_bounded : structure_source_map_head_bounds.
Proof.
  intros n self d es σ τ h ones Z P m self_bound entries σ_bound τ_bound h_bound ones_bound value_bound.
  cbv beta iota zeta delta [source_map].
  set (cut := length es - m).
  set (a := total entry_size (firstn cut es)).
  set (b := total mor_size (firstn cut es)).
  set (es' := skipn cut es).
  set (σ' := skipn a σ). set (τ' := skipn a τ).
  set (h' := skipn b h). set (ones' := skipn b ones).
  pose proof (bounded_skip_entries n es cut entries) as es'_bound.
  pose proof (bounded_skip_terms n σ a σ_bound) as σ'_bound.
  pose proof (bounded_skip_terms n τ a τ_bound) as τ'_bound.
  pose proof (bounded_skip_terms n h b h_bound) as h'_bound.
  pose proof (bounded_skip_terms n ones b ones_bound) as ones'_bound.
  set (w := tr_value (nat -> nat) (fun f n => var (f n)) up_ren (fun n => n - a) (structure Z P)).
  assert (w_bound : value_head_bound w <= n) by now apply bounded_renamed_value.
  set (w0 := sub_value (at_ σ') w).
  set (wτ := sub_value (at_ τ') w).
  set (arity := total entry_size es').
  set (components := total mor_size es').
  set (K := arity + components).
  set (wgen := sub_value (fun x => if x <? arity then var (components + x) else var (x + components)) w).
  set (wσ := wk_value K w0).
  assert (w0_bound : value_head_bound w0 <= n).
  { apply bounded_substituted_value; [|exact w_bound].
    intro j. apply argument_at_head_bound, list_head_bound_iff, σ'_bound. }
  assert (wτ_bound : value_head_bound wτ <= n).
  { apply bounded_substituted_value; [|exact w_bound].
    intro j. apply argument_at_head_bound, list_head_bound_iff, τ'_bound. }
  assert (wgen_bound : value_head_bound wgen <= n).
  { apply bounded_substituted_value; [|exact w_bound].
    intro j. destruct (j <? arity); apply bounded_var. }
  assert (wσ_bound : value_head_bound wσ <= n) by now apply bounded_renamed_value.
  destruct (bounded_value_fields n w0 w0_bound) as (total0 & map0 & source0).
  destruct (bounded_value_fields n wτ wτ_bound) as (totalτ & mapτ & sourceτ).
  destruct (bounded_value_fields n wgen wgen_bound) as (totalgen & mapgen & sourcegen).
  destruct (bounded_value_fields n wσ wσ_bound) as (totalσ & _ & sourceσ).
  set (CS := maps [val_source wσ] (val_source wgen)).
  assert (CS_bound : type_head_bound CS <= n).
  { unfold CS. apply bounded_maps. split; [now constructor|exact sourcegen]. }
  set (Sh := fun j e => con (ordinary_motive (eMor (wk_sg j (Sg d es')) (map (wk j) σ')))
    (ren_ty (wk_in K j) CS) (id_ob (wk j (val_source w0))) e).
  assert (Sh_bound : forall j e, bounded_terms n e -> term_head_bound (Sh j e) <= n).
  { intros j e args. unfold Sh. apply bounded_construction.
    - change (Nat.max (signature_head_bound (wk_sg j (Sg d es')))
        (args_head_bound (map (wk j) σ')) <= n).
      apply Nat.max_lub_iff. split.
      + apply bounded_weakened_signature. now apply list_head_bound_iff.
      + apply list_head_bound_iff. now apply bounded_weakened_terms.
    - now apply rename_type_head_bound.
    - apply bounded_id_ob. unfold wk. now apply rename_term_head_bound.
    - exact args. }
  fold Sh.
  set (f := Sh K (vs 0 K)).
  assert (f_bound : term_head_bound f <= n) by (apply Sh_bound, bounded_vs).
  set (C := eqT star (val_total wσ)
    (pull (val_total wgen) (val_source wσ) (val_source wgen) (val_map wgen) f)).
  assert (C_bound : type_head_bound C <= n).
  { unfold C. apply bounded_eqT; [apply Nat.le_0_l|exact totalσ|].
    apply bounded_pull.
    constructor; [exact totalgen|]. constructor; [exact sourceσ|].
    constructor; [exact sourcegen|]. constructor; [exact mapgen|].
    constructor; [exact f_bound|constructor]. }
  set (M := family_motive (Sg d es') σ' [val_source wσ] (Some (Cocart, After))
    (motive_direct wσ) (motive_after wgen f)).
  assert (M_bound : motive_head_bound M <= n).
  { change (Nat.max (list_head_bound entry_head_bound es') (Nat.max (args_head_bound σ')
      (Nat.max (args_head_bound [val_source wσ])
        (Nat.max (value_head_bound wσ) (Nat.max (value_head_bound wgen) (term_head_bound f))))) <= n).
    rewrite !Nat.max_lub_iff.
    split; [now apply list_head_bound_iff|].
    split; [now apply list_head_bound_iff|].
    split; [apply list_head_bound_iff; now constructor|now repeat split]. }
  set (p := con (ordinary_motive (ePt false 1 (maps [val_source w0] (val_source w0)) (id_ob (val_source w0))))
    (eqT star (wk 2 (val_total w0)) (pull (wk 2 (val_total w0))
      (wk 2 (val_source w0)) (wk 2 (val_source w0)) (wk 2 (val_map w0)) (var 1)))
    (fst (self (val_total w0) (val_source w0) (val_map w0)))
    [conb (ordinary_motive (eMor (Sg d es') σ')) CS (id_ob (val_source w0)); Sh 0 (ones' ++ σ')]).
  assert (identity_motive : motive_head_bound (ordinary_motive (eMor (Sg d es') σ')) <= n).
  { change (Nat.max (list_head_bound entry_head_bound es') (args_head_bound σ') <= n).
    apply Nat.max_lub_iff. split; now apply list_head_bound_iff. }
  assert (p_bound : term_head_bound p <= n).
  { unfold p. apply bounded_construction.
    - change (Nat.max (type_head_bound (maps [val_source w0] (val_source w0)))
        (term_head_bound (id_ob (val_source w0))) <= n).
      apply Nat.max_lub_iff. split.
      + apply bounded_maps. split; [now constructor|exact source0].
      + now apply bounded_id_ob.
    - apply bounded_eqT; [apply Nat.le_0_l| |].
      + unfold wk. now apply rename_term_head_bound.
      + apply bounded_pull.
        assert (total_under : term_head_bound (wk 2 (val_total w0)) <= n)
          by exact (Logic.proj2 (rename_term_head_bound (val_total w0) (Nat.add 2) n) total0).
        assert (source_under : term_head_bound (wk 2 (val_source w0)) <= n)
          by exact (Logic.proj2 (rename_term_head_bound (val_source w0) (Nat.add 2) n) source0).
        assert (map_under : term_head_bound (wk 2 (val_map w0)) <= n)
          by exact (Logic.proj2 (rename_term_head_bound (val_map w0) (Nat.add 2) n) map0).
        constructor; [exact total_under|]. constructor; [exact source_under|].
        constructor; [exact source_under|]. constructor; [exact map_under|].
        constructor; [apply bounded_var|constructor].
    - exact (Logic.proj1 (self_bound _ _ _ total0 source0 map0)).
    - constructor.
      + apply bounded_beta_constructor; [exact identity_motive|exact CS_bound|now apply bounded_id_ob].
      + constructor; [apply Sh_bound; now apply Forall_app|constructor]. }
  set (κ := con M C p (h' ++ τ')).
  assert (κ_bound : term_head_bound κ <= n) by (apply bounded_construction; try assumption; now apply Forall_app).
  set (B := pull_sg (val_total wτ) (val_source w0) (val_source wτ)
    (val_map wτ) (Sh 0 (h' ++ τ'))).
  assert (B_bound : signature_head_bound B <= n).
  { unfold B. apply bounded_pull_sg.
    constructor; [exact totalτ|]. constructor; [exact source0|].
    constructor; [exact sourceτ|]. constructor; [exact mapτ|].
    constructor; [apply Sh_bound; now apply Forall_app|constructor]. }
  change (bounded_terms n [val_total w0] /\
    term_head_bound (thenm (val_total w0) (gen B 0) (val_total wτ)
      (cong_T star (val_total w0) (gen B 0) κ) (gen B 1)) <= n).
  split; [now constructor|].
  apply bounded_thenm. constructor; [exact total0|].
  constructor; [exact (bounded_gen n B 0 B_bound)|]. constructor; [exact totalτ|].
  constructor; [|constructor; [exact (bounded_gen n B 1 B_bound)|constructor]].
  apply bounded_cong_T; [apply Nat.le_0_l|exact total0|exact (bounded_gen n B 0 B_bound)|exact κ_bound].
Qed.
