(* Scope of the carrier and fibration morphism component types. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import IdentityComponentScope MorphismSourceScope NamedScope ScopeTraversal.

Lemma carrier_component_type_scope n d es j σ τ h ones :
  length σ = total entry_size (carrier :: es) -> scoped_args n σ ->
  length τ = total entry_size (carrier :: es) -> scoped_args n τ ->
  scoped_ty n (comp_ty d es carrier j σ τ h ones).
Proof.
  intros σ_width σ_scope τ_width τ_scope.
  cbn [comp_ty scoped_ty scoped_all].
  split.
  - split; [|exact I]. apply scoped_args_nth_default; [exact σ_scope|cbn [total entry_size] in σ_width; lia].
  - apply scoped_args_nth_default; [exact τ_scope|cbn [total entry_size] in τ_width; lia].
Qed.

Local Lemma into_pull_scope n E S X p f W e x i :
  scoped_tm n E -> scoped_tm n S -> scoped_tm n X -> scoped_tm n p -> scoped_tm n f ->
  scoped_tm n W -> scoped_tm n e -> scoped_tm n x -> scoped_tm n i ->
  scoped_tm n (into_pull E S X p f W e x i).
Proof.
  intros E_scope S_scope X_scope p_scope f_scope W_scope e_scope x_scope i_scope.
  split; [now apply pull_signature_scope|].
  exact (conj i_scope (conj x_scope (conj e_scope (conj W_scope I)))).
Qed.

Lemma el_component_type_scope n m d es v s j σ τ h ones {bz} :
  j < mor_size (el v s) -> all_entries m [] [] bz (el v s :: es) ->
  length σ = total entry_size (el v s :: es) -> scoped_args n σ ->
  length τ = total entry_size (el v s :: es) -> scoped_args n τ ->
  length h = total mor_size es + j -> scoped_args n h ->
  scoped_ty n (comp_ty d es (el v s) j σ τ h ones).
Proof.
  intros index placed σ_width σ_scope τ_width τ_scope h_width h_scope.
  cbn [mor_size] in index.
  set (offset := match es with proj _ :: _ => 1 | _ => 0 end).
  assert (σ_bound : fib_size + offset < length σ).
  { rewrite σ_width. destruct (top_el_carrier _ _ _ _ placed) as [[tail ->]|[B [tail ->]]];
      unfold offset; cbn [total entry_size]; lia. }
  assert (τ_bound : fib_size + offset < length τ) by lia.
  assert (h_bound : offset + j < length h).
  { rewrite h_width. destruct (top_el_carrier _ _ _ _ placed) as [[tail ->]|[B [tail ->]]];
      unfold offset; cbn [total mor_size]; lia. }
  unfold fib_size in σ_bound, τ_bound.
  assert (σ_nth : forall i, i <= 8 + offset -> scoped_tm n (nth i σ (var 0))).
  { intros i bound. apply scoped_args_nth_default; [exact σ_scope|lia]. }
  assert (τ_nth : forall i, i <= 8 + offset -> scoped_tm n (nth i τ (var 0))).
  { intros i bound. apply scoped_args_nth_default; [exact τ_scope|lia]. }
  assert (h_nth : forall i, i <= offset + j -> scoped_tm n (nth i h (var 0))).
  { intros i bound. apply scoped_args_nth_default; [exact h_scope|lia]. }
  set (X := nth (8 + offset) σ (var 0)).
  set (E := nth 7 σ (var 0)).
  set (p := nth 6 σ (var 0)).
  set (X' := nth (8 + offset) τ (var 0)).
  set (E' := nth 7 τ (var 0)).
  set (p' := nth 6 τ (var 0)).
  set (hX := nth (offset + j) h (var 0)).
  set (PB := pull E' X X' p' hX).
  assert (X_scope : scoped_tm n X) by (apply σ_nth; lia).
  assert (E_scope : scoped_tm n E) by (apply σ_nth; lia).
  assert (p_scope : scoped_tm n p) by (apply σ_nth; lia).
  assert (X'_scope : scoped_tm n X') by (apply τ_nth; lia).
  assert (E'_scope : scoped_tm n E') by (apply τ_nth; lia).
  assert (p'_scope : scoped_tm n p') by (apply τ_nth; lia).
  assert (hX_scope : scoped_tm n hX) by (apply h_nth; lia).
  assert (PB_scope : scoped_tm n PB) by (apply pull_signature_scope; assumption).
  change (scoped_ty n (match j with
    | 0 => maps [E] E'
    | 1 => eqT (maps [E] X') (thenm E E' X' (nth (j-1) h (var 0)) p')
        (thenm E X X' p hX)
    | 2 => Inv1 E PB
    | _ => Inv2 E PB (into_pull E' X X' p' hX E (nth (j-1) h (var 0)) p (nth 1 h (var 0)))
        (nth 0 h (var 0))
    end)).
  destruct j as [|[|[|[|j]]]]; try lia.
  - exact (conj (conj E_scope I) E'_scope).
  - apply eqT_scope.
    + exact (conj (conj E_scope I) X'_scope).
    + apply thenm_scope; try assumption. apply h_nth. lia.
    + apply thenm_scope; assumption.
  - apply eqT_scope; [exact I|exact E_scope|exact PB_scope].
  - apply eqT_scope.
    + exact (conj (conj E_scope I) PB_scope).
    + apply arrow_of_scope; [exact (conj I I)|exact E_scope|exact PB_scope|].
      apply h_nth. lia.
    + apply into_pull_scope; try assumption; apply h_nth; lia.
Qed.
