(* A protected variable projecting to the core is a declared carrier or
   the total object of its declared El. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientConeProjection PlacesAmbientFamilies
  PlacesAmbientProjectionLeaves PlacesAmbientSlice PlacesAmbientSyntax SliceProjectionSteps.

Lemma el_lookup_has_carrier es i F : el_of es i = Some F -> is_carrier es i = true.
Proof.
  unfold el_of, is_carrier.
  destruct (locate es i) as [[[[later e] rs] j]|]; [|discriminate].
  destruct later as [|a later]; [discriminate|].
  destruct a; try discriminate.
  - destruct later as [|b later]; [discriminate|].
    destruct b, e; try discriminate; intros _; reflexivity.
  - destruct e; try discriminate; intros _; reflexivity.
Qed.

Theorem aligned_prefix_variable_projection f hid Z es i q :
  slice_prefix_after f hid Z [] es -> i < total entry_size es ->
  lies_over hid Z (es ++ []) (var i) q ->
  substituted_lies_over f hid Z (es ++ []) (var i) q.
Proof.
  intros prefix inside valid.
  remember (es ++ []) as scope eqn:bound in valid.
  remember (var i) as X eqn:displayed in valid.
  destruct valid as
    [hid Z scope
    |hid Z scope j A carrier found declared
    |hid Z scope j F p family child
    |hid Z scope w term base
    |hid Z scope flip S k p child
    |hid Z scope P over slice
    |hid Z scope flip g N X C n x p child side
    |hid Z scope flip N X F x M G r p child fixed]; subst scope.
  - discriminate displayed.
  - injection displayed as index. subst i.
    assert (local : is_carrier es (S j) = true) by now rewrite app_nil_r in carrier.
    exact (substituted_local_carrier_projection f hid Z [] es (S j) (var j) prefix local
      (lies_carrier _ _ _ _ _ carrier found declared)).
  - assert (local : is_carrier es j = true).
    { apply el_lookup_has_carrier with (F := F). now rewrite app_nil_r in family. }
    rewrite <- displayed at 1.
    exact (lies_el_substitution_step f hid Z (es ++ []) j F p family
      (substituted_local_carrier_projection f hid Z [] es j p prefix local child)).
  - exfalso. destruct (val_total w) as [j| | | | | | | | |]; try discriminate displayed.
    change (var (total entry_size (es ++ []) + j) = var i) in displayed.
    rewrite app_nil_r in displayed. injection displayed. lia.
  - now destruct flip.
  - discriminate displayed.
  - discriminate displayed.
  - discriminate displayed.
Qed.

Theorem aligned_prefix_variable_sources f hid Z es Xs q :
  slice_prefix_after f hid Z [] es -> list_over hid Z (es ++ []) Xs q ->
  (forall S_ p, lies_over hid Z (es ++ []) S_ p ->
    ((Xs = [S_] /\ q = p) \/
      exists flip k, Xs = on_disk flip S_ k /\ q = list_proj flip S_ k (core_at (es ++ []) Z) p) ->
    exists i, S_ = var i /\ i < total entry_size es) ->
  substituted_list_over f hid Z (es ++ []) Xs q.
Proof.
  intros prefix source variable.
  apply (list_over_substitution_from_source f hid Z (es ++ []) Xs q source).
  intros S_ p original shape. destruct (variable S_ p original shape) as (i & -> & inside).
  exact (aligned_prefix_variable_projection f hid Z es i p prefix inside original).
Qed.
