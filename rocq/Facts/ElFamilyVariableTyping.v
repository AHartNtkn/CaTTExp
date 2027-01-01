(* Read the carrier, projection and fibration fields of El from a checked signature context. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CarrierProjectionStep FibrationSubstitution MorphismPrefixFormation OrderedTensorFamilyRows PlacesAmbientSyntax
  SourceMap Substitution TypedRenaming.
Import ListNotations.

Local Lemma indexed_family_part k j :
  j < fib_size -> part_of (vs k fib_size) j = var (k+(7-j)).
Proof.
  intros bound. unfold part_of, vs, fib_size in *.
  rewrite map_nth, seq_nth by lia. reflexivity.
Qed.

Local Definition projection_entries (B : option tm) :=
  match B with Some C => [proj C] | None => [] end.

Local Lemma family_type_lookup earlier B v s j :
  j < fib_size ->
  nth_error (sg_ctx (el v s :: projection_entries B ++ carrier :: earlier)) (7-j) =
  Some (fib_ty v s (var (length (projection_entries B)+j)) (var (j-1)) (var (j-2)) j
    (var (j-3)) (var (j-4)) (var (j-5)) (var (j-6)) (var (j-7))).
Proof.
  intro bound. unfold fib_size in bound.
  destruct B; do 8 (destruct j as [|j]; [reflexivity|]); lia.
Qed.

Local Lemma raised_family_entry_type v s k j B :
  j < fib_size ->
  wk_ty (S (k+(7-j))) (fib_ty v s (var (length (projection_entries B)+j)) (var (j-1)) (var (j-2)) j
    (var (j-3)) (var (j-4)) (var (j-5)) (var (j-6)) (var (j-7))) =
  fib_ty_at v s (var (k+(fib_size + length (projection_entries B)))) (vs k fib_size) j.
Proof.
  intro bound. unfold wk_ty, fib_ty_at.
  rewrite ren_ty_as_sub, fib_ty_substitution.
  cbn [sub tr_tm].
  rewrite !indexed_family_part by (unfold fib_size; lia).
  unfold fib_size in bound |- *.
  destruct B; cbn [length projection_entries] in *;
    destruct j as [|[|[|[|[|[|[|[|j]]]]]]]].
  all: try lia; cbn [Nat.sub].
  all: repeat match goal with
  | |- context[var (S (?base + ?l) + ?r)] =>
      let offset := eval compute in (1+l+r) in
      replace (S (base+l)+r) with (base+offset) by lia
  end.
  all: reflexivity.
Qed.

Local Lemma el_family_block_typed Σ Γ later earlier B v s :
  let block := el v s :: projection_entries B ++ carrier :: earlier in
  let es := later ++ block in
  let k := total entry_size later in
  let i := k + (fib_size + length (projection_entries B)) in
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (var i) star) /\
  Forall (derivable Σ) (families_ok (sg_ctx es ++ Γ) [Fibration (var i) v s (vs k fib_size)]).
Proof.
  intros block es k i context.
  assert (suffix : skipn k (sg_ctx es) = sg_ctx block) by
    exact (signature_context_suffix later block).
  assert (lookup : forall j A, nth_error (sg_ctx block) j = Some A ->
      nth_error (sg_ctx es ++ Γ) (k+j) = Some A).
  { intros j A located. rewrite nth_error_app1.
    - now rewrite <- nth_error_skipn, suffix.
    - apply nth_error_Some. rewrite <- nth_error_skipn, suffix, located. discriminate. }
  split.
  - assert (object : nth_error (sg_ctx block) (fib_size + length (projection_entries B)) = Some star)
      by (destruct B; reflexivity).
    exact (variable_derivable Σ _ i star context (lookup _ _ object)).
  - unfold families_ok. cbn [flat_map base variance its_side data]. rewrite app_nil_r, Forall_map, Forall_forall.
    intros j in_range. apply in_seq in in_range as [_ bound].
    rewrite indexed_family_part by exact bound.
    unfold i. rewrite <- (raised_family_entry_type v s k j B) by exact bound.
    exact (variable_derivable Σ _ (k+(7-j)) _ context (lookup _ _ (family_type_lookup earlier B v s j bound))).
Qed.

Theorem ordinary_el_family_typed Σ Γ es i v s G :
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  proj_of es i = None -> el_of es i = Some (Fam v s G) ->
  length G = fib_size /\ derivable Σ (j_tm (sg_ctx es ++ Γ) (var i) star) /\
  Forall (derivable Σ) (families_ok (sg_ctx es ++ Γ) [Fibration (var i) v s G]).
Proof.
  intros context no_proj found.
  destruct (OrderedTensorFamilyRows.ordinary_el_layout es i (Fam v s G) no_proj found)
    as (later & earlier & v0 & s0 & -> & -> & family).
  inversion family; subst v0 s0 G.
  split; [unfold vs; now rewrite length_map, length_seq|].
  exact (el_family_block_typed Σ Γ later earlier None v s context).
Qed.

Local Lemma projected_el_layout es i F p C :
  proj_of es i = Some (p,C) -> el_of es i = Some F ->
  exists later earlier v s B,
    es = later ++ el v s :: proj B :: carrier :: earlier /\
    i = total entry_size later + (fib_size+1) /\
    F = Fam v s (vs (total entry_size later) fib_size) /\
    p = var (i-1) /\ C = wk i B.
Proof.
  intros projection found. unfold el_of, proj_of, locate in *.
  destruct (locate_ [] es i) as [[[[a e] b] j]|] eqn:location; [|discriminate].
  destruct a as [|a0 a]; [now destruct e|].
  destruct a0, e; try discriminate projection. injection projection as <- <-.
  destruct a as [|a0 a]; [discriminate|].
  destruct a0; try discriminate found. injection found as <-.
  destruct (locate_decomposition _ _ _ _ _ _ _ location) as (layout & small & width).
  symmetry in layout.
  change (es = ((rev a ++ [el v s]) ++ [proj B]) ++ carrier :: b) in layout.
  rewrite <- !app_assoc in layout. cbn [app] in layout.
  assert (j = 0) by (cbn [entry_size] in small; lia). subst j.
  set (k := total entry_size (rev a)).
  assert (offset : i = k + (fib_size+1)).
  { unfold k. rewrite reversed_entry_width.
    cbn [total entry_size] in width. lia. }
  exists (rev a), b, v, s, B. repeat split; try assumption.
  rewrite offset. now replace (k + (fib_size+1) - 1 - fib_size) with k by lia.
Qed.

Local Lemma projected_el_projection_slot later earlier v s B :
  nth_error (sg_ctx (later ++ el v s :: proj B :: carrier :: earlier))
    (total entry_size later + fib_size) = Some (maps [var 0] B).
Proof. rewrite <- nth_error_skipn, signature_context_suffix. reflexivity. Qed.

Theorem projected_el_core_projection hid Z vis es i F p C :
  sliced hid Z vis es ->
  proj_of (es ++ vis) i = Some (p,C) ->
  el_of (es ++ vis) i = Some F ->
  carrier_at es i ->
  p = var (i-1) /\ C = core_at (es ++ vis) Z.
Proof.
  intros slice projection found local_carrier.
  destruct (projected_el_layout (es ++ vis) i F p C projection found)
    as (later & earlier & v & s & B & layout & position & _ & -> & ->).
  split; [reflexivity|].
  assert (listed : is_carrier es i = true) by
    exact (Logic.proj2 (is_carrier_iff es i) local_carrier).
  destruct (sliced_carrier_declaration hid Z vis es slice i listed) as
    (j & A & index & slot & projection_type).
  assert (j_offset : j = total entry_size later + fib_size) by lia. subst j.
  rewrite layout, projected_el_projection_slot in slot. injection slot as <-.
  pose proof (f_equal (fun T => snd (base_type T)) projection_type) as output.
  rewrite index. exact output.
Qed.

Theorem projected_el_family_typed Σ Γ es i v s G p C :
  derivable Σ (j_ctx (sg_ctx es ++ Γ)) ->
  proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  carrier_at es i /\ length G = fib_size /\ derivable Σ (j_tm (sg_ctx es ++ Γ) (var i) star) /\
  Forall (derivable Σ) (families_ok (sg_ctx es ++ Γ) [Fibration (var i) v s G]) /\
  derivable Σ (j_tm (sg_ctx es ++ Γ) p (maps [var i] C)).
Proof.
  intros context projection found.
  destruct (projected_el_layout es i (Fam v s G) p C projection found)
    as (later & earlier & v0 & s0 & B & -> & -> & family & -> & ->).
  inversion family; subst v0 s0 G.
  split.
  { pose proof (carrier_at_prefix (later ++ [el v s;proj B]) earlier) as bound.
    rewrite total_entry_size_app in bound. rewrite <- app_assoc in bound. exact bound. }
  split; [unfold vs; now rewrite length_map, length_seq|].
  destruct (el_family_block_typed Σ Γ later earlier (Some B) v s context) as [object fields].
  split; [exact object|]. split; [exact fields|].
  set (k := total entry_size later).
  replace (k + (fib_size+1) - 1) with (k+fib_size) by lia.
  assert (lookup : nth_error (sg_ctx (later ++ el v s :: proj B :: carrier :: earlier) ++ Γ)
    (k+fib_size) = Some (maps [var 0] B)).
  { rewrite nth_error_app1.
    - exact (projected_el_projection_slot later earlier v s B).
    - apply nth_error_Some. rewrite projected_el_projection_slot. discriminate. }
  pose proof (variable_derivable Σ _ (k+fib_size) _ context lookup) as p_type.
  change (derivable Σ (j_tm (sg_ctx (later ++ el v s :: proj B :: carrier :: earlier) ++ Γ)
    (var (k+fib_size)) (maps [var (S (k+fib_size) + 0)] (wk (S (k+fib_size)) B)))) in p_type.
  rewrite Nat.add_0_r in p_type.
  replace (k+(fib_size+1)) with (S (k+fib_size)) by lia. exact p_type.
Qed.
