(* Substitution in a generated morphism context, using the original placed
   signature and fresh placeholders for the local morphism variables. *)
From CaTTExp.Kernel Require Import Places Scope.
From CaTTExp.Facts Require Import ConeSubstitution FiniteSubstitution LiftSignatureSubstitution
  PlacesAmbientSyntax RenamingSyntax SignatureContextSubstitution SignaturePlacedContextSubstitution SignatureSourceSubstitution SourceSubstitution StructureSourceSubstitution
  Substitution.

Local Definition move_bound_names n k j :=
  var (if j <? k then n + j else j - k).

Local Definition place_morphism_names n k i j :=
  var (if j <? n then i + k + j else if j <? n + k then i + (j - n) else j - (n + k)).

Local Lemma substitute_signature_comp P f g :
  sub_sg g (sub_sg f P) = sub_sg (compose_sub f g) P.
Proof.
  pose proof (sub_tm_comp (gen P 0) f g (compose_sub f g) (fun _ => eq_refl)) as same.
  now injection same.
Qed.

Local Lemma morphism_placeholder_signature n k i P :
  scoped_sg n P ->
  sub_sg (place_morphism_names n k i) P = wk_sg i (wk_sg k P).
Proof.
  intros scope. rewrite !ConeSubstitution.wk_sg_as_sub, substitute_signature_comp.
  assert (agree : agree_below n (place_morphism_names n k i)
    (compose_sub (fun j => var (k+j)) (fun j => var (i+j)))).
  { intros j bound. unfold place_morphism_names.
    rewrite (Logic.proj2 (Nat.ltb_lt j n) bound). change (var (i+k+j) = var (i+(k+j))). f_equal. lia. }
  pose proof (sub_tm_agree (gen P 0) n _ _ scope agree) as same.
  now injection same.
Qed.

Local Lemma morphism_placeholder_arguments n k i s :
  scoped_args (k + n) s ->
  sub_args (place_morphism_names n k i) (sub_args (move_bound_names n k) s) = map (wk i) s.
Proof.
  intros scope. rewrite sub_args_comp.
  transitivity (sub_args (fun j => var (i+j)) s).
  - apply (sub_args_agree _ _ _ _ scope). intros j bound.
    unfold compose_sub, move_bound_names.
    change (place_morphism_names n k i (if j <? k then n + j else j - k) = var (i+j)).
    unfold place_morphism_names.
    destruct (j <? k) eqn:inside.
    + apply Nat.ltb_lt in inside.
      rewrite (Logic.proj2 (Nat.ltb_ge (n+j) n) ltac:(lia)),
        (Logic.proj2 (Nat.ltb_lt (n+j) (n+k)) ltac:(lia)). f_equal. lia.
    + apply Nat.ltb_ge in inside.
      rewrite (Logic.proj2 (Nat.ltb_lt (j-k) n) ltac:(lia)). f_equal. lia.
  - unfold sub_args. apply map_ext. intros t. symmetry. apply wk_as_sub.
Qed.

Local Lemma place_morphism_placeholders n k i :
  sub_args (place_morphism_names n k i) (vs (n + k) i) = vs 0 i.
Proof.
  assert (shift_seq : forall start count offset,
    map (Nat.add offset) (seq start count) = seq (offset + start) count).
  { intros start count offset. revert start.
    induction count as [|count IH]; intros start; [reflexivity|].
    cbn [seq map]. rewrite IH. now replace (offset + S start) with (S (offset + start)) by lia. }
  unfold vs, sub_args. rewrite map_map.
  replace (seq (n+k) i) with (map (Nat.add (n+k)) (seq 0 i))
    by (rewrite shift_seq, Nat.add_0_r; reflexivity).
  rewrite map_map. apply map_ext_in. intros j inside.
  change (place_morphism_names n k i (n + k + j) = var j).
  unfold place_morphism_names.
  rewrite (Logic.proj2 (Nat.ltb_ge (n+k+j) n) ltac:(lia)),
    (Logic.proj2 (Nat.ltb_ge (n+k+j) (n+k)) ltac:(lia)).
  f_equal. lia.
Qed.

Local Lemma mor_ty_ambient_under_binders n k f m d es i σ τ ones {bz} :
  all_entries m [] [] bz es ->
  scoped_sg n (Sg d es) ->
  scoped_ctx n (sg_ctx es) ->
  i < total mor_size es ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length ones = total mor_size es ->
  scoped_args (k + n) σ -> scoped_args (k + n) τ -> scoped_args (k + n) ones ->
  let P := Sg d es in
  let F := up_sub k f in
  let Q := wk_sg k (sub_sg f P) in
  sub_ty (up_sub i F)
    (mor_ty d (entries (wk_sg i (wk_sg k P))) i (map (wk i) σ) (map (wk i) τ)
      (vs 0 i) (map (wk i) ones)) =
  mor_ty d (entries (wk_sg i Q)) i (map (wk i) (sub_args F σ)) (map (wk i) (sub_args F τ))
    (vs 0 i) (map (wk i) (sub_args F ones)).
Proof.
  intros placed signature context index σ_width τ_width ones_width
    σ_scope τ_scope ones_scope P F Q.
  set (place := place_morphism_names n k i).
  set (move := move_bound_names n k).
  set (lifted := up_sub i F).
  set (before := mor_ty d es i (sub_args move σ) (sub_args move τ) (vs (n + k) i)
    (sub_args move ones)).
  assert (ambient_action : forall g,
    sub_ty g before =
    mor_ty d (entries (sub_sg g P)) i
      (sub_args g (sub_args move σ)) (sub_args g (sub_args move τ))
      (sub_args g (vs (n+k) i)) (sub_args g (sub_args move ones))).
  { intros g. unfold before. rewrite substitute_entries_direction.
    apply (mor_ty_checked_substitution n g m d es i _ _ _ _ (bz := bz)); try assumption.
    - exact (placed_signature_cut_atoms_substitution g d m [] [] bz es placed).
    - unfold sub_args. now rewrite length_map.
    - unfold sub_args. now rewrite length_map.
    - unfold vs. now rewrite length_map, length_seq.
    - unfold sub_args. now rewrite length_map. }
  assert (image_P : sub_sg place P = wk_sg i (wk_sg k P)).
  { now apply morphism_placeholder_signature. }
  assert (image_σ : sub_args place (sub_args move σ) = map (wk i) σ).
  { now apply morphism_placeholder_arguments. }
  assert (image_τ : sub_args place (sub_args move τ) = map (wk i) τ).
  { now apply morphism_placeholder_arguments. }
  assert (image_ones : sub_args place (sub_args move ones) = map (wk i) ones).
  { now apply morphism_placeholder_arguments. }
  assert (image_h : sub_args place (vs (n + k) i) = vs 0 i).
  { apply place_morphism_placeholders. }
  pose proof (ambient_action place) as first.
  rewrite image_P, image_σ, image_τ, image_ones, image_h in first.
  rewrite <- first.
  rewrite (sub_ty_comp before place lifted (compose_sub place lifted)) by reflexivity.
  rewrite ambient_action, <- substitute_signature_comp, image_P.
  rewrite <- !sub_args_comp, image_σ, image_τ, image_ones, image_h.
  unfold lifted, Q, F.
  rewrite !subst_weakened_signature, !subst_wk_args, subst_vs_local by lia.
  reflexivity.
Qed.

Theorem morphism_context_ambient_under_binders n k f m d es σ τ ones {bz} :
  all_entries m [] [] bz es ->
  scoped_sg n (Sg d es) ->
  scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length ones = total mor_size es ->
  scoped_args (k + n) σ -> scoped_args (k + n) τ -> scoped_args (k + n) ones ->
  let P := Sg d es in
  let F := up_sub k f in
  sub_ctx F (mor_ctx (wk_sg k P) σ τ ones) =
  mor_ctx (wk_sg k (sub_sg f P)) (sub_args F σ) (sub_args F τ) (sub_args F ones).
Proof.
  intros placed signature context σ_width τ_width ones_width σ_scope τ_scope ones_scope P F.
  unfold mor_ctx. rewrite !ConeSubstitution.wk_sg_as_sub, !substituted_signature_mor_size.
  rewrite <- !ConeSubstitution.wk_sg_as_sub.
  rewrite SignatureContextSubstitution.sub_ctx_numbered_parts. apply map_ext_in. intros i inside.
  apply in_rev in inside. apply in_seq in inside.
  cbn [dir_of]. apply (mor_ty_ambient_under_binders n k f m d es i σ τ ones (bz := bz)); try assumption.
  exact (Logic.proj2 inside).
Qed.
