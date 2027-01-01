(* The native directed identity on a typed unary directed cell. *)
From Stdlib Require Import List Lia Sorting.Permutation.
From CaTTExp.Kernel Require Import Judgments Notions Scope.
From CaTTExp.Facts Require Import ContractionReflexivityTyping IdentityCoherence
  PartSourceArity PlacesAmbientSyntax ReflexivityDirected ReflexivityEquality ReflexivityTemplate RenamingInduction
  RenamingSyntax SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Lemma directed_identity_template H u :
  idt H u =
  coh (reflexivity_shape_type H :: reflexivity_shape_context H)
    (cell To (gap_of H) (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0))
    (u :: rev (shape_args H)).
Proof.
  exact (f_equal (fun t =>
    match t with coh Δ (cell Eq g A x y) args => coh Δ (cell To g A x y) args | _ => t end)
    (reflexivity_template H u)).
Qed.

Local Lemma unary_shape_base W C g fs :
  let H := Hom (Some ([W],C)) g fs in
  let A := reflexivity_shape_type H in
  of_maps A /\ base_type A = ([var (1 + 2*length fs)],var (2*length fs)).
Proof.
  induction fs as [|[[k l] r] fs IH] using rev_ind.
  - cbv zeta. destruct (reflexivity_shape_map_base [W] C g) as (_ & base & _).
    rewrite base. now split.
  - cbv zeta in *. change (Hom (Some ([W],C)) g (fs ++ [(k,l,r)])) with
      (with_face (Hom (Some ([W],C)) g fs) k l r).
    rewrite reflexivity_shape_type_add_face.
    destruct IH as [maps base]. unfold wk_ty. rewrite ren_ty_as_sub.
    cbn [of_maps base_type].
    split; [now apply of_maps_substitution|].
    rewrite base_type_substitution, base by exact maps.
    rewrite length_app. cbn [sub_args map fst snd sub tr_tm].
    replace (2 + (1 + 2 * length fs)) with (1 + 2 * (length fs + 1)) by lia.
    now replace (2 + 2 * length fs) with (2 * (length fs + 1)) by lia.
Qed.

Local Lemma unary_directed_identity_coherent W C g fs :
  let H := Hom (Some ([W],C)) g fs in
  all_to (ty_of H) -> g <= 1 ->
  coherent (reflexivity_context H)
    (cell To g (wk_ty 1 (reflexivity_shape_type H)) (var 0) (var 0)).
Proof.
  intros H directed gap.
  set (B := reflexivity_shape_type H).
  set (Δ := reflexivity_context H).
  set (names := seq 0 (length Δ)).
  set (st := State var names).
  destruct (reflexivity_template_operation_free H) as [free free_eq].
  destruct (reflexivity_directed_tail H [] var directed gap ltac:(reflexivity))
    as [_ [pasted (z & value)]].
  change (pasting (now Δ st) names) in pasted.
  change (value_of (now Δ st) names (var 0) z) in value.
  split; [discriminate|]. split; [exact free|]. split.
  - unfold reflexivity_result in free_eq. inversion free_eq; now constructor.
  - exists st. split.
    + split; [|exact pasted]. split; [constructor|].
      exact (Logic.proj1 (reflexivity_directed_tail H [] var directed gap ltac:(reflexivity))).
    + assert (maps : of_maps B).
      { exact (Logic.proj1 (unary_shape_base W C g fs)). }
      assert (base : base_of (view (wk_ty 1 B)) =
        Some ([var (2+2*length fs)],var (1+2*length fs))).
      { unfold wk_ty. rewrite ren_ty_as_sub, map_type_base by now apply of_maps_substitution.
        pose proof (Logic.proj2 (unary_shape_base W C g fs)) as shape. fold H B in shape.
        rewrite base_type_substitution, shape by exact maps.
        reflexivity. }
      assert (len : length Δ = 3+2*length fs).
      { unfold Δ. rewrite ReflexivityEquality.reflexivity_context_size. reflexivity. }
      unfold SC,st. cbn [sub_ty tr_ty tr_tm kappa rest].
      rewrite sub_ty_identity by (intro i; reflexivity).
      exists []. eapply one_cell with (Xs := [2+2*length fs]) (Z := 1+2*length fs);
        [exact base|exact value|exact value|].
      apply IdentityCoherence.chain_identity.
      * unfold names. apply seq_NoDup.
      * exact pasted.
      * constructor; [|constructor]. unfold names. rewrite len. apply in_seq. lia.
      * unfold names. rewrite len. apply in_seq. lia.
      * reflexivity.
Qed.

Theorem unary_directed_identity_typed Sigma Gamma W C g fs u :
  let H := Hom (Some ([W],C)) g fs in
  all_to (ty_of H) -> g <= 1 ->
  derivable Sigma (j_ty Gamma (ty_of H)) ->
  derivable Sigma (j_tm Gamma u (ty_of H)) ->
  derivable Sigma (j_tm Gamma (idt H u) (cell To g (ty_of H) u u)).
Proof.
  intros H directed gap formed typed. rewrite directed_identity_template.
  set (Δ := reflexivity_shape_context H).
  set (B := reflexivity_shape_type H).
  set (args := rev (shape_args H)).
  set (result := cell To g (wk_ty 1 B) (var 0) (var 0)).
  destruct (reflexivity_shape_arguments _ _ _ formed) as [arguments result_type].
  destruct (reflexivity_shape_formed _ _ _ formed) as [Δ_formed weaken].
  fold Δ B args in arguments,result_type,Δ_formed,weaken.
  pose proof (weaken [] Δ_formed) as B_formed.
  change (derivable Sigma (j_ty Δ (ren_ty (fun i => i) B))) in B_formed.
  rewrite ren_ty_id in B_formed.
  pose proof (reflexivity_context_extend _ _ _ B_formed) as context.
  pose proof (variable_derivable Sigma (B::Δ) 0 B context eq_refl) as binding.
  assert (instantiate : result[^ u :: args] = cell To g (ty_of H) u u).
  { unfold result. cbn [sub_ty tr_ty tr_tm]. f_equal.
    change ((wk_ty (length [u]) B)[^ [u] ++ args] = ty_of H).
    now rewrite reflexivity_substitute_outer,result_type. }
  rewrite <- instantiate. apply reflexivity_apply_coherence.
  - apply reflexivity_cell_formation; [exact (weaken [B] context)|exact binding|exact binding|].
    apply rename_gap, (reflexivity_shape_gap H).
    unfold H. change (side_holds (s_gap To g (ty_of (Hom (Some ([W],C)) g fs)))).
    split.
    + intros _. assert (convert : forall A, all_to A -> Rules.directed A)
        by (induction A; cbn [all_to Rules.directed] in *; tauto).
      now apply convert.
    +
    destruct fs as [|[[k l] r] fs] using rev_ind; [exact gap|].
    change (Hom (Some ([W],C)) g (fs ++ [(k,l,r)])) with
      (with_face (Hom (Some ([W],C)) g fs) k l r).
    now rewrite reflexivity_type_add_face.
  - exact (unary_directed_identity_coherent W C g fs directed gap).
  - apply substitution_iff. split; [exact context|].
    apply arguments_ext_iff. now rewrite result_type.
Qed.
