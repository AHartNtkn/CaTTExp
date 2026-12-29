(* Argument instantiation and prefixes of the computed morphism telescope. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Scope.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution LiftComponentSubstitution LiftSignatureSubstitution
  MorphismContextSubstitution OrdinaryMorphismFormation PlacesAmbientFrame PlacesAmbientSyntax RenamingSound
  RuleWidths ScopeTraversal SignatureSourceSubstitution SignatureContextSubstitution SignaturePlacedContextSubstitution
  SourceSubstitution StructureSourceSubstitution Substitution SubstitutionJudgment TypedRenaming.
Import ListNotations.

Definition shift_variables (k : nat) : nat -> tm := fun j => var (k + j).

Lemma telescope_variables_length o k : length (vs o k) = k.
Proof. unfold vs. now rewrite length_map, length_seq. Qed.

Lemma telescope_variable_lookup o k j :
  j < k -> at_ (vs o k) j = var (o + j).
Proof.
  intro bound. unfold at_, vs.
  rewrite (@nth_indep _ _ _ _ (var (nth j (seq o k) 0))) by now rewrite length_map, length_seq.
  now rewrite map_nth, seq_nth.
Qed.

Lemma instantiate_weakened_telescope_term k s t :
  length s = k -> sub (at_ s) (wk k t) = t.
Proof.
  intro width. rewrite substitute_weakened_morphism_term. apply sub_tm_identity.
  intro i. now apply morphism_arguments_lookup_ambient.
Qed.

Lemma instantiate_weakened_telescope_arguments k s ts :
  length s = k -> sub_args (at_ s) (map (wk k) ts) = ts.
Proof.
  intro width. unfold sub_args. rewrite map_map.
  induction ts as [|t ts IH]; [reflexivity|].
  cbn [map]. now rewrite IH, instantiate_weakened_telescope_term.
Qed.

Lemma instantiate_telescope_variables k s :
  length s = k -> sub_args (at_ s) (vs 0 k) = s.
Proof.
  intro width. unfold sub_args, vs. rewrite map_map.
  apply nth_ext with (d := var 0) (d' := var 0).
  - now rewrite length_map, length_seq, width.
  - rewrite length_map, length_seq. intros i bound.
    rewrite (@nth_indep tm _ i (var 0) (at_ s 0)) by now rewrite length_map, length_seq.
    rewrite map_nth with (d := 0), seq_nth by lia.
    unfold at_. apply nth_indep. lia.
Qed.

Lemma weaken_relative_arguments Σ Γ F s T :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_args Γ s T) ->
  derivable Σ (j_args (F ++ Γ) (map (wk (length F)) s)
    (sub_ctx (shift_variables (length F)) T)).
Proof.
  intros checked formed args.
  pose proof (derivable_renaming_aligned Σ checked _ args Γ (F ++ Γ) []
    (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Γ F formed)) as image.
  change (derivable Σ (j_args (F ++ Γ) (ren_args (up_ren 0 (Nat.add (length F))) s)
    (ren_prefix (up_ren 0 (Nat.add (length F))) T))) in image.
  unfold ren_args, ren_prefix in image. unfold shift_variables.
  assert (indices : forall i, up_ren 0 (Nat.add (length F)) i = length F + i) by (intro i; exact (shift_lookup 0 (Nat.add (length F)) i)).
  rewrite (map_ext (ren (up_ren 0 (Nat.add (length F)))) (wk (length F))
      (fun t => ren_tm_ext _ _ indices t)) in image.
  rewrite (CompleteSubstitution.sub_context_ext T _ _ (fun i => f_equal var (indices i))) in image.
  exact image.
Qed.

Lemma instantiate_indexed_morphism_type_at_placement n d es k σ τ h ones {m bz} :
  all_entries m [] [] bz es ->
  scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  k < total mor_size es ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  length h = k -> length ones = total mor_size es ->
  (mor_ty d (entries (wk_sg k (Sg d es))) k (map (wk k) σ) (map (wk k) τ)
    (vs 0 k) (map (wk k) ones))[^ h] = mor_ty d es k σ τ h ones.
Proof.
  intros placed scope context index widthσ widthτ widthh widthones.
  set (P := wk_sg k (Sg d es)).
  destruct (morphism_signature_weakening n k d es m placed scope context)
    as (placedP & scopeP & contextP).
  change (all_entries m [] [] (place_base (shift_variables k) [] bz) (entries P)) in placedP.
  fold P in scopeP, contextP.
  assert (widthP : sg_size P = total entry_size es).
  { unfold P. rewrite ConeSubstitution.wk_sg_as_sub, substituted_signature_entry_size. reflexivity. }
  assert (morsP : sg_mor P = total mor_size es) by apply RuleWidths.wk_signature_mor_length.
  pose proof (placed_signature_cut_atoms_substitution (at_ h) d m [] [] _ (entries P) placedP) as atoms.
  pose proof (mor_ty_checked_substitution (k+n) (at_ h) m d (entries P)
    k (map (wk k) σ) (map (wk k) τ) (vs 0 k) (map (wk k) ones) placedP scopeP contextP atoms) as action.
  change (total mor_size (entries P)) with (sg_mor P) in action.
  change (total entry_size (entries P)) with (sg_size P) in action.
  rewrite morsP, widthP, !length_map, telescope_variables_length in action.
  rewrite action by (assumption || reflexivity).
  rewrite !instantiate_weakened_telescope_arguments, instantiate_telescope_variables by exact widthh.
  rewrite <- (substitute_entries_direction (at_ h) P).
  replace (sub_sg (at_ h) P) with (Sg d es); [reflexivity|].
  unfold P. pose proof (instantiate_weakened_telescope_term k h (gen (Sg d es) 0) widthh) as same.
  change (gen (sub_sg (at_ h) (wk_sg k (Sg d es))) 0 = gen (Sg d es) 0) in same.
  symmetry. exact (f_equal (fun t => match t with gen Q _ => Q | _ => Sg d es end) same).
Qed.

Lemma morphism_frame_instantiation_at_placement n d es σ τ {m bz} :
  all_entries m [] [] bz es ->
  scoped_sg n (Sg d es) -> scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  let P := Sg d es in let k := sg_size P in let ones := one_mor d es σ in
  sub_ctx (at_ τ) (mor_ctx (wk_sg k P) (wks k σ) (vs 0 k) (wks k ones)) =
  mor_ctx P σ τ ones.
Proof.
  intros placed scope context widthσ widthτ P k ones.
  set (W := wk_sg k P).
  destruct (morphism_signature_weakening n k d es m placed scope context)
    as (placedW & scopeW & contextW).
  fold P W in placedW, scopeW, contextW.
  assert (widthW : sg_size W = k).
  { unfold W. rewrite ConeSubstitution.wk_sg_as_sub, substituted_signature_entry_size. reflexivity. }
  assert (morW : sg_mor W = sg_mor P) by apply RuleWidths.wk_signature_mor_length.
  assert (τ_width : length τ = k) by exact widthτ.
  pose proof (mor_ctx_checked_substitution (k+n) (at_ τ) m d (entries W)
    (wks k σ) (vs 0 k) (wks k ones) placedW scopeW contextW) as action.
  change (Sg d (entries W)) with W in action.
  change (total mor_size (entries W)) with (sg_mor W) in action.
  change (total entry_size (entries W)) with (sg_size W) in action.
  unfold wks in action |- *.
  rewrite widthW, morW, !length_map, telescope_variables_length in action. unfold ones in action |- *. rewrite one_mor_length in action.
  rewrite action by (assumption || reflexivity).
  rewrite !instantiate_weakened_telescope_arguments, instantiate_telescope_variables by exact τ_width.
  unfold W. pose proof (instantiate_weakened_telescope_term k τ (gen P 0) τ_width) as same.
  change (gen (sub_sg (at_ τ) (wk_sg k P)) 0 = gen P 0) in same.
  pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => P end) same) as equal_signatures.
  change (sub_sg (at_ τ) (wk_sg k P) = P) in equal_signatures.
  now rewrite equal_signatures.
Qed.

Lemma morphism_frame_arguments_at_placement Σ Γ d es σ τ h {m bz} :
  all_entries m [] [] bz es ->
  scoped_sg (length Γ) (Sg d es) -> scoped_ctx (length Γ) (sg_ctx es) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  derivable Σ (j_args Γ (h ++ τ) (morphism_frame (Sg d es) σ)).
Proof.
  intros placed scope context source target h_typed.
  unfold morphism_frame. apply append_relative_arguments; [exact target|].
  cbv beta iota zeta.
  change (dir_of (Sg d es)) with d. change (entries (Sg d es)) with es.
  rewrite (morphism_frame_instantiation_at_placement (length Γ) d es σ τ (m := m) (bz := bz)); try assumption.
  all: rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ).
Qed.

Lemma variables_of_weakened_telescope Σ Γ T F :
  derivable Σ (j_ctx (F ++ T ++ Γ)) ->
  derivable Σ (j_args (F ++ T ++ Γ) (vs (length F) (length T))
    (sub_ctx (shift_variables (length F + length T)) T)).
Proof.
  revert F. induction T as [|A T IH]; intros F formed.
  - cbn [sub_ctx length vs seq map app]. now apply arguments_empty_iff.
  - assert (shape : length F + length (A :: T) = length (F ++ [A]) + length T).
    { rewrite length_app. cbn [length]. lia. }
    change (derivable Σ (j_args (F ++ A :: T ++ Γ)
      (var (length F) :: vs (S (length F)) (length T))
      (sub_ctx (shift_variables (length F + length (A :: T))) (A :: T)))).
    apply arguments_ext_iff. split.
    + specialize (IH (F ++ [A])).
      rewrite <- app_assoc, length_app in IH. cbn [app length] in IH.
      rewrite Nat.add_1_r in IH. rewrite shape, length_app. cbn [length].
      rewrite Nat.add_1_r. exact (IH formed).
    + idtac.
      assert (declaration : nth_error (F ++ A :: T ++ Γ) (length F) = Some A).
      { rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag. }
      pose proof (variable_derivable Σ _ _ _ formed declaration) as variable_typed.
      change (derivable Σ (j_tm (F ++ A :: T ++ Γ) (var (length F)) (wk_ty (S (length F)) A))) in variable_typed.
      replace ((sub_ty (up_sub (length T) (shift_variables (length F + length (A :: T)))) A)
                [^ vs (S (length F)) (length T)]) with (wk_ty (S (length F)) A); [exact variable_typed|].
      unfold wk_ty. rewrite ren_ty_as_sub. symmetry.
      apply sub_ty_comp. intros j.
      destruct (Nat.lt_ge_cases j (length T)) as [local|outside].
      * rewrite up_sub_keeps by exact local.
        change (at_ (vs (S (length F)) (length T)) j = var (S (length F) + j)).
        now apply telescope_variable_lookup.
      * replace j with (length T + (j - length T)) at 1 by lia.
        rewrite up_sub_shift. unfold shift_variables.
        change (at_ (vs (S (length F)) (length T))
          (length T + (length F + length (A :: T) + (j - length T))) =
          var (S (length F) + j)).
        rewrite (morphism_arguments_lookup_ambient _ (length T)) by apply telescope_variables_length.
        cbn [length]. f_equal. lia.
Qed.

Lemma mor_type_at_new_entry d es e σ τ h ones x y o :
  mor_size e = 1 ->
  mor_ty d (e :: es) (total mor_size es) (x :: σ) (y :: τ) h (o :: ones) =
  comp_ty d es e 0 (x :: σ) (y :: τ) h ones.
Proof.
  intro width. cbn [mor_ty]. rewrite Nat.leb_refl, Nat.sub_diag, width. reflexivity.
Qed.

Lemma identity_at_new_entry d es e σ x :
  entry_size e = 1 -> mor_size e = 1 ->
  one_mor d (e :: es) (x :: σ) =
  one_comp d es e 0 (x :: σ) (one_mor d es σ) :: one_mor d es σ.
Proof. intros size width. cbn [one_mor]. now rewrite size, width. Qed.

Lemma morphism_context_new_entry d es e σ τ ones x y o :
  entry_size e = 1 -> mor_size e = 1 ->
  let k := total mor_size es in
  let P := Sg d (e :: es) in
  mor_ctx P (x :: σ) (y :: τ) (o :: ones) =
  mor_ty d (entries (wk_sg k P)) k
    (map (wk k) (x :: σ)) (map (wk k) (y :: τ)) (vs 0 k) (map (wk k) (o :: ones)) ::
    mor_ctx (Sg d es) σ τ ones.
Proof.
  intros size width k P.
  assert (count : sg_mor P = S k).
  { unfold P, k, sg_mor. cbn [entries total]. lia. }
  unfold mor_ctx. rewrite count, seq_S, rev_app_distr.
  cbn [rev app map Nat.add dir_of]. f_equal.
  apply map_ext_in. intros i member.
  apply in_rev, in_seq in member. destruct member as [_ lt].
  unfold P. rewrite !ConeSubstitution.wk_sg_as_sub, !substitute_entries_direction.
  cbn [entries]. rewrite substitute_entries_cons. cbn [map mor_ty].
  rewrite sub_entry_size, sub_entry_mor_size, size, width.
  assert (mor_weak : total mor_size (substitute_entries (fun j => var (i + j)) es) = total mor_size es)
    by exact (substituted_signature_mor_size (shift_variables i) (Sg First es)).
  rewrite mor_weak.
  change (i < total mor_size es) in lt.
  now rewrite (Logic.proj2 (Nat.leb_gt _ _) lt).
Qed.

Lemma weaken_relative_context Σ Γ F T :
  definitions_ok Σ -> derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (T ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx (shift_variables (length F)) T ++ F ++ Γ)).
Proof.
  intros checked target source.
  exact (derivable_renaming_aligned Σ checked _ source Γ (F ++ Γ) T
    (Nat.add (length F)) eq_refl (typed_renaming_weaken Σ Γ F target)).
Qed.

Local Lemma shift_arguments_as_weaken k s :
  sub_args (shift_variables k) s = map (wk k) s.
Proof. unfold sub_args, shift_variables. apply map_ext. intros t. symmetry. apply wk_as_sub. Qed.

Lemma weakened_morphism_identity_at_placement n d es k σ {m bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) ->
  scoped_ctx n (sg_ctx es) -> length σ = total entry_size es ->
  one_mor d (entries (wk_sg k (Sg d es))) (map (wk k) σ) =
  map (wk k) (one_mor d es σ).
Proof.
  intros placed scope context width. rewrite ConeSubstitution.wk_sg_as_sub, substitute_entries_direction.
  rewrite <- !shift_arguments_as_weaken.
  symmetry. apply (one_mor_checked_substitution n (shift_variables k) m d es σ (bz := bz)); try assumption.
  exact (placed_signature_cut_atoms_substitution _ d m [] [] bz es placed).
Qed.

Lemma weakened_morphism_context_at_placement n d es k σ τ {m bz} :
  all_entries m [] [] bz es -> scoped_sg n (Sg d es) ->
  scoped_ctx n (sg_ctx es) ->
  length σ = total entry_size es -> length τ = total entry_size es ->
  let P := Sg d es in let W := wk_sg k P in
  sub_ctx (shift_variables k) (mor_ctx P σ τ (one_mor d es σ)) =
  mor_ctx W (map (wk k) σ) (map (wk k) τ)
    (one_mor d (entries W) (map (wk k) σ)).
Proof.
  intros placed scope context widthσ widthτ P W.
  pose proof (mor_ctx_checked_substitution n (shift_variables k) m d es
    σ τ (one_mor d es σ) placed scope context widthσ widthτ (one_mor_length _ _ _)) as action.
  fold P in action. assert (weak : wk_sg k P = sub_sg (shift_variables k) P) by apply ConeSubstitution.wk_sg_as_sub.
  rewrite <- weak in action.
  rewrite !shift_arguments_as_weaken in action.
  unfold W. rewrite action. f_equal. symmetry.
  exact (weakened_morphism_identity_at_placement n d es k σ placed scope context widthσ).
Qed.

Definition instantiate_indexed_morphism_type := fun n d es k σ τ h ones =>
  instantiate_indexed_morphism_type_at_placement n d es k σ τ h ones (m := AnySignature) (bz := None).

Definition morphism_frame_instantiation := fun n d es σ τ =>
  morphism_frame_instantiation_at_placement n d es σ τ (m := AnySignature) (bz := None).

Definition morphism_frame_arguments := fun Σ Γ d es σ τ h =>
  morphism_frame_arguments_at_placement Σ Γ d es σ τ h (m := AnySignature) (bz := None).

Definition weakened_morphism_identity := fun n d es k σ =>
  weakened_morphism_identity_at_placement n d es k σ (m := AnySignature) (bz := None).

Definition weakened_morphism_context := fun n d es k σ τ =>
  weakened_morphism_context_at_placement n d es k σ τ (m := AnySignature) (bz := None).
