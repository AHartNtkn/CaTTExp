(* A carrier used as a recorded input selects its typed morphism component. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import LiftCarrierFormation MorphismSourceWeakening OrdinaryMorphismFormation
  RuleWidths SourceMap SourceSubstitution Substitution SubstitutionJudgment.
Import ListNotations.

Local Lemma total_app (size : entry -> nat) left right :
  total size (left ++ right) = total size left + total size right.
Proof. induction left; cbn [app total]; lia. Qed.

Local Lemma total_reverse (size : entry -> nat) xs :
  total size (rev xs) = total size xs.
Proof. induction xs; cbn [rev total]; [reflexivity|]. rewrite total_app, IHxs. cbn [total]. lia. Qed.

Local Lemma carrier_component_index later earlier :
  source_comp_index (later ++ carrier :: earlier) (var (total entry_size later)) =
  Some (total mor_size later).
Proof.
  cbn [source_comp_index]. unfold comp_index, locate.
  replace (total entry_size later) with (total entry_size later + 0) by lia.
  rewrite locate_after_prefix by (cbn [entry_size]; lia).
  now rewrite app_nil_r, total_reverse.
Qed.

Local Lemma weakened_carrier_type k d later earlier σ τ h ones :
  mor_ty d (entries (wk_sg k (Sg d (later ++ carrier :: earlier))))
    (total mor_size earlier) σ τ h ones =
  maps [nth (total entry_size later) σ (var 0)] (nth (total entry_size later) τ (var 0)).
Proof.
  revert σ τ ones. induction later as [|e later IH]; intros σ τ ones.
  - change (mor_ty d (carrier :: entries (wk_sg k (Sg d earlier))) (total mor_size earlier) σ τ h ones = maps [nth 0 σ (var 0)] (nth 0 τ (var 0))).
    cbn [mor_ty]. rewrite weakened_signature_mor_size, Nat.leb_refl. reflexivity.
  - set (tail := later ++ carrier :: earlier).
    set (e' := tr_entry (nat -> nat) (fun f i => var (f i)) up_ren
      (up_ren (total entry_size tail) (Nat.add k)) e).
    change (mor_ty d (e' :: entries (wk_sg k (Sg d tail))) (total mor_size earlier) σ τ h ones =
      maps [nth (entry_size e + total entry_size later) σ (var 0)]
        (nth (entry_size e + total entry_size later) τ (var 0))).
    cbn [mor_ty]. rewrite weakened_signature_mor_size.
    assert (before : (total mor_size tail <=? total mor_size earlier) = false).
    { apply Nat.leb_gt. unfold tail. rewrite total_app. cbn [total mor_size]. lia. }
    rewrite before, IH, !nth_skipn. unfold e'. now rewrite entry_size_tr.
Qed.

Local Lemma nth_error_reversed_sequence j n i : n = j + S i ->
  nth_error (rev (seq 0 n)) j = Some i.
Proof.
  intros ->. assert (inside : j < length (rev (seq 0 (j + S i)))) by (rewrite length_rev, length_seq; lia).
  apply nth_error_nth' with (d := 0) in inside.
  rewrite rev_nth, length_seq, seq_nth in inside by (rewrite ?length_seq; lia).
  replace (0 + (j + S i - S j)) with i in inside by lia.
  exact inside.
Qed.

Local Lemma mor_ctx_carrier_binding d later earlier σ τ ones :
  let es := later ++ carrier :: earlier in
  let k := total mor_size earlier in
  let j := total entry_size later in
  nth_error (mor_ctx (Sg d es) σ τ ones) (total mor_size later) =
  Some (maps [nth j (map (wk k) σ) (var 0)] (nth j (map (wk k) τ) (var 0))).
Proof.
  intros es k j. unfold mor_ctx. rewrite nth_error_map.
  rewrite (nth_error_reversed_sequence _ _ k).
  - cbn [option_map dir_of]. unfold es, k, j. now rewrite weakened_carrier_type.
  - unfold sg_mor, es, k. cbn [entries]. rewrite total_app. reflexivity.
Qed.

Local Lemma instantiate_weakened k args t : length args = k -> sub (at_ args) (wk k t) = t.
Proof.
  intro width. rewrite substitute_weakened_morphism_term. apply sub_tm_identity.
  intro i. now apply morphism_arguments_lookup_ambient.
Qed.

Theorem carrier_object_source_map_typed Σ Γ d later earlier σ τ h :
  let es := later ++ carrier :: earlier in
  let j := total entry_size later in
  derivable Σ (j_args Γ σ (sg_ctx es)) ->
  derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  let result := object_source_map d es σ τ h (var j) in
  fst result = [nth j σ (var 0)] /\
  derivable Σ (j_tm Γ (snd result) (maps [nth j σ (var 0)] (nth j τ (var 0)))).
Proof.
  intros es j src tgt morph result.
  assert (bound : j < total entry_size es).
  { unfold j, es. rewrite total_app. cbn [total entry_size]. lia. }
  assert (width_σ : length σ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  assert (width_τ : length τ = total entry_size es) by (rewrite <- sg_ctx_length; now apply (arguments_length Σ Γ)).
  unfold result, object_source_map. cbv beta zeta. unfold es, j. rewrite carrier_component_index.
  cbn [fst snd]. fold j. split.
  - f_equal. change (at_ σ j = nth j σ (var 0)). unfold at_. apply nth_indep. lia.
  - set (b := total mor_size later).
    set (k := total mor_size earlier).
    fold b es.
    pose proof (typed_argument_at Σ Γ _ _ _ _
      morph (mor_ctx_carrier_binding d later earlier σ τ (one_mor d es σ))) as typed.
    assert (width_h : length h = b + S k).
    { rewrite (arguments_length _ _ _ _ morph), mor_ctx_length.
      unfold b, k, sg_mor, es. cbn [entries]. rewrite total_app. reflexivity. }
    assert (prefix : length (skipn (S b) h) = k) by (rewrite length_skipn, width_h; lia).
    assert (image : forall s, j < length s ->
      nth j (map (wk k) s) (var 0) = wk k (nth j s (var 0))).
    { intros s inside. rewrite (@nth_indep tm _ j (var 0) (wk k (var 0))) by now rewrite length_map.
      now rewrite map_nth. }
    unfold b, k, j in *. rewrite !image in typed by lia.
    change (derivable Σ (j_tm Γ (nth (total mor_size later) h (var 0))
      (maps [sub (at_ (skipn (S (total mor_size later)) h)) (wk (total mor_size earlier) (nth (total entry_size later) σ (var 0)))]
        (sub (at_ (skipn (S (total mor_size later)) h)) (wk (total mor_size earlier) (nth (total entry_size later) τ (var 0))))))) in typed.
    now rewrite !instantiate_weakened in typed.
Qed.

Corollary carrier_source_at_recorded_prefix Σ Γ self d subsequent later earlier σ τ h ones :
  let es := later ++ carrier :: earlier in
  let j := total entry_size later in
  let s := skipn (total entry_size subsequent) σ in
  let t := skipn (total entry_size subsequent) τ in
  let k := skipn (total mor_size subsequent) h in
  derivable Σ (j_args Γ s (sg_ctx es)) ->
  derivable Σ (j_args Γ t (sg_ctx es)) ->
  derivable Σ (j_args Γ k (mor_ctx (Sg d es) s t (one_mor d es s))) ->
  exists f,
    source_map self d (subsequent ++ es) σ τ h ones
      (of_ty (wk (total entry_size subsequent) (var j)) (Some (length es))) =
    Some ([nth j s (var 0)], f) /\
    derivable Σ (j_tm Γ f (maps [nth j s (var 0)] (nth j t (var 0)))).
Proof.
  intros es j s t k source target morphism.
  pose proof (carrier_object_source_map_typed Σ Γ d later earlier s t k source target morphism) as formed.
  change (fst (object_source_map d es s t k (var j)) = [nth j s (var 0)] /\
    derivable Σ (j_tm Γ (snd (object_source_map d es s t k (var j)))
      (maps [nth j s (var 0)] (nth j t (var 0))))) in formed.
  cbn [source_map]. rewrite length_app.
  replace (length subsequent + length es - length es) with (length subsequent) by lia.
  rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
  cbn [firstn skipn app]. rewrite app_nil_r, unwk_wk. fold s t k.
  destruct (object_source_map d es s t k (var j)) as [inputs f] eqn:result.
  cbn [fst snd] in formed. destruct formed as [-> typed]. now exists f.
Qed.
