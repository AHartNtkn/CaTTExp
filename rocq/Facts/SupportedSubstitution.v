(* Substitution on a dependency-closed set of names in a formed context. *)
From CaTTExp.Kernel Require Import Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionNameSupport
  ConeSubstitution ContractionRank ContractionTypedSupport Presupposition SignatureContextSubstitution
  RenamingSyntax SourceSubstitution StructureSourceSubstitution SubstitutionInduction TypedRenaming TypingScope.

Record supported_substitution Σ Γ Δ W (f : nat -> tm) : Prop := {
  supported_source_formed : derivable Σ (j_ctx Γ);
  supported_target_formed : derivable Σ (j_ctx Δ);
  supported_in_domain : forall i, In i W -> i < length Γ;
  supported_dependencies : dependency_closed (original_dependencies Γ) W;
  supported_lookup : forall i, In i W ->
    derivable Σ (j_tm Δ (f i) (sub_ty f (tyat Γ i)))
}.

Arguments supported_source_formed {Σ Γ Δ W f} _.
Arguments supported_target_formed {Σ Γ Δ W f} _.
Arguments supported_in_domain {Σ Γ Δ W f} _ {i} _.
Arguments supported_dependencies {Σ Γ Δ W f} _ {x} _ {a} _.
Arguments supported_lookup {Σ Γ Δ W f} _ {i} _.

Lemma supported_substitution_ext Σ Γ Δ W f g :
  definitions_ok Σ -> supported_substitution Σ Γ Δ W f ->
  (forall i, In i W -> f i = g i) -> supported_substitution Σ Γ Δ W g.
Proof.
  intros checked [source target domain closed lookup] agree.
  constructor; try assumption.
  intros i used. rewrite <- (agree i used).
  rewrite <- (substitute_agree_on_ty_names (length Γ) (tyat Γ i) f g).
  - now apply lookup.
  - apply tyat_scoped. exact (checked_context_scope Σ checked Γ source).
  - intros j depends. exact (agree j (closed i used j depends)).
Qed.

Lemma supported_substitution_variable_row Σ Γ Δ W f i A ps :
  supported_substitution Σ Γ Δ W f -> In i W ->
  rule_tm Σ Γ (var i) = Some (ps, A) ->
  derivable Σ (j_tm Δ (sub f (var i)) (sub_ty f A)).
Proof.
  intros typed used row. cbn [rule_tm] in row.
  destruct (nth_error Γ i) as [B|] eqn:found; [|discriminate].
  injection row as _ <-.
  pose proof (supported_lookup typed used) as image.
  now unfold tyat in image; rewrite found in image.
Qed.

(* The new declarations are protected. The old names retain their support
   after all the new declarations have been crossed. *)
Fixpoint framed_support k W :=
  match k with
  | 0 => W
  | S k' => 0 :: map S (framed_support k' W)
  end.

Lemma framed_support_member k W i :
  In i (framed_support k W) <-> i < k \/ exists j, i = k + j /\ In j W.
Proof.
  revert i. induction k as [|k IH]; intro i.
  - cbn [framed_support]. split.
    + intros used. right. now exists i.
    + intros [impossible|(j & -> & used)]; [lia|exact used].
  - destruct i as [|i].
    + cbn [framed_support]. split; [intros _; left; lia|now left].
    + cbn [framed_support In].
      rewrite in_map_iff. split.
      * intros [impossible|(j & same & used)]; [discriminate|].
        injection same as same. subst j. apply IH in used.
        destruct used as [inside|(r & -> & used)].
        -- left. lia.
        -- right. now exists r.
      * intros [inside|(j & same & used)]; right.
        -- exists i. split; [reflexivity|]. apply IH. left. lia.
        -- exists i. split; [reflexivity|]. apply IH. right. exists j. split; [lia|exact used].
Qed.

Lemma ambient_type_names_to_frame (Γ F : list ty) A W :
  List.incl (ambient_type_names (length Γ) (length F) A) W ->
  List.incl (ty_names (length (F ++ Γ)) A) (framed_support (length F) W).
Proof.
  intros included i used. apply framed_support_member.
  destruct (Nat.lt_ge_cases i (length F)) as [protected|ambient]; [now left|].
  right. exists (i - length F). split; [lia|]. apply included.
  apply ambient_type_name_membership.
  replace (length F + (i - length F)) with i by lia. now rewrite <- length_app.
Qed.

Lemma supported_substitution_extend Σ Γ Δ W f A :
  definitions_ok Σ -> typed_term_weakening Σ ->
  supported_substitution Σ Γ Δ W f ->
  List.incl (ty_names (length Γ) A) W ->
  derivable Σ (j_ctx (A :: Γ)) ->
  derivable Σ (j_ctx (sub_ty f A :: Δ)) ->
  supported_substitution Σ (A :: Γ) (sub_ty f A :: Δ) (framed_support 1 W) (up_sub 1 f).
Proof.
  intros checked weaken typed supported source target.
  constructor; [exact source|exact target| | |].
  - intros [|i] used; cbn [length]; [lia|].
    apply framed_support_member in used as [inside|(j & same & used)]; [lia|].
    assert (i = j) by lia. subst j.
    pose proof (supported_in_domain typed used). lia.
  - intros [|i] used d depends; cbn [framed_support].
    + assert (scope : scoped_ty (length Γ) A).
      { exact (Logic.proj2 (checked_type_scope Σ checked _ _ (TypedRenaming.context_head Σ Γ A source))). }
      change (In d (ty_names (1 + length Γ) (wk_ty 1 A))) in depends.
      apply (Logic.proj1 (ContractionTypedSupport.weakened_type_names _ _ _ _ scope)) in depends.
      right. apply in_map_iff in depends as (j & <- & name). apply in_map, supported, name.
    + apply framed_support_member in used as [inside|(j & same & used)]; [lia|].
      assert (i = j) by lia. subst j.
      change (In d (ty_names (1 + length Γ) (tyat (A :: Γ) (1 + i)))) in depends.
      rewrite type_at_suffix in depends. cbn [skipn] in depends.
      assert (scope : scoped_ty (length Γ) (tyat Γ i)).
      { apply tyat_scoped. exact (checked_context_scope Σ checked Γ (supported_source_formed typed)). }
      apply (Logic.proj1 (ContractionTypedSupport.weakened_type_names _ _ _ _ scope)) in depends.
      right. apply in_map_iff in depends as (j & <- & name). apply in_map.
      exact (supported_dependencies typed used name).
  - intros [|i] used.
    + change (derivable Σ (j_tm (sub_ty f A :: Δ) (var 0) (sub_ty (up_sub 1 f) (wk_ty 1 A)))).
      rewrite subst_wk_ty.
      exact (variable_derivable Σ (sub_ty f A :: Δ) 0 (sub_ty f A) target eq_refl).
    + apply framed_support_member in used as [inside|(j & same & used)]; [lia|].
      assert (i = j) by lia. subst j.
      change (derivable Σ (j_tm (sub_ty f A :: Δ) (up_sub 1 f (1 + i))
        (sub_ty (up_sub 1 f) (tyat (A :: Γ) (1 + i))))).
      rewrite up_sub_shift, type_at_suffix, subst_wk_ty.
      exact (weaken Δ [sub_ty f A] _ _ target (supported_lookup typed used)).
Qed.

Theorem supported_substitution_prefix Σ Γ Δ W f F :
  definitions_ok Σ -> typed_term_weakening Σ ->
  supported_substitution Σ Γ Δ W f ->
  List.incl (ambient_context_names (length Γ) F) W ->
  derivable Σ (j_ctx (F ++ Γ)) ->
  derivable Σ (j_ctx (sub_ctx f F ++ Δ)) ->
  supported_substitution Σ (F ++ Γ) (sub_ctx f F ++ Δ)
    (framed_support (length F) W) (up_sub (length F) f).
Proof.
  intros checked weaken typed. induction F as [|A F IH]; intros included source target.
  - eapply supported_substitution_ext; [exact checked|exact typed|].
    intros i _. symmetry. apply SignatureContextSubstitution.up_sub_zero.
  - cbn [sub_ctx length app] in source, target |- *.
    eapply supported_substitution_ext with (f := up_sub 1 (up_sub (length F) f)).
    + exact checked.
    + change (framed_support (S (length F)) W) with (framed_support 1 (framed_support (length F) W)).
      apply supported_substitution_extend; [exact checked|exact weaken| | |exact source|exact target].
      * apply IH.
        -- intros x used. apply included. apply in_or_app. now right.
        -- exact (context_suffix Σ [_] _ source).
        -- exact (context_suffix Σ [_] _ target).
      * apply ambient_type_names_to_frame. intros x used. apply included. apply in_or_app. now left.
    + intros i _. apply up_sub_nested.
Qed.
