(* Opaque expansion preserves the pasting tree and the contracted survivor list. *)
From CaTTExp.Kernel Require Import PastingRules Rules Unfolding.
From CaTTExp.Facts Require Import ContractionIdentity SourceSubstitution UnfoldingHom UnfoldingRules
  UnfoldingSubstitution.
From CaTTExp.FreeStructure Require Import PlanarPieces.

(* Context contraction commutes with opaque expansion, including the map from
   the original names to terms in the surviving names. *)

Section ContextContraction.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Ctx := (unfold_ctx h b).

Definition unfolded_state (st st' : state) : Prop :=
  rest st' = rest st /\ forall i, U (kappa st i) = kappa st' i.

Lemma unfold_tyat D i : tyat (Ctx D) i = T (tyat D i).
Proof.
  unfold tyat, unfold_ctx. rewrite nth_error_map.
  destruct (nth_error D i); [symmetry; apply unfold_wk_ty|reflexivity].
Qed.

Lemma unfold_now D st st' :
  unfolded_state st st' -> forall i, now (Ctx D) st' i = T (now D st i).
Proof.
  intros [_ actions] i. unfold now. rewrite unfold_tyat.
  symmetry. now apply (Logic.proj1 (unfold_substitution h b)).
Qed.

Local Lemma unfold_is_eq A : is_eq (T A) <-> is_eq A.
Proof. now destruct A. Qed.

Local Lemma unfold_contraction_dimension A : contraction_dimension (T A) = contraction_dimension A.
Proof. induction A; cbn [contraction_dimension unfold_ty]; auto. Qed.

Local Lemma unfold_misses i t : misses i t -> misses i (U t).
Proof. intros [unskipped <-]. exists (U unskipped). now rewrite unfold_ren_tm. Qed.

Lemma unfold_contraction_step D st next st' :
  not_var b -> unfolded_state st st' -> step D st next ->
  exists next', step (Ctx D) st' next' /\ unfolded_state next next'.
Proof.
  intros nonvariable related moved.
  destruct moved as [st c y u g B l r at_c at_y cell_type ends missing maximum later].
  destruct related as [remaining actions].
  pose proof (unfold_now D st st' (conj remaining actions)) as current.
  set (remove := fun n => if n =? y then U u else if n =? c then refl_at g (T B) (U u) else var n).
  exists (State (fun x => sub remove (kappa st' x)) (without c y (rest st'))).
  split.
  - apply (step_at _ _ c y (U u) g (T B) (U l) (U r)).
    + now rewrite remaining.
    + now rewrite remaining.
    + now rewrite current, cell_type.
    + destruct ends as [[-> ->] | [-> ->]]; [left|right]; now split.
    + now apply unfold_misses.
    + intros j in_rest eq_j. rewrite remaining in in_rest.
      rewrite !current, !unfold_contraction_dimension.
      apply maximum; [exact in_rest|].
      rewrite current in eq_j. exact (Logic.proj1 (unfold_is_eq _) eq_j).
    + intros z var_end. apply later. exact (Logic.proj1 (unfold_var_iff h b u z nonvariable) var_end).
  - split; [cbn [rest]; now rewrite remaining|].
    intros i. cbn [kappa]. rewrite unfold_sub_tm, actions.
    apply SourceSubstitution.sub_agree. intro n.
    unfold remove. destruct (n =? y), (n =? c); try reflexivity.
    apply unfold_refl_at.
Qed.

Lemma unfold_contraction_steps D st last st' :
  not_var b -> unfolded_state st st' -> steps D st last ->
  exists last', steps (Ctx D) st' last' /\ unfolded_state last last'.
Proof.
  intros nonvariable related reduction. revert st' related.
  induction reduction as [st|st next last head tail IH]; intros st' related.
  - exists st'. now split; [constructor|].
  - destruct (unfold_contraction_step D st next st' nonvariable related head)
      as [next' [step' related']].
    destruct (IH next' related') as [last' [tail' related'']].
    exists last'. split; [eapply steps_one; eassumption|exact related''].
Qed.

Lemma unfold_contracts D st :
  not_var b -> contracts D st ->
  exists st', contracts (Ctx D) st' /\ unfolded_state st st'.
Proof.
  intros nonvariable [source irreducible].
  set (names := seq 0 (length D)).
  destruct (unfold_contraction_steps D (State var names) st (State var names)
    nonvariable (conj eq_refl (fun i => eq_refl)) source) as [st' [target related]].
  exists st'. split; [|exact related]. split.
  - change (steps (Ctx D) (State var (seq 0 (length (map T D)))) st').
    now rewrite length_map.
  - intros i stays. rewrite (Logic.proj1 related) in stays.
    rewrite (unfold_now D st st' related). intro eq_i.
    exact (irreducible i stays (Logic.proj1 (unfold_is_eq _) eq_i)).
Qed.
End ContextContraction.

(* Opaque expansion preserves the pasting tree and the contracted survivor list. *)

Section Pasting.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation Ctx := (unfold_ctx h b).

Local Lemma unfold_globular D D' g :
  (forall x, D' x = T (D x)) ->
  forall A P, globular D g A P -> globular D' g (T A) P.
Proof.
  intros same. refine (Logic.proj1 (globular_mutual_induction D g
    (fun A P _ => globular D' g (T A) P)
    (fun A x Ps _ => globulars D' g (T A) x Ps) _ _ _)).
  - intros A x Ps type _ typed. constructor; [now rewrite same, type|exact typed].
  - intros. constructor.
  - intros A x P y Ps _ head type _ tail. constructor; [exact head|now rewrite same, type|exact tail].
Qed.

Lemma unfold_pasting_lookup D D' xs :
  (forall x, D' x = T (D x)) -> pasting D xs -> pasting D' xs.
Proof.
  intros same (tree & typed & names). exists tree. split; [|exact names]. clear names.
  induction tree as [X|P g Y children IH] using nested_tree_ind.
  - inversion typed as [? type|]; subst. constructor. now rewrite same, type.
  - inversion typed as [|? ? ? ? type gap local branches]; subst.
    constructor; [now rewrite same, type|exact gap| |].
    + pose proof (unfold_globular D D' g same _ _ local) as unfolded.
      change (globular D' g
        (maps (map U (map (fun child => var (root child)) children)) (var Y)) P) in unfolded.
      now rewrite map_map in unfolded.
    + rewrite Forall_forall in IH, branches |- *.
      intros child inside. exact (IH child inside (branches child inside)).
Qed.

Theorem unfold_context_contraction D st :
  not_var b -> ct D st ->
  exists st', ct (Ctx D) st' /\ unfolded_state h b st st'.
Proof.
  intros nonvariable [contracts_ pastes].
  destruct (unfold_contracts h b D st nonvariable contracts_) as [st' [target same]].
  exists st'. split; [|exact same].
  split; [exact target|].
  rewrite (Logic.proj1 same).
  eapply unfold_pasting_lookup; [exact (unfold_now h b D st st' same)|exact pastes].
Qed.

Lemma unfold_named_pasting D D' order :
  (forall x, D' x = T (D x)) -> named_ps D order -> named_ps D' order.
Proof.
  intros same [x typed]. exists x.
  assert (type_action : forall A i j g,
    T (attached_type g A i j) = attached_type g (T A) i j)
    by (now destruct A).
  assert (gap_action : forall A g, active_gap (T A) g = active_gap A g)
    by (now destruct A).
  change (named_dangling D' order x (T star) None).
  induction typed as [x type|prefix x A y f g typed IH gap type_y type_f fresh_y fresh_f
      |items f A x y g typed IH].
  - constructor. now rewrite same, type.
  - rewrite type_action. apply named_pse; try assumption.
    + now rewrite gap_action.
    + now rewrite same, type_y.
    + now rewrite same, type_f, type_action.
  - rewrite <- (gap_action A g).
    apply (named_psd D' items f (T A) x y g).
    now rewrite <- type_action.
Qed.
End Pasting.
