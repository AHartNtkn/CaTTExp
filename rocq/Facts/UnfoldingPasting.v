(* Opaque expansion preserves the pasting tree and the contracted survivor list. *)
From CaTTExp.Kernel Require Import PastingRules Rules Unfolding.
From CaTTExp.Facts Require Import ContractionIdentity UnfoldingContraction.
From CaTTExp.FreeStructure Require Import PlanarPieces.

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
