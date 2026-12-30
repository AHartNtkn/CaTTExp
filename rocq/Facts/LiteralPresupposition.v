(* The literal syntax traversal embeds into the typed display traversal. *)
From CaTTExp.Kernel Require Import Displays Judgments LiteralOccurrences.
From CaTTExp.Facts Require Import DisplayedPresupposition SubstitutionJudgment.

Local Lemma pair_fields Γ bs :
  literal_pairs Γ bs = map (show_tm Γ) (flat_map (fun ab => [fst ab; snd ab]) bs).
Proof. unfold literal_pairs. induction bs as [|[a b] bs IH]; [reflexivity|]. cbn. now rewrite IH. Qed.

Local Lemma value_fields Γ w : literal_value_fields Γ w = value_displays Γ w.
Proof.
  revert w. fix IH 1. intros [X t N [v s ts|w]|N [v s ts|w]|Z P];
    cbn [literal_value_fields literal_family_fields value_displays family_displays app];
    now rewrite ?IH.
Qed.

Local Lemma entry_fields Γ es e :
  literal_entry_fields (sg_ctx es ++ Γ) e = signature_entry_displays Γ es e.
Proof.
  destruct e; cbn [literal_entry_fields signature_entry_displays];
    now rewrite ?value_fields, ?pair_fields.
Qed.

Local Lemma signature_fields Γ es :
  List.incl (literal_signature_fields Γ es) (signature_displays Γ es).
Proof.
  induction es as [|e es IH]; [now intros x []|].
  cbn [literal_signature_fields signature_displays]. rewrite entry_fields.
  intros x member. apply in_app_iff in member as [head|tail].
  - apply in_or_app. now left.
  - apply in_or_app. right. apply in_or_app. right. now apply IH.
Qed.

Local Lemma motive_value_fields Γ F :
  literal_motive_value_fields Γ F = motive_value_displays Γ F.
Proof. destruct F; cbn [literal_motive_value_fields motive_value_displays]; now rewrite value_fields. Qed.

Local Lemma natural_fields Γ D : literal_natural_fields Γ D = natural_data_displays Γ D.
Proof. destruct D; cbn [literal_natural_fields natural_data_displays literal_terms]; now rewrite ?motive_value_fields. Qed.

Local Lemma arrow_fields Γ Xs Ys A bs p q r :
  List.incl (literal_arrow_fields Γ Xs Ys A bs p q r) (arrow_displays Γ Xs Ys A bs p q r).
Proof.
  unfold List.incl, literal_arrow_fields, arrow_displays, literal_terms.
  rewrite pair_fields, !map_app. cbn [app map].
  intros x member. repeat first [progress cbn [In] in * | progress rewrite in_app_iff in *]. tauto.
Qed.

Local Lemma residual_fields Γ A C Ws t :
  List.incl (literal_residual_fields Γ A C Ws t) (residual_displays Γ A C Ws t).
Proof.
  unfold List.incl, literal_residual_fields, residual_displays, literal_terms.
  cbn [app map]. intros x member. cbn [In] in *. rewrite in_app_iff in member. cbn [In] in member. tauto.
Qed.

Local Lemma reaches_child Σ x y :
  In y (display_children Σ x) -> displayed_part Σ x y.
Proof. intro child. eapply displayed_below; [exact child|constructor]. Qed.

Local Lemma argument_parts Σ Γ s D :
  length s = length D ->
  forall x, In x (literal_terms Γ s) -> displayed_part Σ (show_args Γ s D) x.
Proof.
  revert D. induction s as [|t s IH]; intros [|A D] width x member; cbn in width;
    try discriminate; [contradiction|].
  cbn [literal_terms map In] in member. destruct member as [<-|member].
  - apply reaches_child. now left.
  - eapply displayed_below with (y := show_args Γ s D); [now right; right; left|].
    apply IH, member. now injection width.
Qed.

Local Lemma argument_children Σ parent Γ s D :
  definitions_ok Σ -> display_derivable Σ parent ->
  In (show_args Γ s D) (display_children Σ parent) ->
  forall x, In x (literal_terms Γ s) -> displayed_part Σ parent x.
Proof.
  intros registry typed child x member.
  pose proof (display_children_formed _ _ registry typed) as children.
  rewrite Forall_forall in children. specialize (children _ child).
  eapply displayed_below; [exact child|].
  eapply argument_parts; [exact (arguments_length _ _ _ _ children)|exact member].
Qed.

Local Lemma substitution_parts Σ Γ s D :
  definitions_ok Σ -> display_derivable Σ (show_sub Γ s D) ->
  forall x, In x (show_ctx D :: literal_terms Γ s) ->
    displayed_part Σ (show_sub Γ s D) x.
Proof.
  intros registry typed x [<-|member].
  - apply reaches_child. now left.
  - eapply argument_children; [exact registry|exact typed|now right; left|exact member].
Qed.

Local Lemma substitution_children Σ parent Γ s D :
  definitions_ok Σ -> display_derivable Σ parent ->
  In (show_sub Γ s D) (display_children Σ parent) ->
  forall x, In x (show_ctx D :: literal_terms Γ s) -> displayed_part Σ parent x.
Proof.
  intros registry typed child x member.
  pose proof (display_children_formed _ _ registry typed) as children.
  rewrite Forall_forall in children. specialize (children _ child).
  eapply displayed_below; [exact child|].
  exact (substitution_parts _ _ _ _ registry children _ member).
Qed.

Local Lemma lift_or_morphism_fields Σ Γ E P s partial :
  definitions_ok Σ -> display_derivable Σ (show_tel Γ E) ->
  telescope_displays Γ E = [show_sg Γ P partial; show_args Γ s (sg_ctx (entries P))] ->
  forall x, In x (show_sg Γ P partial :: literal_terms Γ s) -> displayed_part Σ (show_tel Γ E) x.
Proof.
  intros registry typed row x member.
  assert (child : forall y, In y [show_sg Γ P partial; show_args Γ s (sg_ctx (entries P))] ->
    In y (display_children Σ (show_tel Γ E))).
  { intros y found. cbn [display_children]. rewrite row. now apply in_or_app; left. }
  destruct member as [<-|member].
  - apply reaches_child, child. now left.
  - eapply argument_children; [exact registry|exact typed|apply child; now right; left|exact member].
Qed.

Local Lemma contraction_fields Σ Γ parent M C p args :
  definitions_ok Σ -> display_derivable Σ parent ->
  display_children Σ parent = contraction_displays Γ M C p args ->
  (forall s, args = Some s -> exists K, contracts_to Γ (motive_tel M) = Some K) ->
  forall x, In x (literal_contraction_fields Γ M C p (match args with Some s => s | None => [] end)) ->
    displayed_part Σ parent x.
Proof.
  intros registry typed selected computed x.
  unfold literal_contraction_fields. cbn [app In]. rewrite in_app_iff.
  intros [<-|[<-|[argument|motive]]].
  - apply reaches_child. rewrite selected. now left.
  - apply reaches_child. rewrite selected. now right; left.
  - destruct args as [s|]; [|contradiction].
    destruct (computed s eq_refl) as [K row].
    eapply argument_children with (D := telescope K); [exact registry|exact typed| |exact argument].
    rewrite selected. unfold contraction_displays. rewrite row.
    right; right; right. apply in_or_app. right. now left.
  - apply reaches_child. rewrite selected. unfold contraction_displays.
    destruct (contracts_to Γ (motive_tel M)) as [K|]; [|contradiction].
    right; right. destruct M; cbn [app In] in *; tauto.
Qed.

Local Lemma term_literal_fields Σ Γ t :
  definitions_ok Σ -> display_derivable Σ (show_tm Γ t) ->
  forall x, In x (literal_term_fields Γ t) -> displayed_part Σ (show_tm Γ t) x.
Proof.
  intros registry typed x.
  destruct t as [i|D A s|h s|M C p s|M C p|b g A a u t s s' l r|P i|P s i|Xs Ys A bs p q r i|lf A C Ws t i];
    cbn [literal_term_fields].
  - contradiction.
  - intros [<-|[<-|member]].
    + eapply substitution_children; [exact registry|exact typed|now right; left|now left].
    + apply reaches_child. now left.
    + eapply substitution_children; [exact registry|exact typed|now right; left|now right].
  - intro member. destruct (symbol Σ h) as [[D A]|] eqn:lookup.
    + eapply substitution_children with (D := D) (s := s); [exact registry|exact typed| |right; exact member].
      cbn [display_children term_displays]. rewrite lookup. now left.
    + destruct typed as [A typed]. apply term_derivation_iff in typed as (ps & row & _).
      cbn [rule_tm] in row. now rewrite lookup in row.
  - apply contraction_fields with (args := Some s); try assumption; [reflexivity|].
    intros _ _. destruct typed as [A typed]. apply term_derivation_iff in typed as (ps & row & _).
    cbn [rule_tm] in row. destruct (contracts_to Γ (motive_tel M)); [now eexists|discriminate].
  - apply contraction_fields with (args := None); try assumption; [reflexivity|discriminate].
  - intro member. apply reaches_child. exact member.
  - intro member. apply reaches_child. exact member.
  - intros [<-|member].
    + apply reaches_child. now left.
    + eapply argument_children with (D := sg_ctx (entries P)); [exact registry|exact typed|now right; left|exact member].
  - intro member. apply reaches_child. now apply arrow_fields.
  - intro member. apply reaches_child. now apply residual_fields.
Qed.

Local Lemma literal_children_reached Σ x y :
  definitions_ok Σ -> display_derivable Σ x -> In y (literal_children x) -> displayed_part Σ x y.
Proof.
  intros registry typed member.
  destruct x as [[|A Γ]|Γ [|Xs Z|k g A t u]|Γ t|Γ s D|Γ s D|Γ E|Γ P partial|Γ P C D].
  all: try solve [apply reaches_child; exact member].
  - exact (term_literal_fields _ _ _ registry typed _ member).
  - apply argument_parts with (Γ := Γ) (D := D) (s := s); [exact (arguments_length _ _ _ _ typed)|exact member].
  - exact (substitution_parts _ _ _ _ registry typed _ member).
  - destruct E as [lf g A u|P s|P s|Xs Ys A bs p q r|lf A C Ws t].
    + apply reaches_child. apply in_or_app. now left.
    + exact (lift_or_morphism_fields _ _ _ _ _ _ registry typed eq_refl _ member).
    + exact (lift_or_morphism_fields _ _ _ _ _ _ registry typed eq_refl _ member).
    + apply reaches_child. apply in_or_app. left. now apply arrow_fields.
    + apply reaches_child. apply in_or_app. left. now apply residual_fields.
  - apply reaches_child. apply in_or_app. right. now apply signature_fields.
  - apply reaches_child. apply in_or_app. right. now rewrite <- natural_fields.
Qed.

Local Lemma displayed_part_trans Σ x y z :
  displayed_part Σ x y -> displayed_part Σ y z -> displayed_part Σ x z.
Proof.
  intro prefix. induction prefix as [x|x v y child tail IH]; intro suffix.
  - exact suffix.
  - eapply displayed_below; [exact child|now apply IH].
Qed.

Theorem literal_part_reached Σ x y :
  definitions_ok Σ -> display_derivable Σ x -> literal_part x y -> displayed_part Σ x y.
Proof.
  intros registry typed parts. revert typed.
  induction parts as [x|x z y child suffix IH]; intro typed; [constructor|].
  pose proof (literal_children_reached _ _ _ registry typed child) as reached.
  eapply displayed_part_trans; [exact reached|].
  apply IH. exact (displayed_part_formed _ _ _ registry typed reached).
Qed.

Theorem literal_part_formed Σ x y :
  definitions_ok Σ -> display_derivable Σ x -> literal_part x y -> display_derivable Σ y.
Proof.
  intros registry typed parts.
  exact (displayed_part_formed _ _ _ registry typed (literal_part_reached _ _ _ registry typed parts)).
Qed.

Theorem term_literal_part_formed Σ Γ t A x :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) ->
  literal_part (show_tm Γ t) x -> display_derivable Σ x.
Proof.
  intros registry typed occurrence.
  exact (literal_part_formed Σ (show_tm Γ t) x registry (ex_intro _ A typed) occurrence).
Qed.
