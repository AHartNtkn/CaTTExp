(* Thm 4, context formation. Contexts are stored with the latest entry first. *)
From CaTTExp.Kernel Require Import Rules.

(* The ordinary induction scheme does not descend into the list of premises. *)
Theorem derivable_induction Σ (P : judgment -> Prop) :
  (forall J ps, rule Σ J ps -> Forall (derivable Σ) ps -> Forall P ps -> P J) ->
  forall J, derivable Σ J -> P J.
Proof.
  intros closed. fix go 2. intros J proof.
  destruct proof as [J ps instance premises]. apply (closed J ps instance premises). clear instance.
  induction premises as [|premise ps derived remaining IH].
  - constructor.
  - constructor; [now apply go | exact IH].
Qed.

(* A relative argument list is typed in its source. A complete substitution
   also has a target context. Side conditions have no context judgment. *)
Definition judgment_contexts (J : judgment) : list (list ty) :=
  match J with
  | j_ctx Γ | j_ty Γ _ | j_tm Γ _ _ | j_args Γ _ _ => [Γ]
  | j_sub Γ _ Δ => [Γ; Δ]
  | j_side _ | j_natural _ _ _ _ => []
  end.

Local Definition contexts_formed Σ J : Prop :=
  forall Δ Γ, In (Δ ++ Γ) (judgment_contexts J) -> derivable Σ (j_ctx Γ).

Local Lemma premise_context Σ ps J :
  Forall (contexts_formed Σ) ps -> In J ps -> contexts_formed Σ J.
Proof. rewrite Forall_forall. auto. Qed.

(* Read the first premise without reducing the rest of the rule's row. *)
Local Lemma first_premise (row : option (list judgment * ty)) ps A J :
  row = Some (ps, A) -> option_map (fun '(qs, _) => hd_error qs) row = Some (Some J) -> In J ps.
Proof.
  intros -> head. destruct ps as [|premise ps]; [discriminate |].
  inversion head. now left.
Qed.

(* For each term rule a premise carries the source context, possibly under
   the extra entries of a signature or a contraction telescope. *)
Local Lemma term_rule_context Σ Γ t A ps :
  rule_tm Σ Γ t = Some (ps, A) ->
  exists Δ J, In J ps /\ In (Δ ++ Γ) (judgment_contexts J).
Proof.
  destruct t as [n|Θ C s|h s|E C p e|E C p|b g C x y t s s' l r|P i|P s i|Xs Ys Z bs p q r i|lf X Z Ws t i];
    cbn [rule_tm]; intros computed.
  - destruct (nth_error Γ n); inversion computed; subst. exists [], (j_ctx Γ). cbn; auto.
  - inversion computed; subst. exists [], (j_sub Γ s Θ). cbn; auto.
  - destruct (symbol Σ h) as [[Δ B]|]; inversion computed; subst.
    exists [], (j_sub Γ s Δ). cbn; auto.
  - destruct (contracts_to Γ (motive_tel E)) as [K|]; inversion computed; subst.
    exists (telescope K), (j_ty (telescope K ++ Γ) C). split; [apply in_or_app; right|]; now left.
  - destruct (contracts_to Γ (motive_tel E)) as [K|]; inversion computed; subst.
    exists (telescope K), (j_ty (telescope K ++ Γ) C). split; [apply in_or_app; right|]; now left.
  - destruct C; eexists [], (j_ty Γ _).
    all: split; [eapply first_premise; [exact computed | reflexivity] | now left].
  - destruct (i <? sg_size P); inversion computed; subst.
    exists (sg_ctx (entries P)), (j_ctx (sg_ctx (entries P) ++ Γ)). split; [right; now left | now left].
  - destruct (i <? sg_mor P); [|discriminate]. destruct (dir_of P); injection computed as <- <-;
      exists (sg_ctx (entries P)), (j_ctx (sg_ctx (entries P) ++ Γ)).
    all: split; [right; now left | now left].
  - destruct (i <? 4); [|discriminate]. eexists [], (j_ty Γ _).
    split; [eapply first_premise; [exact computed | reflexivity] | now left].
  - destruct (i <? 2); [|discriminate]. eexists [], (j_ty Γ _).
    split; [eapply first_premise; [exact computed | reflexivity] | now left].
Qed.

Local Lemma context_closure Σ J ps (R : rule Σ J ps) :
  Forall (derivable Σ) ps -> Forall (contexts_formed Σ) ps -> contexts_formed Σ J.
Proof.
  intros premises IH. destruct R as [|Γ A|Γ|Γ Xs Z|Γ k g A t u|Γ|Γ s Δ t A|Γ s Δ|Γ t A ps computed|s H|Γ P C fs H];
    intros prefix tail member; cbn [judgment_contexts] in member; try contradiction.
  - destruct member as [empty|[]]. symmetry in empty. apply app_eq_nil in empty as [_ ->].
    eapply derive; [apply r_empty | constructor].
  - destruct member as [eq|[]]. destruct prefix as [|B prefix].
    + cbn in eq. subst tail. exact (derive Σ _ _ (r_ext Σ Γ A) premises).
    + injection eq as _ reshape.
      apply (premise_context Σ _ (j_ty Γ A) IH) with (Δ := prefix).
      * now left.
      * now left.
  - apply (premise_context Σ _ (j_ctx Γ) IH) with (Δ := prefix); [now left | exact member].
  - apply (premise_context Σ _ (j_ctx Γ) IH) with (Δ := prefix); [now left | exact member].
  - apply (premise_context Σ _ (j_ty Γ A) IH) with (Δ := prefix); [now left | exact member].
  - apply (premise_context Σ _ (j_ctx Γ) IH) with (Δ := prefix); [now left | exact member].
  - apply (premise_context Σ _ (j_args Γ s Δ) IH) with (Δ := prefix); [now left | exact member].
  - destruct member as [source|[target|[]]].
    + apply (premise_context Σ _ (j_args Γ s Δ) IH) with (Δ := prefix); [right; now left | now left].
    + apply (premise_context Σ _ (j_ctx Δ) IH) with (Δ := prefix); now left.
  - destruct member as [eq|[]].
    apply rule_tm_iff in computed.
    destruct (term_rule_context Σ Γ t A ps computed) as (Δ & premise & listed & context).
    apply (premise_context Σ ps premise IH listed) with (Δ := Δ ++ prefix).
    now rewrite <- app_assoc, <- eq.
Qed.

Theorem derivable_context_suffix Σ J Δ Γ :
  derivable Σ J -> In (Δ ++ Γ) (judgment_contexts J) -> derivable Σ (j_ctx Γ).
Proof.
  intros derived. exact (derivable_induction Σ (contexts_formed Σ) (context_closure Σ) J derived Δ Γ).
Qed.

Corollary context_suffix Σ Δ Γ :
  derivable Σ (j_ctx (Δ ++ Γ)) -> derivable Σ (j_ctx Γ).
Proof. intros H. eapply (derivable_context_suffix Σ _ Δ); [exact H | now left]. Qed.

Corollary type_context Σ Γ A :
  derivable Σ (j_ty Γ A) -> derivable Σ (j_ctx Γ).
Proof. intros H. eapply (derivable_context_suffix Σ _ []); [exact H | now left]. Qed.

Lemma typed_cell_endpoints Σ Γ k g A t u :
  derivable Σ (j_ty Γ (cell k g A t u)) ->
  derivable Σ (j_tm Γ t A) /\ derivable Σ (j_tm Γ u A).
Proof.
  inversion 1 as [J ps row checked]; subst.
  inversion row; subst. pose proof (Forall_inv_tail checked) as endpoints.
  exact (conj (Forall_inv endpoints) (Forall_inv (Forall_inv_tail endpoints))).
Qed.

Corollary term_context Σ Γ t A :
  derivable Σ (j_tm Γ t A) -> derivable Σ (j_ctx Γ).
Proof. intros H. eapply (derivable_context_suffix Σ _ []); [exact H | now left]. Qed.

Corollary arguments_context Σ Γ s Δ :
  derivable Σ (j_args Γ s Δ) -> derivable Σ (j_ctx Γ).
Proof. intros H. eapply (derivable_context_suffix Σ _ []); [exact H | now left]. Qed.

Corollary substitution_contexts Σ Γ s Δ :
  derivable Σ (j_sub Γ s Δ) -> derivable Σ (j_ctx Γ) /\ derivable Σ (j_ctx Δ).
Proof.
  intros H. split; eapply (derivable_context_suffix Σ _ []); try exact H.
  - now left.
  - now right; left.
Qed.
