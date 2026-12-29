(* The induction motive for ambient renaming under relative context prefixes. *)
From CaTTExp.Kernel Require Import Renaming.
From CaTTExp.Facts Require Import NamedTermSubstitution PlacesAmbientNaturality TypedRenaming.

Local Lemma substitute_directed f A : directed (sub_ty f A) <-> directed A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [sub_ty tr_ty directed]; [reflexivity|reflexivity|].
  now rewrite IH.
Qed.

Lemma substitute_gap f k g A : side_holds (s_gap k g A) ->
  side_holds (s_gap k g (sub_ty f A)).
Proof.
  cbn [side_holds]. rewrite substitute_directed.
  now destruct A; cbn [sub_ty tr_ty]; try rewrite length_map.
Qed.

Lemma rename_gap ρ k g A : side_holds (s_gap k g A) ->
  side_holds (s_gap k g (ren_ty ρ A)).
Proof. rewrite ren_ty_as_sub. apply substitute_gap. Qed.

Definition rename_under Σ Ω (P : list ty -> (nat -> nat) -> Prop) : Prop :=
  forall Γ Δ E ρ, Ω = E ++ Γ -> typed_renaming Σ Γ Δ ρ ->
    P (ren_prefix ρ E ++ Δ) (up_ren (length E) ρ).

Definition renaming_preserves_at Σ J : Prop :=
  match J with
  | j_ctx Ω =>
      rename_under Σ Ω (fun target _ => derivable Σ (j_ctx target))
  | j_ty Ω A =>
      rename_under Σ Ω (fun target ρ => derivable Σ (j_ty target (ren_ty ρ A)))
  | j_tm Ω t A =>
      rename_under Σ Ω (fun target ρ => derivable Σ (j_tm target (ren ρ t) (ren_ty ρ A)))
  (* Arguments are relative to the ambient context. The arity of a complete
     substitution is a context in its own right. *)
  | j_args Ω s T =>
      rename_under Σ Ω (fun target ρ => derivable Σ (j_args target (ren_args ρ s) (ren_prefix ρ T)))
  | j_sub Ω s T =>
      rename_under Σ Ω (fun target ρ => derivable Σ (j_sub target (ren_args ρ s) T))
  (* A context-free side premise is available unchanged. The rules that use
     a renamed side condition must establish that condition at its use site. *)
  | j_side s => derivable Σ (j_side s)
  | j_natural Ω P C D =>
      (* The morphism variables are protected, and the ambient context itself
         can already extend the source of the renaming. *)
      forall Γ Δ E F ρ, Ω = E ++ F ++ Γ ->
        length E = sg_mor P + sg_size P -> typed_renaming Σ Γ Δ ρ ->
        derivable Σ (j_natural (ren_prefix ρ (E ++ F) ++ Δ)
          (sub_sg (fun i => var (up_ren (length F) ρ i)) P)
          (ren_ty (up_ren (length (E ++ F)) ρ) C)
          (sub_natural_data (fun i => var (up_ren (length (E ++ F)) ρ i)) D))
  end.

Lemma derivable_side_holds Σ s : derivable Σ (j_side s) -> side_holds s.
Proof. intros H. inversion H as [? ? row _]. now inversion row. Qed.

Definition local_premise_in Ω J : Prop :=
  match J with
  | j_ty G _ | j_tm G _ _ => G = Ω
  | j_side (s_gap _ _ _) => True
  | _ => False
  end.

Lemma families_ok_local Ω fs : Forall (local_premise_in Ω) (families_ok Ω fs).
Proof.
  unfold families_ok.
  apply Forall_forall. intros J present.
  apply in_flat_map in present as (F & _ & present).
  apply in_map_iff in present as (i & <- & _). reflexivity.
Qed.

Local Lemma rename_local_premise Σ Ω Γ Δ E ρ J image :
  Ω = E ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  local_premise_in Ω J -> renaming_preserves_at Σ J ->
  substitute_local_judgment (ren_prefix ρ E ++ Δ)
    (fun i => var (up_ren (length E) ρ i)) J = Some image ->
  derivable Σ image.
Proof.
  intros context typed local IH action.
  destruct J as [G|G A|G t A|G s T|G s T|guard|G P C D]; try contradiction.
  - cbn [local_premise_in] in local. subst G. injection action as <-.
    rewrite <- ren_ty_as_sub. exact (IH Γ Δ E ρ context typed).
  - cbn [local_premise_in] in local. subst G. injection action as <-.
    rewrite <- ren_tm_as_sub, <- ren_ty_as_sub. exact (IH Γ Δ E ρ context typed).
  - destruct guard as [k g A| | | | |]; try contradiction.
    injection action as <-. rewrite <- ren_ty_as_sub.
    eapply derive; [apply r_side, rename_gap, (derivable_side_holds Σ), IH | constructor].
Qed.

Lemma rename_local_premises Σ Ω Γ Δ E ρ ps qs :
  Ω = E ++ Γ -> typed_renaming Σ Γ Δ ρ ->
  Forall (local_premise_in Ω) ps -> Forall (renaming_preserves_at Σ) ps ->
  map (substitute_local_judgment (ren_prefix ρ E ++ Δ)
    (fun i => var (up_ren (length E) ρ i))) ps = map Some qs ->
  Forall (derivable Σ) qs.
Proof.
  intros context typed local. revert qs.
  induction local as [|premise ps local locals IH]; intros [|image qs] hypotheses action;
    cbn [map] in action; try discriminate; [constructor|].
  injection action as premise_action tail_action. constructor.
  - eapply rename_local_premise; [exact context | exact typed | exact local | | exact premise_action].
    exact (Forall_inv hypotheses).
  - apply IH; [exact (Forall_inv_tail hypotheses) | exact tail_action].
Qed.

Lemma rename_local_term_row Σ Ω t A ps :
  rule_tm Σ Ω t = Some (ps, A) ->
  Forall (local_premise_in Ω) ps -> Forall (renaming_preserves_at Σ) ps ->
  (forall target f, local_row_substitution Σ Ω target f t) ->
  renaming_preserves_at Σ (j_tm Ω t A).
Proof.
  intros rule local IH action Γ Δ E ρ context typed.
  set (target := ren_prefix ρ E ++ Δ).
  set (lifted := up_ren (length E) ρ).
  destruct (action target (fun i => var (lifted i)) ps A rule) as (qs & row & images).
  rewrite (ren_tm_as_sub lifted), (ren_ty_as_sub lifted).
  eapply derive; [apply r_tm; exact row|].
  exact (rename_local_premises Σ Ω Γ Δ E ρ ps qs context typed local IH images).
Qed.

Lemma ren_prefix_app ρ T F :
  ren_prefix ρ (T ++ F) = ren_prefix (up_ren (length F) ρ) T ++ ren_prefix ρ F.
Proof.
  induction T as [|A T IH]; [reflexivity|].
  cbn [app]. rewrite !ren_prefix_cons, IH, length_app. cbn [app]. f_equal.
  apply ren_ty_ext. intros i. symmetry. apply up_ren_plus.
Qed.

Lemma rename_type_under_prefix Σ Ω T C :
  renaming_preserves_at Σ (j_ty (T ++ Ω) C) ->
  rename_under Σ Ω (fun target ρ =>
    derivable Σ (j_ty (ren_prefix ρ T ++ target) (ren_ty (up_ren (length T) ρ) C))).
Proof.
  intros IH Γ Δ F ρ shape typed. subst Ω.
  pose proof (IH Γ Δ (T ++ F) ρ (app_assoc T F Γ) typed) as image.
  rewrite ren_prefix_app, <- app_assoc, length_app in image.
  rewrite (ren_ty_ext (up_ren (length T + length F) ρ)
    (up_ren (length T) (up_ren (length F) ρ)) (fun i => eq_sym (up_ren_plus _ _ _ i))) in image.
  exact image.
Qed.

(* These row shapes are shared by both action inductions. *)
Lemma inverse_premises_local Σ Ω b g A x y t s s' l r B ps :
  rule_tm Σ Ω (inv b g A x y t s s' l r) = Some (ps, B) ->
  Forall (local_premise_in Ω) ps.
Proof.
  intros row. pose proof (f_equal (option_map fst) row) as shape.
  destruct A; cbn [rule_tm option_map fst] in shape; injection shape as <-;
    repeat constructor.
Qed.

Lemma residual_premises_local Σ Ω left A C Ws t i B ps :
  rule_tm Σ Ω (res left A C Ws t i) = Some (ps, B) ->
  Forall (local_premise_in Ω) ps.
Proof.
  cbn [rule_tm]. destruct (i <? 2); [|discriminate].
  intros row. injection row as <- _. repeat constructor.
Qed.

Lemma arrow_premises_local Σ Ω Xs Ys A bs p q r i B ps :
  rule_tm Σ Ω (arr Xs Ys A bs p q r i) = Some (ps, B) ->
  Forall (local_premise_in Ω) ps.
Proof.
  cbn [rule_tm]. destruct (i <? 4); [|discriminate].
  intros row. injection row as <- _. repeat constructor.
Qed.
