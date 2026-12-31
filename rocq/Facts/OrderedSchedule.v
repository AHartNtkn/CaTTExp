(* The ordered checker certifies a generated frame after checking the
   contraction inputs that construct it. Other rows keep the ambient suffix
   they already have, except when a premise checks a separate context. *)
From Stdlib Require Import List Lia.
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import OrderedChecker JudgmentPresentations
  ResultTypeFormation Presupposition Equality.
Import ListNotations.

Definition inherit_state k (J : judgment) : ordered_state :=
  (J, match J with j_side _ => 0 | _ => k end).

Definition certify_state (J : judgment) : ordered_state :=
  (J, length (ordered_context J)).

Definition inherit_schedule k := map (inherit_state k).

Definition reset_head k (ps : list judgment) : list ordered_state :=
  match ps with
  | [] => []
  | P :: rest => (P, 0) :: inherit_schedule k rest
  end.

Definition promote_tail k n (ps : list judgment) : list ordered_state :=
  let i := length ps - n in
  inherit_schedule k (firstn i ps) ++ map certify_state (skipn i ps).

Definition concrete_ordered_schedule : ordered_schedule :=
  fun '(J, k) ps =>
    match J with
    | j_tm _ (con _ _ _ _) _ => promote_tail k 4 ps
    | j_tm _ (conb _ _ _) _ => promote_tail k 3 ps
    | j_tm _ (coh _ _ _) _ | j_sub _ _ _ => reset_head k ps
    | _ => inherit_schedule k ps
    end.

Lemma promote_tail_app k ps tail :
  promote_tail k (length tail) (ps ++ tail) =
  inherit_schedule k ps ++ map certify_state tail.
Proof.
  unfold promote_tail. rewrite length_app, Nat.add_sub.
  rewrite firstn_app, skipn_app, firstn_all, skipn_all, Nat.sub_diag.
  now rewrite app_nil_r.
Qed.

Local Lemma inherited_subjects k ps : map fst (inherit_schedule k ps) = ps.
Proof. induction ps; cbn [inherit_schedule map]; [reflexivity|now rewrite IHps]. Qed.

Local Lemma certified_subjects ps : map fst (map certify_state ps) = ps.
Proof. induction ps; cbn [map]; [reflexivity|now rewrite IHps]. Qed.

Local Lemma scheduled_subjects_exact st ps :
  map fst (concrete_ordered_schedule st ps) = ps.
Proof.
  destruct st as [[Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D] k];
    try destruct t; cbn [concrete_ordered_schedule]; try apply inherited_subjects;
    try solve [destruct ps; cbn [reset_head map]; [reflexivity|now rewrite inherited_subjects]];
    unfold promote_tail; rewrite map_app, inherited_subjects, certified_subjects;
    apply firstn_skipn.
Qed.

Definition over_ambient Γ J : Prop :=
  match J with
  | j_side _ => True
  | _ => exists local, ordered_context J = local ++ Γ
  end.

Local Lemma ambient_extension Γ local J :
  over_ambient (local ++ Γ) J -> over_ambient Γ J.
Proof.
  destruct J; cbn [over_ambient] in *; try solve [intros _; exact I];
    intros (prefix & equality); exists (prefix ++ local); now rewrite <- app_assoc.
Qed.

Local Ltac ambient :=
  cbn [over_ambient ordered_context]; first [exact I | now exists []].

Local Lemma families_row_over_ambient Γ fs :
  Forall (over_ambient Γ) (families_ok Γ fs).
Proof.
  unfold families_ok. apply Forall_forall. intros J listed.
  apply in_flat_map in listed as (f & _ & listed).
  apply in_map_iff in listed as (i & <- & _). ambient.
Qed.

Local Lemma inverse_row_over_ambient Γ es e :
  Forall (over_ambient Γ) (inverse_ok Γ es e).
Proof.
  destruct e as [|B|v side|A r|w|w r|w c indices r|k F G r bs|w r|w r|F G r bs];
    cbn [inverse_ok]; try constructor.
  destruct indices as [|i [|j [|k rest]]]; try constructor.
  destruct (value_map es w c) as [[P Q] m].
  repeat constructor; ambient.
Qed.

Local Lemma entry_rows_over_ambient Γ es :
  Forall (over_ambient Γ) (entry_premises Γ es).
Proof.
  induction es as [|e es IH]; [constructor|].
  cbn [entry_premises]. rewrite !Forall_app. repeat split; [| |exact IH].
  - eapply Forall_impl; [|apply families_row_over_ambient]. apply ambient_extension.
  - eapply Forall_impl; [|apply inverse_row_over_ambient]. apply ambient_extension.
Qed.

Lemma signature_row_over_ambient Γ P :
  Forall (over_ambient Γ) (sg_ok Γ P).
Proof.
  unfold sg_ok. constructor; [now exists (sg_ctx (entries P))|apply entry_rows_over_ambient].
Qed.

Lemma generator_row_shape Σ Γ P i ps A :
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  ps = j_side (s_signature P) :: sg_ok Γ P.
Proof. cbn [rule_tm]. destruct (i <? sg_size P); congruence. Qed.

Lemma lift_row_shape Σ Γ P s i ps A :
  rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  ps = j_side (s_signature P) :: sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))].
Proof.
  cbn [rule_tm]. destruct (i <? sg_mor P); [|discriminate].
  destruct (dir_of P); congruence.
Qed.

Lemma lift_premises_over_ambient Γ P s :
  Forall (over_ambient Γ) (sg_ok Γ P ++ [j_args Γ s (sg_ctx (entries P))]).
Proof.
  apply Forall_app. split; [apply signature_row_over_ambient|].
  constructor; [ambient|constructor].
Qed.

Lemma generator_row_over_ambient Σ Γ P i ps A :
  rule_tm Σ Γ (gen P i) = Some (ps, A) ->
  Forall (over_ambient Γ) ps.
Proof.
  intros ->%generator_row_shape. constructor; [ambient|apply signature_row_over_ambient].
Qed.

Lemma lift_row_over_ambient Σ Γ P s i ps A :
  rule_tm Σ Γ (lft P s i) = Some (ps, A) ->
  Forall (over_ambient Γ) ps.
Proof.
  intros ->%lift_row_shape. constructor; [ambient|apply lift_premises_over_ambient].
Qed.

Local Lemma flattened_row_over_ambient Γ s Δ ps :
  subst_ok Γ s Δ = Some ps ->
  Forall (over_ambient Γ) ps.
Proof.
  revert Δ ps. induction s as [|t s IH]; intros [|A Δ] ps built; cbn [subst_ok] in built;
    try discriminate.
  - injection built as <-. constructor; [ambient|constructor].
  - destruct (subst_ok Γ s Δ) as [tail|] eqn:earlier; [|discriminate].
    injection built as <-. constructor; [ambient|now apply (IH Δ tail)].
Qed.

Local Lemma natural_row_over_ambient Γ D :
  Forall (over_ambient Γ) (natural_data_ok Γ D).
Proof.
  unfold natural_data_ok. apply Forall_app. split; [apply families_row_over_ambient|].
  destruct D as [|sources d F G]; [constructor|].
  apply Forall_app. split.
  - apply Forall_forall. intros J (S_ & <- & _)%in_map_iff. ambient.
  - repeat constructor; ambient.
Qed.

Lemma contraction_prefix_over_ambient Γ E K :
  contracts_to Γ E = Some K ->
  Forall (over_ambient Γ) (premises K).
Proof.
  intro computed.
  pose proof (f_equal (option_map premises) computed) as row.
  clear computed.
  destruct E as [lf g A t|P s|P s|Xs Ys A bs p q r|lf A C Ws t]; cbn [contracts_to] in row.
  - injection row as <-. repeat constructor; ambient.
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args;
      destruct (dir_of P); cbn [option_map premises] in row; try discriminate;
      injection row as <-.
    all: constructor; [ambient|];
      change (Forall (over_ambient Γ) (sg_ok Γ P ++ ps));
      apply Forall_app; split;
      [apply signature_row_over_ambient|now apply (flattened_row_over_ambient Γ s (sg_ctx (entries P)))].
  - destruct (subst_ok Γ s (sg_ctx (entries P))) as [ps|] eqn:args;
      cbn [option_map premises] in row; [|discriminate].
    injection row as <-. constructor; [ambient|].
    change (Forall (over_ambient Γ) (sg_ok Γ P ++ ps)).
    apply Forall_app. split; [apply signature_row_over_ambient|now apply (flattened_row_over_ambient Γ s (sg_ctx (entries P)))].
  - injection row as <-. repeat constructor; ambient.
  - injection row as <-. repeat constructor; ambient.
Qed.

Local Lemma inherited_cache Σ J k P :
  ordered_cache_valid Σ (J, k) -> over_ambient (ordered_context J) P ->
  ordered_cache_valid Σ (inherit_state k P).
Proof.
  cbn [ordered_cache_valid]. intros [bound cached].
  assert (extension : forall local,
    k <= length (local ++ ordered_context J) /\
    derivable Σ (j_ctx (skipn (length (local ++ ordered_context J) - k)
      (local ++ ordered_context J)))).
  { intro local. rewrite length_app. split; [lia|].
    replace (length local + length (ordered_context J) - k)
      with (length local + (length (ordered_context J) - k)) by lia.
    rewrite skipn_app, skipn_all2 by lia.
    replace (length local + (length (ordered_context J) - k) - length local)
      with (length (ordered_context J) - k) by lia.
    exact cached. }
  destruct P; cbn [inherit_state over_ambient]; try solve [intros _; apply ordered_cache_empty].
  all: intros [local same]; cbn [ordered_context] in same;
    cbn [ordered_cache_valid ordered_context]; rewrite same; apply extension.
Qed.

Local Lemma inherited_cache_in Σ J k ps child :
  ordered_cache_valid Σ (J, k) ->
  Forall (over_ambient (ordered_context J)) ps ->
  In child (inherit_schedule k ps) ->
  ordered_cache_valid Σ child.
Proof.
  intros cached compatible (P & <- & listed)%in_map_iff.
  apply (inherited_cache Σ J k); [exact cached|].
  now apply Forall_forall with (x := P) in compatible.
Qed.

Local Lemma reset_head_cache_in Σ J k ps child :
  ordered_cache_valid Σ (J, k) ->
  Forall (over_ambient (ordered_context J)) (tl ps) ->
  In child (reset_head k ps) ->
  ordered_cache_valid Σ child.
Proof.
  destruct ps as [|P ps]; cbn [reset_head tl In]; [tauto|].
  intros cached compatible [<-|listed]; [apply ordered_cache_empty|].
  now apply (inherited_cache_in Σ J k ps).
Qed.

Local Lemma certified_cache Σ P :
  derivable Σ (j_ctx (ordered_context P)) -> ordered_cache_valid Σ (certify_state P).
Proof.
  cbn [certify_state ordered_cache_valid]. now rewrite Nat.sub_diag.
Qed.

Local Lemma context_tail_cache Σ Γ A k :
  ordered_cache_valid Σ (j_ctx (A :: Γ), k) ->
  ordered_cache_hit (j_ctx (A :: Γ), k) = false ->
  ordered_cache_valid Σ (j_ty Γ A, k).
Proof.
  destruct k as [|k]; [intros; apply ordered_cache_empty|].
  cbn [ordered_cache_valid ordered_cache_hit ordered_context length].
  intros [bound cached] different%Nat.eqb_neq.
  assert (tail_bound : S k <= length Γ) by lia.
  split; [exact tail_bound|].
  replace (S (length Γ) - S k) with (S (length Γ - S k)) in cached by lia.
  exact cached.
Qed.

Local Lemma cache_from_prefix_app Σ prefix tail child before after :
  (forall st, In st prefix -> ordered_cache_valid Σ st) ->
  (Forall (fun st => derivable Σ (fst st)) prefix ->
    forall st, In st tail -> ordered_cache_valid Σ st) ->
  prefix ++ tail = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_cache_valid Σ child.
Proof.
  intros prefix_valid tail_valid order accepted.
  apply app_eq_app in order as (shared & [(prefix_order & tail_order)|(prefix_order & tail_order)]).
  - destruct shared as [|P shared].
    + rewrite app_nil_r in prefix_order. subst prefix.
      cbn [app] in tail_order. apply tail_valid; [exact accepted|now rewrite <- tail_order; left].
    + injection tail_order as <- _. apply prefix_valid.
      rewrite prefix_order. apply in_or_app. now right; left.
  - apply tail_valid.
    + rewrite prefix_order in accepted. now apply Forall_app in accepted as [].
    + rewrite tail_order. apply in_or_app. now right; left.
Qed.

Local Lemma promoted_cache Σ J k prefix tail child before after :
  ordered_cache_valid Σ (J, k) ->
  Forall (over_ambient (ordered_context J)) prefix ->
  (Forall (derivable Σ) prefix ->
    Forall (fun P => derivable Σ (j_ctx (ordered_context P))) tail) ->
  promote_tail k (length tail) (prefix ++ tail) = before ++ child :: after ->
  Forall (fun st => derivable Σ (fst st)) before ->
  ordered_cache_valid Σ child.
Proof.
  intros cached compatible extension order passed. rewrite promote_tail_app in order.
  eapply cache_from_prefix_app; [| |exact order|exact passed].
  - intros st listed. exact (inherited_cache_in Σ J k prefix st cached compatible listed).
  - intros checked st (P & <- & listed)%in_map_iff.
    apply certified_cache.
    apply (Logic.proj2 (@Forall_map ordered_state judgment fst (derivable Σ) (inherit_schedule k prefix))) in checked.
    rewrite inherited_subjects in checked.
    pose proof (extension checked) as formed. now apply Forall_forall with (x := P) in formed.
Qed.

Lemma motive_condition_frame Γ M K C :
  contracts_to Γ (motive_tel M) = Some K ->
  match motive_condition Γ K M C with
  | j_side _ => True
  | J => ordered_context J = telescope K ++ Γ
  end.
Proof.
  destruct M as [E|P s sources d F G]; [|intros; reflexivity].
  cbn [motive_tel motive_condition].
  intro contracted.
  pose (frame := fun R =>
    match condition R C with
    | j_side _ => True
    | J => ordered_context J = telescope R ++ Γ
    end).
  change (frame K).
  apply (f_equal (option_map frame)) in contracted.
  destruct E as [lf g A t|P s|P s|Xs Ys A bs p q r|lf A C' Ws t]; cbn [contracts_to] in contracted.
  - injection contracted as <-. exact I.
  - destruct (dir_of P), (subst_ok Γ s (sg_ctx (entries P))); try discriminate;
      injection contracted as <-; exact I.
  - destruct (subst_ok Γ s (sg_ctx (entries P))); [|discriminate].
    injection contracted as <-. reflexivity.
  - injection contracted as <-. exact I.
  - injection contracted as <-. exact I.
Qed.

Local Lemma motive_condition_context Σ Γ M K C :
  contracts_to Γ (motive_tel M) = Some K ->
  derivable Σ (j_ctx (telescope K ++ Γ)) ->
  derivable Σ (j_ctx (ordered_context (motive_condition Γ K M C))).
Proof.
  intros contracted frame.
  pose proof (motive_condition_frame Γ M K C contracted) as same.
  destruct (motive_condition Γ K M C); try solve [rewrite same; exact frame].
  eapply derive; [apply r_empty|constructor].
Qed.

Local Lemma contraction_cache_contexts Σ Γ M K C :
  definitions_ok Σ ->
  contracts_to Γ (motive_tel M) = Some K ->
  Forall (derivable Σ) (premises K) ->
  derivable Σ (j_ctx (telescope K ++ Γ)) /\
  derivable Σ (j_ctx (ordered_context (motive_condition Γ K M C))) /\
  derivable Σ (j_ctx Γ).
Proof.
  intros definitions computed checked.
  pose proof (Logic.proj2 (computed_telescope_contracts_iff Σ Γ _ K computed) checked) as contracted.
  destruct (telescope_formation Σ Γ _ _ _ definitions contracted) as [frame _].
  split; [exact frame|]. split; [now apply motive_condition_context|eapply context_suffix; exact frame].
Qed.

Local Lemma member_at_split (xs before after : list ordered_state) child :
  xs = before ++ child :: after -> In child xs.
Proof. intros ->. apply in_or_app. now right; left. Qed.

Lemma term_row_premises_eq (ps qs : list judgment) (A B : ty) :
  Some (ps, A) = Some (qs, B) -> ps = qs.
Proof.
  intro row.
  exact (f_equal (fun result => match result with Some (ps, _) => ps | None => [] end) row).
Qed.

Definition basic_term t :=
  match t with
  | var _ | op _ _ | inv _ _ _ _ _ _ _ _ _ _ | arr _ _ _ _ _ _ _ _ | res _ _ _ _ _ _ => True
  | _ => False
  end.

Lemma basic_term_row_contexts Σ Γ t A ps :
  basic_term t -> rule_tm Σ Γ t = Some (ps, A) ->
  Forall (fun K => match K with j_side _ => True | _ => ordered_context K = Γ end) ps.
Proof.
  destruct t as [i|Θ C s|h s|M C p s|M C p|b g B x y t s s' l r
    |P i|P s i|Xs Ys X bs p q r i|lf X C Ws t i];
    intros basic computed; cbn [basic_term] in basic; try contradiction;
    cbn [rule_tm] in computed.
  - destruct (nth_error Γ i); [|discriminate].
    apply term_row_premises_eq in computed; subst ps. repeat constructor.
  - destruct (symbol Σ h) as [[Δ B']|]; [|discriminate].
    apply term_row_premises_eq in computed; subst ps. repeat constructor.
  - destruct B; cbn in computed; apply term_row_premises_eq in computed; subst ps;
      repeat constructor.
  - destruct (i <? 4); [|discriminate].
    apply term_row_premises_eq in computed; subst ps. repeat constructor.
  - destruct (i <? 2); [|discriminate].
    apply term_row_premises_eq in computed; subst ps. repeat constructor.
Qed.

Lemma basic_term_contexts Σ Γ t A ps :
  basic_term t -> rule_tm Σ Γ t = Some (ps, A) -> Forall (over_ambient Γ) ps.
Proof.
  intros basic computed.
  eapply Forall_impl; [|exact (basic_term_row_contexts Σ Γ t A ps basic computed)].
  intros [] same; cbn [over_ambient]; [now exists []..|exact I|now exists []].
Qed.

Local Lemma ordinary_term_cache Σ Γ t A k ps child :
  (match t with con _ _ _ _ | conb _ _ _ => False | _ => True end) ->
  ordered_cache_valid Σ (j_tm Γ t A, k) ->
  rule_tm Σ Γ t = Some (ps, A) ->
  In child (concrete_ordered_schedule (j_tm Γ t A, k) ps) ->
  ordered_cache_valid Σ child.
Proof.
  intros ordinary cached computed member.
  pose proof (fun basic => basic_term_contexts Σ Γ t A ps basic computed) as basic_rows.
  destruct t as [i|Θ C s|h s|M C p s|M C p|b g B x y t s s' l r
    |P i|P s i|Xs Ys X bs p q r i|lf X C Ws t i]; try contradiction.
  all: try solve [
    eapply inherited_cache_in; [exact cached| |exact member];
    exact (basic_rows I)].
  - eapply reset_head_cache_in; [exact cached| |exact member].
    apply term_row_premises_eq in computed. subst ps.
    repeat constructor; ambient.
  - eapply inherited_cache_in; [exact cached| |exact member].
    exact (generator_row_over_ambient _ _ _ _ _ _ computed).
  - eapply inherited_cache_in; [exact cached| |exact member].
    exact (lift_row_over_ambient _ _ _ _ _ _ _ computed).
Qed.

Section Validity.
Context (Σ : list opaque).
Context (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Context (definitions : definitions_ok Σ).
Local Abbreviation row := (ordered_row Σ first_last_b any_b displayed_b).

Lemma ordered_term_row_computed Γ t A ps :
  row (j_tm Γ t A) = inl ps -> rule_tm Σ Γ t = Some (ps, A).
Proof.
  unfold ordered_row, checker_row.
  destruct (rule_tm Σ Γ t) as [[qs B]|] eqn:computed; [|discriminate].
  destruct (eqty A B) eqn:same; [|discriminate].
  apply eqty_eq in same. subst B. now intros [= <-].
Qed.

Theorem concrete_ordered_schedule_valid :
  ordered_schedule_valid Σ row concrete_ordered_schedule.
Proof.
  constructor; [intros; apply scheduled_subjects_exact|].
  intros child [J k] cached
    (not_hit & ps & before & after & computed & order & passed).
  pose proof (member_at_split _ _ _ _ order) as member.
  cbn [fst] in computed.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D].
  - destruct Γ as [|A Γ]; inversion computed; subst; cbn [concrete_ordered_schedule inherit_schedule map In] in member.
    + contradiction.
    + destruct member as [<-|[]]. now apply context_tail_cache.
  - eapply inherited_cache_in; [exact cached| |exact member].
    destruct A; inversion computed; subst.
    + repeat constructor; ambient.
    + constructor; [ambient|]. constructor; [ambient|].
      apply Forall_forall. intros Q (X & <- & _)%in_map_iff. ambient.
    + repeat constructor; ambient.
  - apply ordered_term_row_computed in computed.
    destruct t as [i|Θ C s|h s|M C p s|M C p|b g B x y t s s' l r
      |P i|P s i|Xs Ys X bs p q r i|lf X C Ws t i];
      try solve [
        lazymatch type of computed with
        | rule_tm _ _ ?subject = _ =>
            exact (ordinary_term_cache Σ Γ subject A k ps child I cached computed member)
        end].
    all: cbn [rule_tm] in computed;
      destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted; [|discriminate];
      apply term_row_premises_eq in computed; subst ps;
      eapply promoted_cache; [exact cached|exact (contraction_prefix_over_ambient Γ _ K contracted)| |exact order|exact passed];
      intros accepted;
      destruct (contraction_cache_contexts Σ Γ M K C definitions contracted accepted) as (frame & motive & context);
      repeat apply Forall_cons; try apply Forall_nil; assumption.
  - eapply inherited_cache_in; [exact cached| |exact member].
    cbn [ordered_row checker_row] in computed.
    destruct (subst_ok Γ s Δ) as [qs|] eqn:flattened; [|discriminate].
    injection computed as <-. exact (flattened_row_over_ambient Γ s Δ qs flattened).
  - eapply reset_head_cache_in; [exact cached| |exact member].
    inversion computed; subst. cbn [tl]. repeat constructor; ambient.
  - cbn [ordered_row checker_row] in computed.
    destruct (ordered_side_result first_last_b any_b s); inversion computed; subst.
    now cbn [concrete_ordered_schedule inherit_schedule map In] in member.
  - eapply inherited_cache_in; [exact cached| |exact member].
    unfold ordered_row, checker_row, ordered_natural_premises in computed.
    destruct (displayed_b P C D); [|discriminate]. injection computed as <-.
    apply natural_row_over_ambient.
Qed.
End Validity.
