(* The natural pasting comparison with objects, maps and components as variables. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Equality RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Definition self_pull_part E X p W a b i j := part_at (pull_sg E X X p (id_ob X)) [i; b; a; W] j.

Definition self_pull_first_type E X p W a b i U t k :=
  eqm W E (carried_ (self_pull_part E X p W a b i 1) [k; U]) (thenm W U E k t).

Definition self_pull_second_type E X p W a b i U t s k h :=
  eqm W X (carried_ (self_pull_part E X p W a b i 2) [h; k; t; U]) (thenm W U X k s).

Definition self_pull_paste_type E X p W a b i U t s k h1 h2 :=
  let e := [h2; h1; k; s; t; U] in
  eqq W X (thenm W U X k (thenm U E X t p)) (thenm W U X k (thenm U X X s (id_ob X)))
    (carried_ (self_pull_part E X p W a b i 3) e) (paste E X p [i; b; a; W] e).

Definition self_pull_paste_parameters :=
  [self_pull_second_type (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0);
   self_pull_first_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 0);
   mapT (v 6) (v 2); mapT (v 1) (v 7); mapT (v 0) (v 7); star;
   eqm (v 2) (v 4) (thenm (v 2) (v 5) (v 4) (v 1) (v 3)) (thenm (v 2) (v 4) (v 4) (v 0) (id_ob (v 4)));
   mapT (v 1) (v 3); mapT (v 0) (v 3); star; mapT (v 1) (v 0); star; star].

Local Definition template := nat_paste (v 12) (v 11) (v 10) [v 6; v 7; v 8; v 9] [v 0; v 1; v 2; v 3; v 4; v 5].
Local Definition template_type := self_pull_paste_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
  (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Abbreviation Γ := self_pull_paste_parameters.
Local Definition computed_inputs Σ Γ0 t := match rule_tm Σ Γ0 t with Some (ps, _) => ps | _ => [] end.
Local Definition inputs := computed_inputs [] Γ template.
Local Definition premise_at n := nth n inputs (j_ctx []).

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma ambient_formed : derivable [] (j_ctx Γ).
Proof. apply (run_sound [] 80 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Ltac check_ambient := apply (run_sound [] 80 Γ _ ambient_formed); vm_compute; reflexivity.

(* The motive is checked with its extended context already formed. *)
Local Definition motive_context := match premise_at 6 with j_ty Δ _ => Δ | _ => [] end.
Local Lemma motive_context_formed : derivable [] (j_ctx motive_context).
Proof. check_ambient. Qed.

Local Lemma motive_formed : derivable [] (premise_at 6).
Proof. apply (run_sound [] 80 motive_context _ motive_context_formed). vm_compute. reflexivity. Qed.

(* Check the point's coherence on its variables and type its arguments one premise_at a time. *)
Record coherence_data := CoherenceData {
  ambient : list ty;
  domain : list ty;
  codomain : ty;
  arguments : list tm;
  result_type : ty
}.

Local Definition coherence_data_of J := match J with
  | j_tm Δ (coh D A s) B => Some (CoherenceData Δ D A s B)
  | _ => None
  end.

Local Lemma coherence_data_typed Σ J data :
  coherence_data_of J = Some data ->
  derivable Σ (j_ty (domain data) (codomain data)) ->
  coherent (domain data) (codomain data) ->
  derivable Σ (j_sub (ambient data) (arguments data) (domain data)) ->
  result_type data = (codomain data)[^ arguments data] ->
  derivable Σ J.
Proof.
  intros computed formed coherent args result.
  destruct J as [Δ|Δ A|Δ t B|Δ xs D|Δ xs D|s|Δ P C D]; try discriminate.
  destruct t; try discriminate.
  injection computed as <-. cbn in result. rewrite result.
  now apply reflexivity_apply_coherence.
Qed.

Local Definition point_term := match template with con _ _ t _ => t | _ => v 0 end.
Local Definition point_domain := match point_term with coh D _ _ => D | _ => [] end.
Local Definition point_codomain := match point_term with coh _ A _ => A | _ => star end.
Local Definition point_args := match point_term with coh _ _ s => s | _ => [] end.
Local Definition point_type := match premise_at 8 with j_tm _ _ A => A | _ => star end.
Local Definition point_data := CoherenceData Γ point_domain point_codomain point_args point_type.

Local Definition coherence_data_matches a b :=
  Check.ctx_eqb (ambient a) (ambient b) && Check.ctx_eqb (domain a) (domain b) &&
  eqty (codomain a) (codomain b) && leqb eqtm (arguments a) (arguments b) &&
  eqty (result_type a) (result_type b).

Local Lemma coherence_data_matches_sound a b : coherence_data_matches a b = true -> a = b.
Proof.
  destruct a as [Γa Da Aa sa Ba], b as [Γb Db Ab sb Bb].
  unfold coherence_data_matches, Check.ctx_eqb. cbn [ambient domain codomain arguments result_type].
  rewrite !Bool.andb_true_iff, !(leqb_eq eqty eqty_eq), (leqb_eq eqtm eqtm_eq), !eqty_eq.
  intros ((((-> & ->) & ->) & ->) & ->). reflexivity.
Qed.

Local Lemma point_data_exact : coherence_data_of (premise_at 8) = Some point_data.
Proof.
  assert (checked : match coherence_data_of (premise_at 8) with
    | Some data => coherence_data_matches data point_data
    | None => false end = true).
  { vm_compute. reflexivity. }
  destruct (coherence_data_of (premise_at 8)) as [data|]; [|discriminate].
  now rewrite (coherence_data_matches_sound _ _ checked).
Qed.

Local Definition point_arg_inputs := match subst_ok Γ point_args point_domain with Some ps => ps | _ => [] end.

Local Lemma point_domain_formed : derivable [] (j_ctx point_domain).
Proof. apply (run_sound [] 25 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Lemma ambient_checks_sound ps : Check.all_fine (Check.run [] 80 Γ) ps = Check.fine ->
  Forall (derivable []) ps.
Proof.
  apply RunSound.all_fine_sound. intro J. exact (run_sound [] 80 Γ J ambient_formed).
Qed.

Local Lemma point_argument_inputs : Forall (derivable []) point_arg_inputs.
Proof.
  rewrite <- (firstn_skipn 1 point_arg_inputs). apply Forall_app. split.
  - apply ambient_checks_sound. vm_compute. reflexivity.
  - rewrite <- (firstn_skipn 1 (skipn 1 point_arg_inputs)). apply Forall_app. split.
    + apply ambient_checks_sound. vm_compute. reflexivity.
    + apply ambient_checks_sound. vm_compute. reflexivity.
Qed.

Local Lemma substitution_from_computed_premises Σ Γ0 s D :
  derivable Σ (j_ctx D) -> option_map (fun _ => tt) (subst_ok Γ0 s D) = Some tt ->
  Forall (derivable Σ) (match subst_ok Γ0 s D with Some ps => ps | _ => [] end) ->
  derivable Σ (j_sub Γ0 s D).
Proof.
  intros formed found typed. apply substitution_iff. split; [exact formed|].
  apply arguments_premises_iff.
  destruct (subst_ok Γ0 s D) as [ps|] eqn:row; [|discriminate].
  now exists ps.
Qed.

Local Lemma point_arguments : derivable [] (j_sub Γ point_args point_domain).
Proof.
  apply substitution_from_computed_premises.
  - exact point_domain_formed.
  - vm_compute. reflexivity.
  - exact point_argument_inputs.
Qed.

Local Lemma point_codomain_formed : derivable [] (j_ty point_domain point_codomain).
Proof. apply (run_sound [] 25 point_domain _ point_domain_formed). vm_compute. reflexivity. Qed.

Local Lemma point_coherent : coherent point_domain point_codomain.
Proof. apply (coherent_b_sound 25). vm_compute. reflexivity. Qed.

Local Lemma point_result : point_type = point_codomain[^ point_args].
Proof. apply eqty_eq. vm_compute. reflexivity. Qed.

Local Lemma point_typed : derivable [] (premise_at 8).
Proof.
  exact (coherence_data_typed [] _ point_data point_data_exact point_codomain_formed point_coherent
    point_arguments point_result).
Qed.

Local Lemma Forall_split_at {A} (P : A -> Prop) xs n x :
  nth_error xs n = Some x -> Forall P (firstn n xs) -> P x ->
  Forall P (skipn (S n) xs) -> Forall P xs.
Proof.
  revert xs. induction n as [|n IH]; intros [|a xs]; try discriminate.
  - cbn. intros [= ->] _ head tail. now constructor.
  - cbn. intros selected before member after. inversion before; subst.
    constructor; [assumption|now eapply IH].
Qed.

Local Lemma nth_error_inside {A} (xs : list A) n d :
  n < length xs -> nth_error xs n = Some (nth n xs d).
Proof. revert xs. induction n; intros []; cbn; try lia; auto with arith. Qed.

Local Lemma inputs_typed : Forall (derivable []) inputs.
Proof.
  assert (width : length inputs = 10) by (vm_compute; reflexivity).
  apply (Forall_split_at (derivable []) inputs 6 (premise_at 6)).
  - apply nth_error_inside. rewrite width. lia.
  - apply ambient_checks_sound. vm_compute. reflexivity.
  - exact motive_formed.
  - apply (Forall_split_at (derivable []) (skipn 7 inputs) 1 (premise_at 8)).
    + rewrite nth_error_skipn. apply nth_error_inside. rewrite width. lia.
    + apply ambient_checks_sound. vm_compute. reflexivity.
    + exact point_typed.
    + apply ambient_checks_sound. vm_compute. reflexivity.
Qed.

Local Lemma term_typed_from_computed_result Σ Γ0 t A :
  option_map (fun row => eqty A (snd row)) (rule_tm Σ Γ0 t) = Some true ->
  Forall (derivable Σ) (computed_inputs Σ Γ0 t) ->
  derivable Σ (j_tm Γ0 t A).
Proof.
  unfold computed_inputs. destruct (rule_tm Σ Γ0 t) as [[ps B]|] eqn:row; [|discriminate].
  intros [= same] checked. apply eqty_eq in same. subst B.
  eapply (derive Σ (j_tm Γ0 t A) ps); [apply r_tm; exact row|exact checked].
Qed.

Opaque computed_inputs.

Lemma self_pull_paste_template_typed Σ :
  derivable Σ (j_tm Γ (nat_paste (v 12) (v 11) (v 10) [v 6; v 7; v 8; v 9] [v 0; v 1; v 2; v 3; v 4; v 5])
    (self_pull_paste_type (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  change (derivable ([] ++ Σ) (j_tm Γ template template_type)). apply derivable_registry_extension.
  refine (term_typed_from_computed_result [] Γ template template_type _ inputs_typed).
  vm_compute. reflexivity.
Qed.
