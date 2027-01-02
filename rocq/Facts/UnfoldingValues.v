(* Unfolding value and family projections and their elementary shape tests. *)
From CaTTExp.Kernel Require Import Rules Unfolding.
From CaTTExp.Facts Require Import Substitution UnfoldingBuilders UnfoldingSubstitution.

Section Data.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation V := (unfold_value h b).
Local Abbreviation F' := (unfold_fam h b).
Local Abbreviation Args := (unfold_args h b).

Definition unfold_fibration (f : fibration) : fibration :=
  Fibration (U (base f)) (variance f) (its_side f) (Args (data f)).

Lemma unfold_part_of G i : U (part_of G i) = part_of (Args G) i.
Proof. unfold part_of, unfold_args. symmetry. exact (map_nth U G (var 0) (7 - i)). Qed.

Local Lemma unfold_value_family_data :
  (forall w, U (val_total w) = val_total (V w) /\
    U (val_map w) = val_map (V w) /\ value_sign (V w) = value_sign w /\
    value_families (V w) = map unfold_fibration (value_families w)) /\
  (forall F, U (fam_total F) = fam_total (F' F) /\
    U (fam_map F) = fam_map (F' F) /\ family_sign (F' F) = family_sign F /\
    forall N, family_data (U N) (F' F) = map unfold_fibration (family_data N F)).
Proof.
  assert (induction :
    (forall _ : ty, True) /\ (forall _ : tm, True) /\ (forall _ : tel, True) /\
    (forall _ : sg, True) /\ (forall _ : entry, True) /\
    (forall w, U (val_total w) = val_total (V w) /\
      U (val_map w) = val_map (V w) /\ value_sign (V w) = value_sign w /\
      value_families (V w) = map unfold_fibration (value_families w)) /\
    (forall F, U (fam_total F) = fam_total (F' F) /\
      U (fam_map F) = fam_map (F' F) /\ family_sign (F' F) = family_sign F /\
      forall N, family_data (U N) (F' F) = map unfold_fibration (family_data N F)) /\
    (forall _ : contraction_motive, True) /\ (forall _ : motive_value, True)).
  { apply syntax_ind; intros; try exact I.
    - destruct H2 as (total & project & sign & data).
      split.
      + change (U (pull (fam_total F) S N (fam_map F) t) =
          pull (fam_total (F' F)) (U S) (U N) (fam_map (F' F)) (U t)).
        rewrite <- total, <- project.
        apply unfold_pull.
      + split.
        * change (U (gen (pull_sg (fam_total F) S N (fam_map F) t) 2) =
            gen (pull_sg (fam_total (F' F)) (U S) (U N) (fam_map (F' F)) (U t)) 2).
          rewrite <- total, <- project.
          apply unfold_pull_part.
        * exact (conj sign (data N)).
    - destruct H0 as (total & project & sign & data).
      exact (conj total (conj project (conj sign (data N)))).
    - repeat split; reflexivity.
    - cbn [unfold_fam fam_total fam_map family_sign family_data map unfold_fibration].
      repeat split; apply unfold_part_of.
    - destruct H as (total & project & sign & data).
      cbn [unfold_fam fam_total fam_map family_sign family_data].
      exact (conj total (conj project (conj sign (fun _ => data)))). }
  destruct induction as (_ & _ & _ & _ & _ & value & family & _).
  exact (conj value family).
Qed.

Lemma unfold_val_total w : U (val_total w) = val_total (V w).
Proof. exact (Logic.proj1 (Logic.proj1 unfold_value_family_data w)). Qed.

Lemma unfold_val_map w : U (val_map w) = val_map (V w).
Proof. exact (Logic.proj1 (Logic.proj2 (Logic.proj1 unfold_value_family_data w))). Qed.

Lemma unfold_val_source w : U (val_source w) = val_source (V w).
Proof.
  destruct w as [X t N F|N F|Z [d es]]; try reflexivity.
  change (U (val_source (structure Z (Sg d es))) =
    val_source (structure (U Z) (Sg d (map (unfold_entry h b) es)))).
  cbn [val_source entries]. rewrite <- map_rev, nth_error_map.
  destruct (nth_error (rev es) 1) as [[|B| |A| | | | | | |]|]; try reflexivity.
  - apply unfold_ren_tm.
  - destruct A; try reflexivity. apply unfold_ren_tm.
Qed.

Lemma unfold_value_sign w : value_sign (V w) = value_sign w.
Proof. destruct unfold_value_family_data as [value _]. now destruct (value w) as (_ & _ & ? & _). Qed.

Lemma unfold_value_families w : value_families (V w) = map unfold_fibration (value_families w).
Proof. destruct unfold_value_family_data as [value _]. now destruct (value w) as (_ & _ & _ & ?). Qed.

Lemma unfold_over_ctx k t : over_ctx k t -> over_ctx k (U t).
Proof. intros [w <-]. exists (U w). apply eq_sym, unfold_wk. Qed.

Lemma unfold_base_type A : base_type (T A) = (Args (fst (base_type A)), U (snd (base_type A))).
Proof. induction A; try reflexivity. exact IHA. Qed.

Lemma unfold_only_eq A : only_eq A -> only_eq (T A).
Proof. induction A; try exact (fun valid => valid). destruct k; exact IHA || exact (fun valid => valid). Qed.

Lemma unfold_equality_of A : equality_of (T A) = option_map (fun '(t, u) => (U t, U u)) (equality_of A).
Proof. induction A; try reflexivity. destruct k, A; try exact IHA; reflexivity. Qed.

End Data.
