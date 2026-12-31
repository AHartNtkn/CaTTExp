(* A read-only test is equivalent to comparing a renamed expression with its
   original syntax. Inert fields are equal without being traversed. *)
From Stdlib Require Import Lia.
From CaTTExp.Checker Require Import FreeVariableTests.
From CaTTExp.Facts Require Import Equality PlaceChecks SourceSubstitution Substitution.

Local Notation "a && b" := (if a then b else false).
Local Abbreviation rename_var := (fun (f : nat -> nat) n => var (f n)).
Local Abbreviation trA := (tr_ty (nat -> nat) rename_var up_ren).
Local Abbreviation trt := (tr_tm (nat -> nat) rename_var up_ren).
Local Abbreviation trE := (tr_tel (nat -> nat) rename_var up_ren).
Local Abbreviation trP := (tr_sg (nat -> nat) rename_var up_ren).
Local Abbreviation tre := (tr_entry (nat -> nat) rename_var up_ren).
Local Abbreviation trw := (tr_value (nat -> nat) rename_var up_ren).
Local Abbreviation trF := (tr_fam (nat -> nat) rename_var up_ren).
Local Abbreviation trM := (tr_motive (nat -> nat) rename_var up_ren).
Local Abbreviation trW := (tr_motive_value (nat -> nat) rename_var up_ren).

Local Definition tests_renaming test (f : nat -> nat) :=
  forall n, test n = (f n =? n).

Local Lemma under_tests_renaming test f m :
  tests_renaming test f ->
  tests_renaming (under_variable_test m test) (up_ren m f).
Proof.
  intros agrees n. unfold under_variable_test, up_ren.
  destruct (n <? m) eqn:inside; [now rewrite Nat.eqb_refl|].
  rewrite agrees. apply Nat.ltb_ge in inside.
  destruct (f (n - m) =? n - m) eqn:equal.
  - apply Nat.eqb_eq in equal. symmetry. apply Nat.eqb_eq. lia.
  - apply Nat.eqb_neq in equal. symmetry. apply Nat.eqb_neq. lia.
Qed.

Local Definition tests_ty A := forall test f, tests_renaming test f ->
  test_ty_variables test A = eqty (trA f A) A.
Local Definition tests_tm t := forall test f, tests_renaming test f ->
  test_tm_variables test t = eqtm (trt f t) t.
Local Definition tests_tel E := forall test f, tests_renaming test f ->
  test_tel_variables test E = eqtel (trE f E) E.
Local Definition tests_sg P := forall test f, tests_renaming test f ->
  test_sg_variables test P = eqsg (trP f P) P.
Local Definition tests_entry e := forall test f, tests_renaming test f ->
  test_entry_variables test e = eqentry (tre f e) e.
Local Definition tests_value w := forall test f, tests_renaming test f ->
  test_value_variables test w = eqvalue (trw f w) w.
Local Definition tests_family F := forall test f, tests_renaming test f ->
  test_family_variables test F = eqfam (trF f F) F.
Local Definition tests_motive M := forall test f, tests_renaming test f ->
  test_motive_variables test M = eq_motive (trM f M) M.
Local Definition tests_motive_value W := forall test f, tests_renaming test f ->
  test_motive_value_variables test W = eq_motive_value (trW f W) W.

Local Lemma tests_arguments test f s :
  tests_renaming test f -> list_all tm tests_tm s ->
  forallb (test_tm_variables test) s = leqb eqtm (map (trt f) s) s.
Proof.
  intros env all. induction all as [|t head s tail IH]; [reflexivity|].
  cbn [forallb map leqb]. now rewrite (head test f env), IH.
Qed.

Local Lemma tests_faces test f bs :
  tests_renaming test f ->
  list_all (tm * tm) (prod_all tm tests_tm tm tests_tm) bs ->
  forallb (fun ab => test_tm_variables test (fst ab) && test_tm_variables test (snd ab)) bs =
  leqb (fun a b => eqtm (fst a) (fst b) && eqtm (snd a) (snd b))
    (map (fun b => (trt f (fst b), trt f (snd b))) bs) bs.
Proof.
  intros env all. induction all as [|ab both bs tail IH]; [reflexivity|].
  destruct both as [a left_test b right_test]. cbn [forallb map leqb fst snd].
  now rewrite (left_test test f env), (right_test test f env), IH.
Qed.

Local Lemma ty_eq_refl A : eqty A A = true.
Proof. now apply eqty_eq. Qed.
Local Lemma ctx_eq_refl Γ : leqb eqty Γ Γ = true.
Proof. apply leqb_eq; [apply eqty_eq|reflexivity]. Qed.
Local Lemma marks_eq_refl marks : leqb (oeqb Nat.eqb) marks marks = true.
Proof. apply leqb_eq; [apply oeqb_eq, Nat.eqb_eq|reflexivity]. Qed.
Local Lemma mark_eq_refl mark : oeqb Nat.eqb mark mark = true.
Proof. apply oeqb_eq; [apply Nat.eqb_eq|reflexivity]. Qed.
Local Lemma variance_eq_refl variance :
  oeqb (fun '(v, s) '(v', s') => sign_beq v v' && side_beq s s') variance variance = true.
Proof. destruct variance as [[[] []]|]; reflexivity. Qed.
Local Lemma direction_eq_refl d : dir_beq d d = true.
Proof. now destruct d. Qed.
Local Lemma sign_eq_refl v : sign_beq v v = true.
Proof. now destruct v. Qed.
Local Lemma side_eq_refl s : side_beq s s = true.
Proof. now destruct s. Qed.
Local Lemma kind_eq_refl k : eqk k k = true.
Proof. now destruct k. Qed.

Local Lemma syntax_tests_renaming :
  (forall A, tests_ty A) /\
  (forall t, tests_tm t) /\
  (forall E, tests_tel E) /\
  (forall P, tests_sg P) /\
  (forall e, tests_entry e) /\
  (forall w, tests_value w) /\
  (forall F, tests_family F) /\
  (forall M, tests_motive M) /\
  (forall W, tests_motive_value W).
Proof.
  apply syntax_ind;
    unfold tests_ty, tests_tm, tests_tel, tests_sg, tests_entry,
      tests_value, tests_family, tests_motive, tests_motive_value;
    intros.
  all: cbn [test_ty_variables test_tm_variables test_tel_variables
    test_sg_variables test_entry_variables test_value_variables test_family_variables
    test_motive_variables test_motive_value_variables tr_ty tr_tm tr_tel tr_sg tr_entry
    tr_value tr_fam tr_motive tr_motive_value eqty eqtm eqtel eqsg eqentry eqvalue eqfam
    eq_motive eq_motive_value].
  all: fold trA trt trE trP tre trw trF trM trW.
  all: repeat first [
    progress rewrite ?Nat.eqb_refl, ?eqb_reflx, ?ty_eq_refl, ?ctx_eq_refl,
      ?marks_eq_refl, ?mark_eq_refl, ?variance_eq_refl, ?direction_eq_refl,
      ?sign_eq_refl, ?side_eq_refl, ?kind_eq_refl, ?andb_true_r
  | progress cbn [andb]
  | match goal with env : tests_renaming _ _ |- _ => solve [apply env] end
  | erewrite tests_arguments by eauto using under_tests_renaming
  | erewrite tests_faces by eauto using under_tests_renaming
  | match goal with
    | IH : forall p f, tests_renaming p f -> _ |- _ =>
      erewrite <- IH by eauto using under_tests_renaming
    end].
  all: try reflexivity.
  match goal with
  | each : list_all entry _ _ |- _ =>
      induction each as [|e head es tail IH]
  end; cbn [leqb]; [reflexivity|].
  erewrite <- head by eauto using under_tests_renaming.
  now rewrite IH.
Qed.

Local Lemma variable_threshold k n :
  (k <=? n) = (k + (n - k) =? n).
Proof.
  destruct (k <=? n) eqn:outside; symmetry.
  - apply Nat.eqb_eq. apply Nat.leb_le in outside. lia.
  - apply Nat.eqb_neq. apply Nat.leb_gt in outside. lia.
Qed.

Lemma fast_over_last_eq k t : fast_over_last k t = over_last k t.
Proof.
  unfold fast_over_last.
  destruct (k =? 0) eqn:zero.
  - apply Nat.eqb_eq in zero as ->. symmetry. apply over_last_iff.
    exists t. apply wk_zero.
  - unfold over_last, wk, unwk.
    rewrite (ren_ren _ _ (fun n => k + (n - k))) by reflexivity.
    destruct syntax_tests_renaming as (_ & terms & _).
    apply terms. exact (variable_threshold k).
Qed.

Lemma fixed_step_eq previous fuel vis hid bz t :
  fixed_step previous fuel vis hid bz t =
  (over_last (total entry_size (vis ++ hid)) t ||
    match bz with
    | Some Z =>
        let width := total entry_size vis in
        over_last width t &&
        let E := unwk width t in
        (eqtm E (core Z) || checked_value_total_b fuel previous hid Z E)
    | None => false
    end).
Proof.
  unfold fixed_step. rewrite fast_over_last_eq.
  destruct bz; [now rewrite fast_over_last_eq|reflexivity].
Qed.
