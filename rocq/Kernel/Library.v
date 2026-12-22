From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import TypingWith CheckWith GrayMarks GrayMarksSubst Kernel.Rules Kernel.Worlds
  Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Definitions Kernel.Registry Kernel.Names.
Import ListNotations.

(* Checking a long list of opaque definitions.

   A table of definitions keeps every body with the earlier definitions
   unfolded, and [define] looks it up at each application. For a list in which
   each body uses the ones before, that is exponential. But the checker reads
   only the interface: arity, marks, result and declared verdict. Here the
   checker runs over a table of interfaces ([interfaces]). [library_registered]
   says that the real table ([library]) is then registered, so
   [kernel_conservative] applies, and [library_typed] moves a judgment to it. *)
Local Notation K := kernel_name.
Definition entry := (BinNums.positive * request kernel_names)%type.

(* The newest entry comes first. *)
Fixpoint library (es : list entry) : kernel_definitions :=
  match es with
  | [] => no_definitions
  | (key, q) :: rest => added kernel_names (library rest) (opaque key) q
  end.

Fixpoint find_entry (es : list entry) (key : BinNums.positive) : option (request kernel_names) :=
  match es with
  | [] => None
  | (other, q) :: rest => if Pos.eqb key other then Some q else find_entry rest key
  end.
(* The body is a dummy. *)
Definition interface (q : request kernel_names) : definition kernel_names :=
  {| def_arity := asked_arity _ q; def_marks := asked_marks _ q; def_result := asked_result _ q;
     def_declared := asked_declared _ q; def_body := var 0 |}.
Definition interfaces (es : list entry) : kernel_definitions := fun k =>
  match k with opaque key => option_map interface (find_entry es key) | _ => None end.

Definition check_entry (before : list entry) (e : entry) : bool :=
  negb (is_some (find_entry before (fst e))) &&
  accepts kernel_names primitive_kit reserved_name 1 (interfaces before) (snd e).
Fixpoint check_library (es : list entry) : bool :=
  match es with [] => true | e :: rest => check_library rest && check_entry rest e end.

Definition same_interface (one two : kernel_definitions) := forall k,
  option_map (def_rule kernel_names) (one k) = option_map (def_rule kernel_names) (two k).

Lemma interfaces_same es : same_interface (interfaces es) (library es).
Proof.
  induction es as [|[key q] rest IH]; intros k; [now destruct k|].
  cbn [library]. unfold added. destruct k as [p|p| |b|other]; [exact (IH (primitive p))|exact (IH (multimap p))|exact (IH slot_coh)|exact (IH (brep b))|].
  cbn [eqb_const kernel_names kernel_name_eqb]. unfold interfaces. cbn [find_entry].
  destruct (Pos.eqb other key); [reflexivity|]. exact (IH (opaque other)).
Qed.

Section Same.
Context (one two : kernel_definitions) (same : same_interface one two).

Lemma same_some k : is_some (one k) = is_some (two k).
Proof. pose proof (same k) as eq. now destruct (one k), (two k). Qed.
Lemma same_rules k ix r : rule_of (kernel_formers one) k ix = Some r -> rule_of (kernel_formers two) k ix = Some r.
Proof.
  cbn [kernel_formers with_definitions rule_of]. unfold rule_with. pose proof (same k) as eq.
  destruct (one k), (two k); try discriminate; [|exact (fun found => found)].
  cbn [option_map] in eq. injection eq as eq. destruct ix; [|discriminate..]. intros [= <-].
  unfold def_rule. congruence.
Qed.
Lemma same_kernel : kernel_le kernel_names (kernel_formers one) (kernel_formers two).
Proof. apply plain_grows; [reflexivity|exact same_rules|apply hook_le_refl]. Qed.

Lemma same_typed ms G t A : kernel_typed one ms G t A -> kernel_typed two ms G t A.
Proof.
  intros d. destruct (fitting_top kernel_names ms G) as [wide good].
  apply (ok_tm_mono kernel_names _ _ same_kernel primitive_stable _ _ _ _ d); [exact wide|now apply world_le_refl].
Qed.
Lemma same_judge ms G t : verdict_le (judge_term one ms G t) (judge_term two ms G t).
Proof.
  destruct (fitting_top kernel_names ms G) as [wide good].
  apply (proj1 (proj2 (judge_mono kernel_names _ _ same_kernel primitive_stable))). now apply world_le_refl.
Qed.

Lemma same_covered :
  (forall A, covered_ty kernel_names reserved_name one A = covered_ty kernel_names reserved_name two A) /\
  (forall t, covered_tm kernel_names reserved_name one t = covered_tm kernel_names reserved_name two t) /\
  (forall G, covered_ctx kernel_names reserved_name one G = covered_ctx kernel_names reserved_name two G) /\
  (forall s, covered_sub kernel_names reserved_name one s = covered_sub kernel_names reserved_name two s) /\
  (forall ix, covered_data kernel_names reserved_name one ix = covered_data kernel_names reserved_name two ix).
Proof.
  apply syntax_data_ind; simpl; intros; unfold known; rewrite ?same_some; congruence.
Qed.
End Same.

Lemma verdict_includes actual expected : verdict_le expected actual -> includes_verdict actual expected = true.
Proof.
  unfold includes_verdict, verdict_le, bool_implies. intros [invertible pseudo].
  destruct (jinv expected), (jps expected); cbn; rewrite ?invertible, ?pseudo; reflexivity.
Qed.

Theorem library_registered es : check_library es = true -> kernel_registered (library es).
Proof.
  induction es as [|[key q] rest IH]; [intros _; apply nothing_defined|].
  cbn [check_library]. intros both. apply andb_true_iff in both as [before here]. specialize (IH before).
  unfold check_entry in here. cbn [fst snd] in here. unfold accepts in here. rewrite !andb_true_iff in here.
  destruct here as [fresh [ctx_ok [ty_ok [typed marked]]]].
  pose proof (interfaces_same rest) as same.
  destruct (same_covered _ _ same) as [tys [_ [ctxs _]]]. rewrite ctxs in ctx_ok. rewrite tys in ty_ok.
  apply type_matches_sound, infer_kernel_sound in typed.
  pose proof (same_typed _ _ same _ _ _ _ typed) as real.
  pose proof (fst (kernel_typed_decided _ _ _ _ _) real) as enough. set (fuel := kernel_fuel _ _) in enough.
  apply includes_verdict_sound in marked.
  pose proof (verdict_trans _ _ _ marked (same_judge _ _ same _ _ _)) as marks_ok.
  apply (define_one kernel_names primitive_kit reserved_name fuel (library rest) (opaque key) q); [exact IH|].
  unfold define. assert (free : is_some (library rest (opaque key)) = false).
  { rewrite <- (same_some _ _ same). cbn [interfaces]. now destruct (find_entry rest key). }
  rewrite free. unfold accepts. rewrite ctx_ok, ty_ok.
  change (infer_kernel _ _ fuel _ _ _) with (infer_term fuel (library rest) (asked_marks _ q) (asked_arity _ q) (asked_body _ q)).
  rewrite enough. rewrite type_matches_refl by exact kernel_name_eqb_refl.
  pose proof (verdict_includes _ _ marks_ok) as included.
  change (kernel_judge _ _ _ _ _) with (judge_term (library rest) (asked_marks _ q) (asked_arity _ q) (asked_body _ q)).
  now rewrite included.
Qed.

Theorem library_typed es ms G t A : kernel_typed (interfaces es) ms G t A -> kernel_typed (library es) ms G t A.
Proof. apply same_typed, interfaces_same. Qed.
Theorem library_judge es ms G t : verdict_le (judge_term (interfaces es) ms G t) (judge_term (library es) ms G t).
Proof. apply same_judge, interfaces_same. Qed.

(* A list grows without changing what is there. *)
Lemma check_newer newer es : check_library (newer ++ es) = true -> check_library es = true.
Proof.
  induction newer as [|e newer IH]; [exact (fun yes => yes)|]. cbn [app check_library].
  intros both. apply andb_true_iff in both as [before _]. exact (IH before).
Qed.
Lemma find_newer newer es key q : check_library (newer ++ es) = true ->
  find_entry es key = Some q -> find_entry (newer ++ es) key = Some q.
Proof.
  induction newer as [|[other r] newer IH]; [exact (fun _ found => found)|]. cbn [app check_library find_entry].
  intros both found. apply andb_true_iff in both as [before here]. specialize (IH before found).
  destruct (Pos.eqb key other) eqn:same; [|exact IH]. apply Pos.eqb_eq in same. subst other.
  unfold check_entry in here. cbn [fst] in here. rewrite IH in here. discriminate.
Qed.
Lemma newer_kernel newer es : check_library (newer ++ es) = true ->
  kernel_le kernel_names (kernel_formers (interfaces es)) (kernel_formers (interfaces (newer ++ es))).
Proof.
  intros checked. apply plain_grows; [reflexivity| |apply hook_le_refl]. intros k ix r.
  cbn [kernel_formers with_definitions rule_of]. unfold rule_with, interfaces.
  destruct k as [p|p| |b|key]; try exact (fun found => found).
  destruct (find_entry es key) as [q|] eqn:found; [|now destruct ix].
  now rewrite (find_newer newer es key q checked found).
Qed.

(* Replacing a definition by its body at one occurrence *)
Theorem instance_typed newer key q rest ms G s A : let es := newer ++ (key, q) :: rest in
  check_library es = true -> kernel_typed (interfaces es) ms G (former (opaque key) d_nil s) A ->
  kernel_typed (interfaces es) ms G (subst_tm K (asked_body _ q) s) A *
  verdict_le (asked_declared _ q) (judge_term (interfaces es) ms G (subst_tm K (asked_body _ q) s)).
Proof.
  intros es checked d.
  assert (found : find_entry es key = Some q).
  { apply find_newer; [exact checked|]. cbn [find_entry]. now rewrite Pos.eqb_refl. }
  assert (parts : (A = subst_ty (asked_result _ q) s) *
    ok_sub kernel_names (kernel_formers (interfaces es)) (kernel_world ms G) G s (asked_arity _ q) (asked_marks _ q)).
  { inversion d as [| |? ? ? r ? at_key args _]; subst. apply head_rule in at_key.
    cbn [kernel_formers with_definitions rule_of] in at_key. unfold rule_with, interfaces in at_key.
    rewrite found in at_key. injection at_key as <-. split; [reflexivity|exact args]. }
  destruct parts as [-> args].
  pose proof (check_newer newer _ checked) as below. cbn [check_library] in below.
  apply andb_true_iff in below as [before here]. unfold check_entry, accepts in here. cbn [fst snd] in here.
  rewrite !andb_true_iff in here. destruct here as [_ [_ [_ [typed marked]]]].
  apply type_matches_sound, infer_kernel_sound in typed. apply includes_verdict_sound in marked.
  assert (whole : check_library ((newer ++ [(key, q)]) ++ rest) = true) by (rewrite <- app_assoc; exact checked).
  pose proof (newer_kernel _ rest whole) as grows. rewrite <- app_assoc in grows. cbn [app] in grows.
  pose proof (fitting_top kernel_names ms G) as fits.
  split.
  - exact (ok_tm_subst kernel_names _ _ grows primitive_stable _ _ _ _ typed _ _ _ fits
      (plain_moves kernel_names (kernel_formers (interfaces rest)) eq_refl _ _ _ _ _ _) args).
  - eapply verdict_trans; [exact marked|].
    exact (judge_subst kernel_names _ _ grows primitive_stable _ _ _ _ _
      (substitution_carries kernel_names _ _ _ _ _ _ fits args) args
      (plain_moves kernel_names (kernel_formers (interfaces rest)) eq_refl _ _ _ _ _ _) _ _ typed).
Qed.
