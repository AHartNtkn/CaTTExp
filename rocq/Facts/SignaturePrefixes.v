(* The initial signatures used in the types of morphism components. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import Presupposition.

Local Lemma star_boundary_first bs T S_ :
  fold_left (fun A ab => eqT A (fst ab) (snd ab)) (first_star_faces bs) T =
  fst (star_boundary_types T S_ bs).
Proof.
  revert bs T S_.
  fix IH 1.
  intros [|a [|b bs]] T S_; try reflexivity.
  cbn [first_star_faces fold_left star_boundary_types].
  apply IH.
Qed.

Lemma star_first_type_correct F G bs :
  star_first_type F G (first_star_faces bs) = fst (star_types F G bs).
Proof.
  unfold star_first_type, star_types.
  destruct (star_ends F G).
  apply star_boundary_first.
Qed.

Lemma first_part_type es e : part_ty es (first_part e) 0 = part_ty es e 0.
Proof.
  destruct e; try reflexivity.
  cbn [first_part part_ty].
  rewrite star_first_type_correct.
  now destruct (star_types F G bs), (star_ends F G).
Qed.

Lemma first_part_sources es e : part_sources es (first_part e) 0 = part_sources es e 0.
Proof. now destruct e. Qed.

(* The general component rule handles entries with at most two morphism parts. *)
Lemma cut_width es e j :
  mor_size e <= 2 -> j < mor_size e ->
  total entry_size (cut e j es) = j + total entry_size es /\
  total mor_size (cut e j es) = j + total mor_size es.
Proof.
  destruct e; destruct j as [|[|j]]; cbn [mor_size] in *; intros bound index;
    try lia; split; reflexivity.
Qed.

Lemma cut_context es e j :
  mor_size e <= 2 -> j < mor_size e ->
  sg_ctx (cut e j es) = skipn (entry_size e - j) (sg_ctx (e :: es)).
Proof.
  intros bound index.
  destruct e; cbn [mor_size] in *; destruct j as [|[|j]]; try lia;
    try match goal with k : kind, bs : list (tm * tm) |- _ => destruct k, bs end;
    cbn [cut sg_ctx first_part entry_size seq rev map app Nat.sub skipn];
    try reflexivity.
  all: apply f_equal2; [|reflexivity];
    match goal with |- _ = part_ty ?xs ?x 0 => exact (first_part_type xs x) end.
Qed.

Lemma first_part_entry_ok vis hid bz es e :
  entry_ok AnySignature vis hid bz es e ->
  entry_ok AnySignature vis hid bz es (first_part e).
Proof.
  intros ok.
  inversion ok; subst; cbn [first_part]; try exact ok.
  - eapply ok_over_value_first; eauto.
  - eapply ok_over_cell_first; eauto.
    match goal with earlier : Forall _ (_ :: _) |- _ => now inversion earlier end.
  - eapply ok_star_cell_first; eauto.
    match goal with source_ok : AnySignature <> LastOnly -> _ |- _ =>
      apply source_ok; discriminate end.
Qed.

(* A proper cut can lose the projection only at the initial carrier. *)
Local Lemma over_core_tail Z e es :
  over_core Z (e :: es) -> over_core Z es \/ es = [carrier].
Proof.
  unfold over_core. cbn [rev].
  destruct (rev es) as [|a [|b rest]] eqn:ends; cbn [app].
  - destruct e; cbn; tauto.
  - intro valid. destruct a; try contradiction.
    right.
    apply (f_equal (@rev entry)) in ends. now rewrite rev_involutive in ends.
  - intro valid. left. destruct a; exact valid.
Qed.

Local Lemma over_core_first_part Z e es :
  over_core Z (e :: es) -> over_core Z (first_part e :: es).
Proof.
  unfold over_core. cbn [rev].
  destruct (rev es) as [|a [|b rest]]; cbn [app].
  - destruct e; cbn [first_part]; tauto.
  - intro valid. destruct a; try exact valid.
    all: destruct e; exact valid.
  - intro valid. destruct a; exact valid.
Qed.

Lemma cut_signature d es e j :
  mor_size e <= 2 -> j < mor_size e ->
  any_signature (Sg d (e :: es)) -> any_signature (Sg d (cut e j es)).
Proof.
  intros bound index [entries_ok full].
  change (Forall full_entry es) in full.
  assert (j <= 1) by lia.
  destruct j as [|[|j]]; try lia.
  - split; [|destruct es; [exact I|now inversion full]].
    destruct entries_ok as [ordinary | [Z [slice core_base]]].
    + left. now inversion ordinary.
    + destruct (over_core_tail Z e es core_base) as [base_tail | ->].
      * right. exists Z. split; [now inversion slice|exact base_tail].
      * left. apply more_entries; [constructor|now apply ok_carrier].
  - split; [|exact full].
    destruct entries_ok as [ordinary | [Z [slice core_base]]].
    + left. inversion ordinary; subst. constructor; [assumption|now apply first_part_entry_ok].
    + right. exists Z. split; [|now apply over_core_first_part].
      inversion slice; subst. constructor; [assumption|now apply first_part_entry_ok].
Qed.

Lemma sliced_full_entries hid Z vis es :
  sliced hid Z vis es -> Forall full_entry es.
Proof.
  induction 1; try (repeat constructor; assumption).
  - destruct H0 as [->|[r ->]]; repeat constructor; assumption.
  - destruct e; try contradiction; now constructor.
Qed.

Lemma cut_entry_premises Γ es e j :
  List.incl (entry_premises Γ (cut e j es)) (entry_premises Γ (e :: es)).
Proof.
  destruct j as [|[|j]].
  - cbn [cut entry_premises].
    intros p in_tail. apply in_or_app. right. now apply in_or_app; right.
  - destruct e; cbn [cut first_part]; try apply incl_refl.
    cbn [entry_premises entry_families families_ok inverse_ok flat_map app].
    intros p in_tail. apply in_or_app. now right.
  - apply incl_refl.
Qed.

Local Lemma first_star_faces_scoped n bs :
  scoped_faces scoped_tm n bs -> scoped_faces scoped_tm n (first_star_faces bs).
Proof.
  revert bs.
  fix IH 1.
  intros [|[a c] [|[b d] bs]]; try (intros; exact I).
  intros [[ha _] [[hb _] tail]].
  exact (conj (conj ha hb) (IH bs tail)).
Qed.

Lemma cut_scoped n d es e j :
  scoped_sg n (Sg d (e :: es)) -> scoped_sg n (Sg d (cut e j es)).
Proof.
  intros [head tail].
  destruct j as [|[|j]]; [exact tail| |now split].
  split; [|exact tail].
  destruct e; cbn [first_part scoped_entry] in *; try tauto.
  destruct head as (scope_F & scope_G & faces).
  repeat split; try assumption.
  now apply first_star_faces_scoped.
Qed.

Lemma cut_signature_premises Σ Γ d es e j :
  mor_size e <= 2 -> j < mor_size e ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (e :: es))) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d (cut e j es))).
Proof.
  intros bound index checked.
  cbn [sg_ok entries] in checked |- *.
  inversion checked as [|? ? formed extras]; subst.
  constructor.
  - change (derivable Σ (j_ctx (sg_ctx (cut e j es) ++ Γ))).
    change (derivable Σ (j_ctx (sg_ctx (e :: es) ++ Γ))) in formed.
    rewrite (cut_context es e j bound index).
    set (k := entry_size e - j).
    set (Δ := sg_ctx (e :: es)) in *.
    apply context_suffix with (Δ := firstn k Δ).
    now rewrite app_assoc, firstn_skipn.
  - change (Forall (derivable Σ) (entry_premises Γ (cut e j es))).
    change (Forall (derivable Σ) (entry_premises Γ (e :: es))) in extras.
    rewrite Forall_forall in extras |- *.
    intros J member. apply extras.
    now apply (cut_entry_premises Γ es e j).
Qed.
