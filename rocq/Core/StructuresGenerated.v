(* The universal data of an ordinary first or last signature are typed.
   At each entry the result only depends on the generators already typed
   in the preceding entries. The whole generating substitution is what the
   ordinary rows display, so extending it does not change those types. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Brep
  Core.StructureNames Core.Structures Core.BrepNatural Core.Desc Core.Kernel Core.StructuresGrpd.
From CaTTExp Require Core.Telescope.
Import ListNotations.

Section Generators.
Context {K : Type} (T : table K) (st : st_name -> K).
Context (first : bool) (q : nat) (E : Ctx K) (ix : Data K).
Local Abbreviation G := (Brep.take q E).
Local Abbreviation gs := (gen_sub st first q ix E).
Local Abbreviation next := (fun s j => sub_extend s (gen_term st first q ix E j)).
Definition prefix_generators n := fold_left next (seq q n) (ids q).

Lemma generating_length s js : sub_len (fold_left next js s) = sub_len s + length js.
Proof.
  revert s. induction js as [|j js IH]; intros s; cbn [fold_left length]; [lia|].
  rewrite IH. cbn [sub_len]. lia.
Qed.

Lemma generators_preserve_previous s js A :
  ty_in (sub_len s) A = true ->
  subst_ty A (fold_left next js s) = subst_ty A s.
Proof.
  revert s. induction js as [|j js IH]; intros s scope; [reflexivity|].
  cbn [fold_left]. rewrite IH.
  - now apply (proj1 unused).
  - cbn [sub_len]. exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ scope).
Qed.

Lemma prefix_generators_result n A :
  n <= len E - q -> ty_in (q + n) A = true ->
  subst_ty A gs = subst_ty A (prefix_generators n).
Proof.
  intros range scope. unfold gen_sub.
  replace (len E - q) with (n + (len E - q - n)) by lia.
  rewrite seq_app, fold_left_app. fold (prefix_generators n).
  apply generators_preserve_previous.
  unfold prefix_generators. now rewrite generating_length, ids_len, length_seq.
Qed.

Definition generating_head j (A : Ty K) :=
  st (mk_st (match A with star => s_form | _ => s_gen end) first q j).

Hypothesis wellformed_signature : ok_ctx K T E.
Hypothesis parameter_bound : q <= len E.
Hypothesis generating_row : forall j A, q <= j -> lookup E j = Some A ->
  term_rows K T (generating_head j A) ix =
     Some (mk_row [is_ctx E] G (subst_ty A gs)).

Lemma lookup_at_entry (D : Ctx K) n : n < len D -> exists A, lookup D n = Some A.
Proof.
  revert n. induction D as [|D IH B]; intros n below; cbn [len lookup] in *; [lia|].
  destruct (Nat.eqb_spec n (len D)); [eauto|]. apply IH. lia.
Qed.

Theorem prefix_generators_typed n :
  n <= len E - q -> ok_sub K T G (prefix_generators n) (Brep.take (q + n) E).
Proof.
  pose proof (Desc.take_ok T q E wellformed_signature) as parameters.
  induction n as [|n IH]; intros range.
  - rewrite Nat.add_0_r. cbn [prefix_generators seq fold_left].
    replace (@ids K q) with (@ids K (len G)) by (now rewrite BrepNatural.take_len).
    apply ids_into; auto.
  - assert (range_n : n <= len E - q) by lia.
    destruct (lookup E (q + n)) as [A|] eqn:entry.
    2: { exfalso. destruct (lookup_at_entry E (q + n) ltac:(lia)) as [B found].
         congruence. }
    replace (q + S n) with (S (q + n)) by lia.
    rewrite (Desc.take_next _ _ _ entry).
    unfold prefix_generators at 1. rewrite seq_S, fold_left_app.
    cbn [fold_left]. fold (prefix_generators n).
    apply ok_snoc; [exact (IH range_n)|].
    pose proof (Desc.take_ok T (S (q+n)) E wellformed_signature) as through_entry.
    rewrite (Desc.take_next _ _ _ entry) in through_entry.
    inversion through_entry as [|D B wf typed]; subst D B.
    pose proof (lookup_in E _ _ (ctx_scope K T _ wellformed_signature) entry) as scoped.
    pose proof (ty_subst K T _ _ _ (IH range_n) (ctx_scope K T _ wf) _ typed) as result_ok.
    assert (term_shape : gen_term st first q ix E (q+n) =
        former (generating_head (q+n) A) ix (ids q)).
    { unfold gen_term, generating_head. rewrite entry. now destruct A. }
    rewrite term_shape, <- (prefix_generators_result n A range_n scoped).
    assert (args : ok_sub K T G (ids q) G).
    { replace (@ids K q) with (@ids K (len G)) by (now rewrite BrepNatural.take_len).
      apply ids_into; auto. }
    rewrite <- (proj1 (subst_ids (K := K) q) (subst_ty A gs)).
    eapply ok_former with (r := mk_row [is_ctx E] G (subst_ty A gs)).
    + exact (generating_row (q+n) A ltac:(lia) entry).
    + constructor.
      * constructor; [exact parameters|].
        rewrite (prefix_generators_result _ _ range_n scoped). exact result_ok.
      * constructor; [now constructor|constructor].
    + exact args.
Qed.

Theorem signature_generators_typed : ok_sub K T G gs E.
Proof.
  pose proof (prefix_generators_typed (len E - q) (Nat.le_refl _)) as typed.
  replace (q + (len E - q)) with (len E) in typed by lia.
  rewrite (Telescope.take_all (len E) E (Nat.le_refl _)) in typed. exact typed.
Qed.
End Generators.

Section OrdinaryGenerators.
Context {N : Type} (eq : N -> N -> bool)
  (eq_sound : forall a b, eq a b = true -> a = b).
Local Abbreviation K := (head N).
Local Abbreviation T := (kernel eq eq_sound).
Local Abbreviation st := (@structure N).

Local Abbreviation cell := (@rule N).
Local Abbreviation mm := (@multimap N).
Local Abbreviation same := (same_head eq).

Lemma ordinary_generator_rows first q ix (E : Ctx K) :
  structure_sig st cell same mm first q ix = Some E ->
  forall head, grpd_rows st cell same mm head ix = st_rows st cell same mm head ix.
Proof.
  intros read head.
  destruct ix as [|D labels rest|A rest|a rest|s rest]; try discriminate.
  destruct labels as [|label labels]; [|discriminate].
  destruct rest; try discriminate; reflexivity.
Qed.

Theorem ordinary_signature_generators_typed first q ix (E : Ctx K) :
  structure_sig st cell same mm first q ix = Some E ->
  q <= len E ->
  ok_ctx K T E ->
  ok_sub K T (Brep.take q E) (gen_sub st first q ix E) E.
Proof.
  intros read bound formed.
  apply signature_generators_typed; [exact formed|exact bound|].
  intros j A past found.
  assert (allowed : Nat.leb q j = true) by now apply Nat.leb_le.
  unfold generating_head.
  cbn [term_rows kernel kernel_rows].
  rewrite (ordinary_generator_rows _ _ _ _ read).
  destruct A;
    cbn [Structures.st_rows s_kind s_first s_q s_i];
    rewrite read; unfold sort_entry, op_entry; rewrite allowed, found; reflexivity.
Qed.
End OrdinaryGenerators.
Print Assumptions ordinary_signature_generators_typed.
