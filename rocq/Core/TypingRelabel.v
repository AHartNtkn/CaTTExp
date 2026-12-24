(* Relabelling of derivations when the ordinary typing rules and rows
   commute with the relabelling of names. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.UniverseDeclarations Core.UniverseProgramRelabel.
Import ListNotations.
Section Relabel.
Context {K L : Type} (label : K -> L) (source : table K) (target : table L).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation rdata := (relabel_data label).

Definition relabel_premise (p : premise K) : premise L :=
  match p with
  | is_ctx D => is_ctx (rctx D)
  | is_ty D A => is_ty (rctx D) (rty A)
  | is_tm D t A => is_tm (rctx D) (rtm t) (rty A)
  | is_sub D s E => is_sub (rctx D) (rsub s) (rctx E)
  end.
Definition relabel_row (r : row K) : row L :=
  {| arity := rctx (arity r); result := rty (result r);
     premises := map relabel_premise (premises r) |}.

Hypothesis rows : forall k ix r, term_rows K source k ix = Some r ->
  term_rows L target (label k) (rdata ix) = Some (relabel_row r).
Hypothesis preserves_pasting : forall D, pasting K source D = true ->
  pasting L target (rctx D) = true.
Hypothesis preserves_coherence : forall D A t u,
  coherence_case K source D A t u || operation_case K source D A t u = true ->
  coherence_case L target (rctx D) (rty A) (rtm t) (rtm u) ||
  operation_case L target (rctx D) (rty A) (rtm t) (rtm u) = true.
Hypothesis preserves_width : forall t, width L target (rtm t) = width K source t.

Local Lemma arrows_relabel A : has_arrows (rty A) = has_arrows A.
Proof. destruct A as [|? ? ? []|]; reflexivity. Qed.
Local Lemma gap_relabel A g : gap_ok (width L target) (rty A) g = gap_ok (width K source) A g.
Proof. destruct A as [|A t u h|]; cbn [relabel_ty gap_ok]; try reflexivity.
  destruct A; cbn [relabel_ty]; [now rewrite preserves_width|reflexivity..].
Qed.
Local Fixpoint pure_tm_relabel t : pure_tm (rtm t) = pure_tm t
with pure_sub_relabel s : pure_sub (rsub s) = pure_sub s.
Proof.
  - destruct t; cbn [relabel_tm pure_tm]; auto.
  - destruct s; cbn [relabel_sub pure_sub]; auto. now rewrite pure_sub_relabel, pure_tm_relabel.
Qed.
Local Lemma pure_ty_relabel A : pure_ty (rty A) = pure_ty A.
Proof.
  induction A as [|A IH t u [|g]|]; cbn [relabel_ty pure_ty]; try reflexivity.
  rewrite IH, !pure_tm_relabel. reflexivity.
Qed.
Local Lemma pure_ctx_relabel D : pure_ctx (rctx D) = pure_ctx D.
Proof. induction D; cbn [relabel_ctx pure_ctx]; [reflexivity|now rewrite IHD, pure_ty_relabel]. Qed.
Local Lemma relabel_given r :
  map relabel_premise (@given K r) = @given L (relabel_row r).
Proof. reflexivity. Qed.

Fixpoint relabel_ctx_ok G (d : ok_ctx K source G) : ok_ctx L target (rctx G)
with relabel_ty_ok G A (d : ok_ty K source G A) : ok_ty L target (rctx G) (rty A)
with relabel_tm_ok G t A (d : ok_tm K source G t A) : ok_tm L target (rctx G) (rtm t) (rty A)
with relabel_sub_ok G s D (d : ok_sub K source G s D) : ok_sub L target (rctx G) (rsub s) (rctx D)
with relabel_premise_ok p (d : ok_premise K source p) : ok_premise L target (relabel_premise p)
with relabel_all_ok ps (d : ok_all K source ps) : ok_all L target (map relabel_premise ps).
Proof.
  - destruct d; cbn [relabel_ctx]; constructor; eauto.
  - destruct d; cbn [relabel_ty].
    + constructor.
    + constructor; [now rewrite arrows_relabel|eauto..].
    + constructor; eauto.
    + constructor; [now rewrite gap_relabel|eauto..].
  - destruct d; cbn [relabel_tm].
    + apply ok_var. now rewrite relabel_lookup, e.
    + rewrite (proj1 (relabel_substitution label)).
      apply ok_coh.
      * now apply preserves_pasting.
      * now rewrite pure_ctx_relabel.
      * change (pure_ty (rty (arr A t u)) = true). now rewrite pure_ty_relabel.
      * now apply preserves_coherence.
      * now apply relabel_ctx_ok.
      * exact (relabel_ty_ok _ _ o0).
      * now apply relabel_sub_ok.
    + rewrite (proj1 (relabel_substitution label)).
      eapply ok_former with (r := relabel_row r).
      * now apply rows.
      * rewrite <- relabel_given. now apply relabel_all_ok.
      * now apply relabel_sub_ok.
  - destruct d; cbn [relabel_ctx relabel_sub]; [constructor|].
    apply ok_snoc; [now apply relabel_sub_ok|].
    rewrite <- (proj1 (relabel_substitution label)). now apply relabel_tm_ok.
  - destruct d; cbn [relabel_premise]; constructor; eauto.
  - destruct d; cbn [map]; constructor; eauto.
Qed.
End Relabel.
Print Assumptions relabel_tm_ok.

From CaTTExp Require Import Core.Kernel Core.Side Core.Multimap Core.OrdinaryHeadRelabel.
Section Ordinary.
Local Abbreviation K := (head Empty_set).
Local Abbreviation L := (head declaration_name).
Local Abbreviation label := (@ordinary_head_in declaration_name).
Context (fields : registry).
Local Abbreviation target := (declaration_table fields).
Local Lemma ordinary_pasting_preserved D :
  pasting K bare_kernel D = true ->
  pasting L target (relabel_ctx label D) = true.
Proof.
  change (is_pasting D = true -> is_pasting (relabel_ctx label D) = true).
  unfold is_pasting. now rewrite (proj1 (proj2 (proj2 (plain_relabel label)))).
Qed.
Local Lemma ordinary_coherence_preserved D A t u :
  coherence_case K bare_kernel D A t u || operation_case K bare_kernel D A t u = true ->
  coherence_case L target (relabel_ctx label D) (relabel_ty label A)
    (relabel_tm label t) (relabel_tm label u) ||
  operation_case L target (relabel_ctx label D) (relabel_ty label A)
    (relabel_tm label t) (relabel_tm label u) = true.
Proof.
  change (gray_coherence D A t u || gray_operation D A t u = true ->
    gray_coherence (relabel_ctx label D) (relabel_ty label A) (relabel_tm label t) (relabel_tm label u) ||
    gray_operation (relabel_ctx label D) (relabel_ty label A) (relabel_tm label t) (relabel_tm label u) = true).
  unfold gray_coherence, gray_operation.
  destruct (plain_relabel label) as [ty [tm [ctx _]]].
  now rewrite ctx, ty, !tm.
Qed.
Local Lemma ordinary_width_preserved t :
  width L target (relabel_tm label t) = width K bare_kernel t.
Proof.
  destruct t as [| |k ix s]; [reflexivity..|].
  destruct k; try (destruct ix; reflexivity); contradiction.
Qed.
Theorem ordinary_typing_relabel G t A :
  (forall k ix r, term_rows K bare_kernel k ix = Some r ->
    term_rows L target (label k) (relabel_data label ix) = Some (relabel_row label r)) ->
  ok_tm K bare_kernel G t A ->
  ok_tm L target (relabel_ctx label G) (relabel_tm label t) (relabel_ty label A).
Proof.
  intros rows.
  exact (relabel_tm_ok label bare_kernel target rows ordinary_pasting_preserved
    ordinary_coherence_preserved ordinary_width_preserved G t A).
Qed.
End Ordinary.
Print Assumptions ordinary_typing_relabel.
