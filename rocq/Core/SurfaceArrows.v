(* The clause of T_≈ about words of arrows is stated in the raw syntax of Surface/Words.v
   (Core/Words.v, [in_cell]). Read back into the core, such words and their equality are
   words of SortedWords.v and their equality ([out_equal]). So equal words of arrows have
   one value too ([arrow_words_value]).

   The reading [out_ty] forgets the difference between → and ≡ at the levels of a type,
   and the gap of a cell between maps (Syntax.v, arrg), which do not matter for values. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Dag Core.Contract Core.ContractDeep Core.ContractOrder Core.Raise Core.Words Core.SortedWords Core.SortedComposites Core.SortedTyped.
From CaTTExp Require Surface.Words Surface.WordTerms.
From CaTTExp Require Import Surface.Values Core.SurfaceValue Core.SurfaceSound Core.SurfaceComposites Core.SurfaceWords.
Import ListNotations.

Section Out.
Context {K : Type}.
Local Abbreviation N := (name K).
Local Abbreviation E := Empty_set.
(* The inverse of the reading of Core/Words.v *)
Fixpoint un_ty (A : Old.Ty N) : Ty K := match A with
  | Old.star => star
  | Old.arr B t u => match t with Old.former eqv_name _ (Old.sub_extend _ t') => eqv (un_ty B) (un_tm t') (un_tm u)
      | Old.former (gap_name g) _ (Old.sub_extend _ t') => arrg (un_ty B) (un_tm t') (un_tm u) (S g) | _ => arr (un_ty B) (un_tm t) (un_tm u) end end
with un_tm (t : Old.Tm N) : Tm K := match t with
  | Old.var i => var i | Old.coh D A s => coh (un_ctx D) (un_ty A) (un_sub s)
  | Old.former (term_name k ix) _ s => former k ix (un_sub s) | _ => coh empty star sub_empty end
with un_ctx (G : Old.Ctx N) : Ctx K := match G with Old.empty => empty | Old.extend G A => extend (un_ctx G) (un_ty A) end
with un_sub (s : Old.Sub N) : Sub K := match s with Old.sub_empty => sub_empty | Old.sub_extend s t => sub_extend (un_sub s) (un_tm t) end.
Lemma un_in : (forall A : Ty K, un_ty (in_ty A) = A) /\ (forall t : Tm K, un_tm (in_tm t) = t) /\ (forall G : Ctx K, un_ctx (in_ctx G) = G) /\ (forall s : Sub K, un_sub (in_sub s) = s) /\ (forall d : Data K, True).
Proof.
  apply syntax_data_ind; auto; cbn.
  - intros A IA t It u Iu [|g]; cbn; rewrite IA, Iu; [destruct t; cbn [in_tm] in *; now rewrite It|now rewrite It].
  - intros A -> t -> u ->. reflexivity.
  - intros D -> A -> s ->. reflexivity.
  - intros k ix _ s ->. reflexivity.
  - intros G -> A ->. reflexivity.
  - intros s -> t ->. reflexivity.
Qed.
(* The reading that commutes with substitution: it drops the marks *)
Fixpoint out_tm (t : Old.Tm N) : Tm K := match t with
  | Old.var i => var i | Old.coh D A s => coh (un_ctx D) (un_ty A) (out_sub s)
  | Old.former (term_name k ix) _ s => former k ix (out_sub s)
  | Old.former eqv_name _ (Old.sub_extend _ t) => out_tm t | Old.former (gap_name _) _ (Old.sub_extend _ t) => out_tm t | _ => coh empty star sub_empty end
with out_sub (s : Old.Sub N) : Sub K := match s with Old.sub_empty => sub_empty | Old.sub_extend s t => sub_extend (out_sub s) (out_tm t) end.
Fixpoint out_ty (A : Old.Ty N) : Ty K := match A with Old.star => star | Old.arr B t u => arr (out_ty B) (out_tm t) (out_tm u) end.
Definition out_cell (c : @W.cell N) : @Words.cell K := (out_ty (fst c), out_tm (snd c)).
Lemma out_last c : Cells.last_gaps (fst (out_cell c)) = true.
Proof. destruct c as [A x]. cbn [fst out_cell]. induction A as [|B IH t u]; [reflexivity|exact IH]. Qed.
Lemma out_in_tm : (forall t : Tm K, out_tm (in_tm t) = t) /\ (forall s : Sub K, out_sub (in_sub s) = s).
Proof.
  pose proof (syntax_ind K (fun _ => True) (fun t => out_tm (in_tm t) = t) (fun s => out_sub (in_sub s) = s)) as all. split; apply all; auto; cbn.
  all: try (intros D A s ->; now rewrite (proj1 (proj2 (proj2 un_in))), (proj1 un_in)).
  all: try (intros k ix s ->; reflexivity).
  all: intros s -> t ->; reflexivity.
Qed.
Lemma out_in_ty (A : Ty K) : out_ty (in_ty A) = flat_ty A.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; [reflexivity|..]; now rewrite IH, !(proj1 out_in_tm). Qed.
Lemma out_in (c : @Words.cell K) : out_cell (in_cell c) = (flat_ty (fst c), snd c).
Proof. unfold out_cell, in_cell. cbn. now rewrite out_in_ty, (proj1 out_in_tm). Qed.
Lemma out_sub_len s : sub_len (out_sub s) = Old.sub_len N s. Proof. induction s; cbn; auto. Qed.
Lemma out_sub_lookup s i : out_tm (Old.sub_lookup N s i) = sub_lookup (out_sub s) i.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. rewrite out_sub_len. now destruct (Nat.eqb i (Old.sub_len N s)). Qed.
Lemma out_subst : (forall t s, out_tm (Old.subst_tm N t s) = subst_tm (out_tm t) (out_sub s)) /\ (forall r s, out_sub (Old.compose N r s) = compose (out_sub r) (out_sub s)).
Proof.
  pose proof (Old.syntax_data_ind N (fun _ => True) (fun t => forall s, out_tm (Old.subst_tm N t s) = subst_tm (out_tm t) (out_sub s)) (fun _ => True)
    (fun r => (forall s, out_sub (Old.compose N r s) = compose (out_sub r) (out_sub s))) (fun _ => True)) as all.
  split; apply all; clear all; auto; cbn.
  all: try (intros; apply out_sub_lookup).
  all: try (intros D _ A _ s IH r; now rewrite IH).
  all: try (intros [|k ix|g] d _ s IH r; [|now rewrite IH|]; specialize (IH r); destruct s as [|s t]; cbn in *; [reflexivity|congruence|reflexivity|congruence]).
  all: intros s IH t It r; now rewrite IH, It.
Qed.
Lemma out_ty_subst A s : out_ty (Old.subst_ty A s) = subst_ty (out_ty A) (out_sub s).
Proof. induction A as [|B IH t u]; cbn; [reflexivity|]. now rewrite IH, !(proj1 out_subst). Qed.
Lemma out_dim A : dim (out_ty A) = Old.dim N A. Proof. induction A; cbn; auto. Qed.
Lemma out_cdim c : Words.cdim (out_cell c) = W.cdim c. Proof. apply out_dim. Qed.
Lemma out_tower c : tower (out_cell c) = map out_tm (W.tower c).
Proof.
  assert (b : forall A, boundary (out_ty A) = map out_tm (W.boundary A)) by (induction A as [|B IH t u]; cbn; [reflexivity|]; now rewrite IH, map_app).
  unfold tower, W.tower. cbn. now rewrite b, map_app.
Qed.
Lemma out_list ts s : out_sub (W.of_list ts s) = of_list (map out_tm ts) (out_sub s).
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. exact (IH (Old.sub_extend s t)). Qed.
Lemma flat_lift (A : Old.Ty E) : flat_ty (lift_ty (K := K) A) = lift_ty A.
Proof. induction A as [|B IH t u]; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma sort_out A : sort (out_ty A) = S (Old.dim N A).
Proof. induction A as [|B IH t u]; cbn; [reflexivity|]. now rewrite out_dim. Qed.
Context (rule : coh_name -> K).
Lemma arrow_glued k p q : k < p -> k < q -> glued (S (Nat.max p q)) k p q = lift_ctx (K := K) (W.glued k p q).
Proof. intros lt lt'. rewrite (raised_glued rule). apply lift_glued; lia. Qed.
Lemma arrow_type k p q : k < p -> k < q -> SortedWords.glued_type rule (S (Nat.max p q)) k p q = lift_ty (W.glued_type k p q).
Proof. intros lt lt'. rewrite raised_type by assumption. apply lift_composite; lia. Qed.
(* The composites, the identities and the faces are those of SortedWords.v *)
Theorem out_comp k c d : k < W.cdim c -> k < W.cdim d -> out_cell (W.comp k c d) = SortedWords.join rule k (out_cell c) (out_cell d).
Proof.
  intros lt lt'. unfold SortedWords.join. cbv zeta. rewrite !out_cdim. set (p := W.cdim c) in *. set (q := W.cdim d) in *.
  assert (m : (if p <? q then sort (fst (out_cell d)) else sort (fst (out_cell c))) = S (Nat.max p q)).
  { cbn [out_cell fst]. rewrite !sort_out. change (Old.dim N (fst c)) with p. change (Old.dim N (fst d)) with q. destruct (Nat.ltb_spec p q); lia. }
  rewrite m, arrow_type by assumption. unfold SortedWords.composite, SortedWords.head. rewrite (proj2 (Nat.leb_gt _ _)) by lia. rewrite arrow_type, arrow_glued by assumption.
  assert (s : glue_sub k (tower (out_cell c)) (tower (out_cell d)) = out_sub (W.glue_sub k (W.tower c) (W.tower d))) by (unfold glue_sub, W.glue_sub; now rewrite !out_tower, out_list, map_app, skipn_map).
  rewrite s. unfold W.comp, out_cell. cbv zeta. cbn [fst snd]. fold p q. rewrite out_ty_subst. cbn [out_tm].
  unfold W.glued_type. rewrite <- (over_composite (K := K)), <- (over_glued (K := K)). unfold over_ty, over_ctx. now rewrite out_in_ty, flat_lift, (proj1 un_in), (proj1 (proj2 (proj2 un_in))).
Qed.
Lemma out_one c : out_cell (W.one c) = one (out_cell c).
Proof.
  unfold one, W.one, out_cell at 1. cbv zeta. rewrite out_cdim. cbn [fst snd]. rewrite out_ty_subst, out_list, <- out_tower. cbn [out_tm out_sub].
  rewrite <- (over_unit (K := K)), <- (over_disk (K := K)). unfold over_ty, over_ctx. rewrite out_in_ty, flat_lift, (proj1 un_in), (proj1 (proj2 (proj2 un_in))), out_list, <- out_tower. reflexivity.
Qed.
Lemma out_face l k c : k < W.cdim c -> out_cell (W.face l k c) = SortedWords.face l k (out_cell c).
Proof.
  intros lt. rewrite WT.face_edges by exact lt. unfold SortedWords.face. rewrite out_cdim. generalize (W.cdim c - k). clear lt. intros n.
  assert (step : forall c, out_cell (WT.edge l c) = end_ l (out_cell c)) by (intros [[|B a b] x]; try reflexivity; destruct l; reflexivity).
  revert c. induction n as [|n IH]; intros c; [reflexivity|]. cbn [WT.edges]. rewrite IH, step. symmetry. apply Nat.iter_succ_r.
Qed.
Lemma out_composable k c d : SortedWords.composable k (out_cell c) (out_cell d) <-> W.composable k c d.
Proof. unfold SortedWords.composable, W.composable. now rewrite !out_cdim. Qed.
Lemma out_law c d : W.law c d -> law rule (out_cell c) (out_cell d).
Proof.
  intros l. destruct l as [k c d e cd de l r|k c ok|k c ok|k c d cd ok le|k c d cd ok le|k f a b pos one_ ab|k f a b pos one_ ab].
  - pose proof cd as (? & ? & _). pose proof de as (? & ? & _). pose proof l as (? & ? & _). pose proof r as (? & ? & _). apply out_composable in cd, de, l, r. rewrite !out_comp in * by assumption. now apply law_assoc.
  - pose proof ok as (? & ? & _). apply out_composable in ok. rewrite out_comp, out_one, out_face in * by assumption. now apply (law_unit_left rule true).
  - pose proof ok as (? & ? & _). apply out_composable in ok. rewrite out_comp, out_one, out_face in * by assumption. now apply (law_unit_right rule true).
  - pose proof ok as (? & ? & _). pose proof cd as (? & ? & _). apply out_composable in ok, cd. rewrite out_one, !out_comp, out_one in * by assumption. apply (law_whisker_right rule true); auto using out_last. now rewrite !out_cdim.
  - pose proof ok as (? & ? & _). pose proof cd as (? & ? & _). apply out_composable in ok, cd. rewrite out_one, !out_comp, out_one in * by assumption. apply (law_whisker_left rule true); auto using out_last. now rewrite !out_cdim.
  - pose proof ab as (? & ? & _). apply out_composable in ab. rewrite !out_comp by (rewrite ?W.cdim_comp; lia). apply law_distribute_left; auto. now rewrite out_cdim.
  - pose proof ab as (? & ? & _). apply out_composable in ab. rewrite !out_comp by (rewrite ?W.cdim_comp; lia). apply law_distribute_right; auto. now rewrite out_cdim.
Qed.
Lemma flat_len (G : Ctx K) : len (flat_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Lemma flat_lookup (G : Ctx K) i : lookup (flat_ctx G) i = option_map flat_ty (lookup G i).
Proof. induction G as [|G IH A]; cbn; [reflexivity|]. rewrite flat_len. now destruct (Nat.eqb i (len G)). Qed.
Lemma out_word G c : W.word (W.variable (in_ctx G)) c -> word rule (flat_ctx G) (out_cell c).
Proof.
  induction 1 as [[A t] (i & e & found)|c w IH|k c d on w IH w' IH'].
  - cbn [fst snd] in *. subst t. unfold out_cell. cbn [fst snd out_tm]. apply word_variable. rewrite flat_lookup. rewrite in_lookup in found. destruct (lookup G i) as [B|]; [|discriminate]. cbn in *. injection found as <-. now rewrite out_in_ty.
  - rewrite out_one. now apply (word_unit rule _ true).
  - pose proof on as (? & ? & _). rewrite out_comp by assumption. apply word_join; auto. now apply out_composable.
Qed.
Theorem out_equal G (ok : W.cell -> Prop) c d : W.word_eq (W.variable (in_ctx G)) ok c d -> word_eq rule (flat_ctx G) (fun x => exists c, x = out_cell c /\ ok c) (out_cell c) (out_cell d).
Proof.
  induction 1 as [c w o|c d _ IH|c d e _ IH _ IH'|c d wc wd oc od l|c d _ IH oc od|k c d c' d' on on' oc od _ IH _ IH'].
  - apply eq_refl_; [now apply out_word|eauto].
  - now apply eq_sym_.
  - eapply eq_trans_; eassumption.
  - apply eq_law; [now apply out_word|now apply out_word|eauto|eauto|now apply out_law].
  - rewrite !out_one. apply (eq_unit rule _ _ true); [exact IH|exists (W.one c); now rewrite out_one|exists (W.one d); now rewrite out_one].
  - pose proof on as (? & ? & _). pose proof on' as (? & ? & _). rewrite !out_comp by assumption. apply eq_join; auto; [now apply out_composable|now apply out_composable|exists (W.comp k c d); now rewrite out_comp|exists (W.comp k c' d'); now rewrite out_comp].
Qed.
End Out.
