(* Patterns that hold coherences only, at every depth ([deep_index]).

   The heads check of the coherence rule (Core/Contract.v) looks at the heads of a
   term, not into the indexes of its coherences. The globular condition reads
   those too ([read_tm]), and it cannot read a multimap. So a rule that also takes
   planar patterns asks for more before it uses the globular condition: that every
   index inside holds coherences only. Contraction and substitution keep to this.
   Lemmas on one coherence ([clean_ok], [tower_coherence], [over_disk]) ask it of
   the type, which is more than the heads check that they asked for before; the
   results that use them need nothing more. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Pure Core.Contract Core.Variables Core.ContractRun.
Import ListNotations.
Local Ltac parts := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Section Deep.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool).
Definition plain_head (k : K) : bool := same k (cell plain_name).
Fixpoint pdeep_ty (A : Ty K) : bool := match A with
  | star => true | arr B t u | eqv B t u => pdeep_ty B && (pdeep_tm t && pdeep_tm u) | arrg _ _ _ (S _) => false end
with pdeep_tm (t : Tm K) : bool := match t with
  | var _ => true | coh D A s => pdeep_ctx D && (pdeep_ty A && pdeep_sub s)
  | former k ix s => plain_head k && (pdeep_data ix && pdeep_sub s) end
with pdeep_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => pdeep_ctx G && pdeep_ty A end
with pdeep_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => pdeep_sub s && pdeep_tm t end
with pdeep_data (d : Data K) : bool := match d with
  | d_nil => true | d_ctx G _ d => pdeep_ctx G && pdeep_data d | d_ty A d => pdeep_ty A && pdeep_data d
  | d_tm t d => pdeep_tm t && pdeep_data d | d_sub s d => pdeep_sub s && pdeep_data d end.
(* What the rule asks of an index of the first form; the other forms use no
   condition on a pattern. *)
Definition deep_index (c : coh_name) (ix : Data K) : bool := match c, ix with
  | plain_name, d_ctx _ _ (d_ty _ (d_ctx G0 _ (d_ty A0 _))) => pdeep_ctx G0 && pdeep_ty A0
  | _, _ => true end.
End Deep.

Section Closed.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool) (name_refl : forall k, same k k = true).
Local Notation pty := (pdeep_ty cell same). Local Notation ptm := (pdeep_tm cell same). Local Notation pctx := (pdeep_ctx cell same). Local Notation psub := (pdeep_sub cell same).
Lemma pdeep_deep : (forall A, deep_ty A = true -> pty A = true) /\ (forall t, deep_tm (K := K) t = true -> ptm t = true) /\ (forall G, deep_ctx (K := K) G = true -> pctx G = true).
Proof.
  destruct (syntax_data_ind K (fun A => deep_ty A = true -> pty A = true) (fun t => deep_tm t = true -> ptm t = true) (fun G => deep_ctx G = true -> pctx G = true) (fun s => deep_sub s = true -> psub s = true) (fun _ => True)) as (h1 & h2 & h3 & _);
    try (intros; exact I); intros; gap_cases; cbn [deep_ty deep_tm deep_ctx deep_sub pdeep_ty pdeep_tm pdeep_ctx pdeep_sub] in *; try discriminate; try reflexivity; parts; rewrite ?andb_true_iff; auto.
Qed.
Lemma pdeep_mixed : (forall A, pty A = true -> mixed_ty cell same A = true) /\ (forall t, ptm t = true -> mixed_tm cell same t = true).
Proof.
  destruct (syntax_ind K (fun A => pty A = true -> mixed_ty cell same A = true) (fun t => ptm t = true -> mixed_tm cell same t = true) (fun s => psub s = true -> mixed_sub cell same s = true)) as (h1 & h2 & _);
    try (split; assumption); intros; gap_cases; cbn [pdeep_ty pdeep_tm pdeep_sub mixed_ty mixed_tm mixed_sub] in *; try discriminate; try reflexivity; parts; rewrite ?andb_true_iff; auto.
Qed.
Lemma pdeep_at (s : Sub K) i : psub s = true -> ptm (sub_lookup s i) = true.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. intros h. parts. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma pdeep_subst : (forall A s, pty A = true -> psub s = true -> pty (subst_ty A s) = true) /\ (forall t s, ptm t = true -> psub s = true -> ptm (subst_tm t s) = true) /\ (forall r s, psub r = true -> psub s = true -> psub (compose r s) = true).
Proof.
  apply syntax_ind; intros; gap_cases; cbn [subst_ty subst_tm compose pdeep_ty pdeep_tm pdeep_sub] in *; try discriminate; parts; rewrite ?andb_true_iff; auto. now apply pdeep_at.
Qed.
Lemma pdeep_arguments (f : nat -> Tm K) l : (forall i, ptm (f i) = true) -> psub (arguments (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. cbn [pdeep_sub]. now rewrite IH, all. Qed.
Lemma pdeep_sphere A : pty A = true -> pctx (poles A) = true /\ pty (generic A) = true /\ psub (boundary A) = true.
Proof.
  unfold poles, generic, boundary. induction A as [|B IH t u [|g]|B IH t u]; cbn [pdeep_ty sphere_at]; intros h; try discriminate; [auto|..]; parts; destruct (sphere B) as [[P G] s]; cbn [fst snd pdeep_ctx pdeep_ty pdeep_sub pdeep_tm] in *;
    destruct IH as (h1 & h2 & h3); auto; rewrite ?h1, ?h2, ?h3, ?andb_true_iff; auto.
Qed.
Lemma pdeep_entry (D : Ctx K) c : pctx D = true -> pty (entry D c) = true.
Proof. unfold entry. induction D as [|D IH A]; cbn [pdeep_ctx lookup]; [reflexivity|]. intros h. parts. destruct (Nat.eqb c (len D)); auto. Qed.
Lemma pdeep_context (f : nat -> Ty K) l : (forall x, pty (f x) = true) -> pctx (context (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. unfold context. rewrite map_app, fold_left_app. cbn [map fold_left pdeep_ctx]. unfold context in IH. now rewrite IH, all. Qed.
Lemma pdeep_ids n : psub (ids n) = true. Proof. induction n as [|n IH]; [reflexivity|]. cbn [ids pdeep_sub pdeep_tm]. now rewrite IH. Qed.

Section Run.
Context (r : Ty K -> Tm K -> Tm K) (keeps : forall B u, pty B = true -> ptm u = true -> ptm (r B u) = true).
Lemma pdeep_reduce chosen D fuel : pctx D = true -> forall s s', psub s = true -> reduce r chosen fuel D s = Some s' -> psub s' = true.
Proof.
  intros mD. induction fuel as [|fuel IH]; intros s s' ms; cbn [reduce]; destruct (next chosen D s) as [c|]; try discriminate; try (intros [= <-]; exact ms).
  unfold take. pose proof (proj1 pdeep_subst _ _ (pdeep_entry D c mD) ms) as m1. destruct (subst_ty (entry D c) s) as [|B a b|B a b]; try discriminate. cbn [pdeep_ty] in m1. parts.
  destruct (gone_end chosen a b) as [[y u]|] eqn:g; [|discriminate]. destruct (_ || _); [discriminate|].
  assert (mu : ptm u = true) by (destruct a, b; cbn [gone_end] in g; try discriminate; try destruct (if Bool.eqb _ _ then _ else _); injection g as <- <-; auto).
  apply IH. apply pdeep_subst; [exact ms|]. unfold step, put. apply pdeep_arguments. intros i. destruct (Nat.eqb i c); [|destruct (Nat.eqb i y); [exact mu|reflexivity]].
  apply keeps; [|exact mu]. apply pdeep_subst; [assumption|]. apply pdeep_arguments. intros j. destruct (Nat.eqb j y); [exact mu|reflexivity].
Qed.
Lemma pdeep_contract chosen D G k l : pctx D = true -> contract r chosen D = Some (G, k, l) -> pctx G = true /\ psub k = true /\ psub l = true.
Proof.
  intros mD c. apply contract_names in c as (s & xs & e & -> & _ & _ & -> & ->).
  assert (mk : psub (compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D))))) = true) by (apply pdeep_subst; [exact (pdeep_reduce _ _ _ mD _ _ (pdeep_ids _) e)|now apply pdeep_arguments]).
  split; [|split; [exact mk|now apply pdeep_arguments]]. apply pdeep_context. intros x. apply pdeep_subst; [now apply pdeep_entry|exact mk].
Qed.
Lemma pdeep_arranged D G k l G0 k0 keep : pctx D = true -> contract r all D = Some (G, k, l) -> arranged (G, k, l) = (G0, k0, keep) -> pctx G0 = true /\ psub k0 = true /\ psub keep = true.
Proof.
  intros mD c a. destruct (pdeep_contract _ _ _ _ _ mD c) as (_ & h2 & _). destruct (arranged_ok _ _ _ _ _ _ _ _ _ c a) as (-> & ys & xs & _ & _ & _ & -> & _ & _ & _ & _ & _ & ->).
  assert (mr : psub (reordering l (arguments (map var xs))) = true) by (now apply pdeep_arguments). split; [|split; [now apply pdeep_subst|now apply pdeep_arguments]].
  apply pdeep_context. intros x. apply pdeep_subst; [|exact mr]. apply pdeep_subst; [now apply pdeep_entry|exact h2].
Qed.
Lemma pdeep_coherence D A s : pctx D = true -> pty A = true -> psub s = true -> ptm (coherence cell r D A s) = true.
Proof.
  intros mD mA ms. unfold coherence. destruct (contract r all D) as [[[G' k'] l']|] eqn:c; [|change (pctx D && (pty A && psub s) = true); now rewrite mD, mA, ms]. cbn [option_map]. destruct (arranged (G', k', l')) as [[G k] l] eqn:a. destruct (pdeep_arranged _ _ _ _ _ _ _ mD c a) as (h1 & h2 & h3).
  pose proof (proj1 pdeep_subst _ _ mA h2) as h4.
  change (plain_head cell same (cell plain_name) && ((pctx D && (pty A && (pctx G && (pty (subst_ty A k) && (psub l && true))))) && psub s) = true).
  unfold plain_head. now rewrite name_refl, mD, mA, h1, h3, h4, ms.
Qed.
End Run.
Lemma pdeep_refl_at n : forall B u, pty B = true -> ptm u = true -> ptm (refl_at cell n B u) = true.
Proof.
  induction n as [|n IH]; intros B u mB mu; [reflexivity|]. cbn [refl_at]. destruct (pdeep_sphere B mB) as (h1 & h2 & h3).
  apply (pdeep_coherence _ IH); cbn [pdeep_ctx pdeep_ty pdeep_tm pdeep_sub]; now rewrite ?h1, ?h2, ?h3, ?mu.
Qed.
Lemma pdeep_refl B u : pty B = true -> ptm u = true -> ptm (refl_ cell B u) = true. Proof. apply pdeep_refl_at. Qed.
Lemma pdeep_contraction chosen D G k l : pctx D = true -> contraction cell chosen D = Some (G, k, l) -> pctx G = true /\ psub k = true.
Proof. intros mD c. destruct (pdeep_contract _ pdeep_refl _ _ _ _ _ mD c) as (h1 & h2 & _). now split. Qed.
Lemma pdeep_coh D A s : pctx D = true -> pty A = true -> psub s = true -> ptm (coh_ cell D A s) = true. Proof. apply (pdeep_coherence _ pdeep_refl). Qed.
(* A rule with more heads and a wider condition has the rows of the globular
   rule at every deep index. *)
Section Wider.
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Hypothesis wider : forall G A, pctx G = true -> pty A = true -> globular_accept G A = true -> accept G A = true.
Lemma mixed_more : (forall t, mixed_tm cell same t = true -> mixed_tm_with cell same extra t = true) /\ (forall s, mixed_sub cell same s = true -> mixed_sub_with cell same extra s = true).
Proof.
  apply (syntax_ind K (fun _ => True) (fun t => mixed_tm cell same t = true -> mixed_tm_with cell same extra t = true) (fun s => mixed_sub cell same s = true -> mixed_sub_with cell same extra s = true));
    cbn [mixed_tm mixed_sub mixed_tm_with mixed_sub_with]; intros; auto; parts; rewrite ?andb_true_iff, ?orb_true_iff; auto.
Qed.
Lemma mixed_more_ty A : mixed_ty cell same A = true -> mixed_ty_with cell same extra A = true.
Proof. induction A as [|A IHA t u [|g]|A IHA t u]; cbn [mixed_ty mixed_ty_with]; intros; auto; try discriminate; parts; rewrite ?andb_true_iff; repeat split; auto; now apply mixed_more. Qed.
Lemma mixed_more_ctx G : mixed_ctx cell same G = true -> mixed_ctx_with cell same extra G = true.
Proof. induction G; cbn [mixed_ctx mixed_ctx_with]; intros; auto; parts; rewrite ?andb_true_iff; auto using mixed_more_ty. Qed.
Theorem wider_rows c ix r : coh_rows cell same c ix = Some r -> deep_index cell same c ix = true -> coh_rows_with cell same extra accept c ix = Some r.
Proof.
  destruct c as [|co|co]; [|intros e _; exact e..]. unfold coh_rows. cbn [coh_rows_with deep_index].
  destruct ix as [|D [|? ?] [|? ? ?|A [|G0 [|? ?] [|? ? ?|A0 [|? ? ?|? ?|? ?|keep [|? ? ?|? ?|? ?|? ?]]|? ?|? ?]|? ?|? ?|? ?]|? ?|? ?]|? ?|? ?|? ?]; try discriminate.
  destruct (full_contraction cell D) as [[[G k] l]|]; [|discriminate]. cbn. intros e deep.
  match type of e with (if ?b then _ else _) = _ => destruct b eqn:t; [|discriminate] end. rewrite <- e. parts.
  match goal with |- (if ?b then _ else _) = _ => replace b with true; [reflexivity|symmetry] end.
  repeat match goal with h : mixed_ctx_with _ _ _ _ = true |- _ => rewrite (mixed_none_ctx cell same) in h | h : mixed_ty_with _ _ _ _ = true |- _ => rewrite (mixed_none_ty cell same) in h end.
  rewrite !andb_true_iff. repeat split; auto using mixed_more_ty, mixed_more_ctx.
Qed.
End Wider.
(* cbn would open the mutual definition at a type that is not a constructor *)
Lemma pdeep_extend G A : pctx (extend G A) = pctx G && pty A. Proof. reflexivity. Qed.
Lemma pdeep_arr A t u : pty (arr A t u) = pty A && (ptm t && ptm u). Proof. reflexivity. Qed.
Lemma pdeep_eqv A t u : pty (eqv A t u) = pty A && (ptm t && ptm u). Proof. reflexivity. Qed.
Lemma pdeep_more s t : psub (sub_extend s t) = psub s && ptm t. Proof. reflexivity. Qed.
Lemma pdeep_var i : ptm (var i) = true. Proof. reflexivity. Qed.
Lemma pdeep_plain D A s : ptm (coh D A s) = pctx D && (pty A && psub s). Proof. reflexivity. Qed.
Lemma pdeep_arrow_of B a b c : pty B = true -> ptm a = true -> ptm b = true -> ptm c = true -> ptm (arrow_of cell B a b c) = true.
Proof. intros mB ma mb mc. destruct (pdeep_sphere B mB) as (h1 & h2 & h3). apply pdeep_coh; repeat rewrite ?pdeep_extend, ?pdeep_eqv, ?pdeep_arr, ?pdeep_more, ?pdeep_var; now rewrite ?h1, ?h2, ?h3, ?ma, ?mb, ?mc. Qed.
Lemma pdeep_then B x y z p q : pty B = true -> ptm x = true -> ptm y = true -> ptm z = true -> ptm p = true -> ptm q = true -> ptm (then_ B x y z p q) = true.
Proof. intros mB h4 h5 h6 h7 h8. destruct (pdeep_sphere B mB) as (h1 & h2 & h3). unfold then_, then_ctx. repeat rewrite ?pdeep_plain, ?pdeep_extend, ?pdeep_eqv, ?pdeep_arr, ?pdeep_more, ?pdeep_var. now rewrite h1, h2, h3, h4, h5, h6, h7, h8. Qed.
Lemma pdeep_unit B x : pty B = true -> ptm x = true -> ptm (unit_ B x) = true.
Proof. intros mB h4. destruct (pdeep_sphere B mB) as (h1 & h2 & h3). unfold unit_. repeat rewrite ?pdeep_plain, ?pdeep_extend, ?pdeep_eqv, ?pdeep_arr, ?pdeep_more, ?pdeep_var. now rewrite h1, h2, h3, h4. Qed.
End Closed.
Ltac deepen := repeat rewrite ?pdeep_plain, ?pdeep_extend, ?pdeep_eqv, ?pdeep_arr, ?pdeep_more, ?pdeep_var.
