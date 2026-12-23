(* Terms whose heads are coherences, also in the Δ and A of every coherence's
   index ([strict]), or only along the term ([lax], which is mixed_tm). The
   duality D at the kernel's rows reads a typed coherence back as a globular one
   when its Δ and A have coherence heads only (notes/open-issues.md S129), so
   the proofs of Core/ContractDualSide.v ask the strict form there; at a table
   whose rows are the globular ones the lax form is enough. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Contract Core.Variables Core.ContractRun Core.ContractInduction Core.ContractNatural.
Import ListNotations.

Section Strict.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool) (name_refl : forall k, same k k = true) (strict : bool).
Fixpoint wm_ty (A : Ty K) : bool := match A with
  | star => true | arrg B t u _ | eqv B t u => wm_ty B && (wm_tm t && wm_tm u) end
with wm_tm (t : Tm K) : bool := match t with
  | var _ => true | coh _ _ s => wm_sub s
  | former k ix s => is_plain cell same k && (wm_sub s && (negb strict || wm_data ix)) end
with wm_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => wm_ctx G && wm_ty A end
with wm_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => wm_sub s && wm_tm t end
with wm_data (d : Data K) : bool := match d with d_ctx G _ (d_ty A _) => wm_ctx G && wm_ty A | _ => true end.

Lemma wm_lax : strict = false -> (forall A, wm_ty A = mixed_ty cell same A) /\ (forall t, wm_tm t = mixed_tm cell same t) /\ (forall s, wm_sub s = mixed_sub cell same s).
Proof. intros e. apply syntax_ind; intros; gap_cases; simpl; rewrite ?e; simpl; rewrite ?andb_true_r; repeat match goal with h : _ = _ |- _ => rewrite h; clear h end; reflexivity. Qed.
Lemma wm_lax_ctx G : strict = false -> wm_ctx G = mixed_ctx cell same G.
Proof. intros e. induction G as [|G IH A]; [reflexivity|]. cbn [wm_ctx mixed_ctx]. now rewrite IH, (proj1 (wm_lax e)). Qed.
(* strict asks more *)
Lemma wm_mixed : (forall A, wm_ty A = true -> mixed_ty cell same A = true) /\ (forall t, wm_tm t = true -> mixed_tm cell same t = true) /\ (forall s, wm_sub s = true -> mixed_sub cell same s = true).
Proof. apply syntax_ind; intros; gap_cases; cbn [wm_ty wm_tm wm_sub mixed_ty mixed_tm mixed_sub] in *; parts; rewrite ?andb_true_iff; auto. Qed.
Lemma wm_mixed_ctx G : wm_ctx G = true -> mixed_ctx cell same G = true.
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [wm_ctx mixed_ctx]. intros h. parts. rewrite IH, (proj1 wm_mixed) by assumption. reflexivity. Qed.

Lemma wm_at (s : Sub K) i : wm_sub s = true -> wm_tm (sub_lookup s i) = true.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. intros h. parts. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma wm_subst : (forall A s, wm_ty A = true -> wm_sub s = true -> wm_ty (subst_ty A s) = true) /\
  (forall t s, wm_tm t = true -> wm_sub s = true -> wm_tm (subst_tm t s) = true) /\
  (forall r s, wm_sub r = true -> wm_sub s = true -> wm_sub (compose r s) = true).
Proof. apply syntax_ind; intros; gap_cases; cbn [subst_ty subst_tm compose wm_ty wm_tm wm_sub] in *; try discriminate; parts; rewrite ?andb_true_iff; auto; now apply wm_at. Qed.
Lemma wm_arguments (f : nat -> Tm K) l : (forall i, wm_tm (f i) = true) -> wm_sub (arguments (map f l)) = true.
Proof. intros all. induction l as [|i l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. change (wm_sub (arguments (map f l)) && wm_tm (f i) = true). now rewrite IH, all. Qed.
Lemma wm_ids n : wm_sub (ids n) = true. Proof. induction n as [|n IH]; [reflexivity|]. change (wm_sub (sub_extend (ids n) (var n)) = true). cbn [wm_sub]. now rewrite IH. Qed.
Lemma wm_boundary A : wm_ty A = true -> wm_sub (boundary A) = true.
Proof. unfold boundary. induction A as [|B IH t u [|g]|B IH t u]; cbn [wm_ty sphere]; try reflexivity; intros h; try discriminate; parts; destruct (sphere B) as [[P G] s]; cbn [fst snd] in *;
  change ((wm_sub s && wm_tm t) && wm_tm u = true); rewrite !andb_true_iff; auto. Qed.
Lemma wm_coherence r D A s : wm_ctx D = true -> wm_ty A = true -> wm_sub s = true -> wm_tm (coherence cell r D A s) = true.
Proof. intros d a h. unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G k] l]|]; cbn; [|exact h]. unfold is_plain. rewrite name_refl, h, d, a. now destruct strict. Qed.
(* the poles and the generic cell of a type have variables only *)
Lemma wm_sphere B : wm_ctx (poles B) = true /\ wm_ty (generic B) = true.
Proof.
  unfold poles, generic. induction B as [|B IH t u g|B IH t u]; [now split|..]; cbn [sphere]; destruct (sphere B) as [[P G] r]; cbn [fst snd wm_ctx wm_ty wm_tm] in *;
    destruct IH as [-> ->]; now split.
Qed.
Lemma wm_refl B u : wm_ty B = true -> wm_tm u = true -> wm_tm (refl_ cell B u) = true.
Proof.
  intros b h. unfold refl_. cbn [refl_at]. destruct (wm_sphere B) as [p g]. apply wm_coherence; cbn [wm_ctx wm_ty wm_tm wm_sub]; rewrite ?p, ?g, ?h, ?wm_boundary by exact b; reflexivity.
Qed.
Lemma wm_set n y u : wm_tm u = true -> wm_sub (set_var n y u) = true.
Proof. intros h. apply wm_arguments. intros i. destruct (Nat.eqb i y); [exact h|reflexivity]. Qed.
Lemma wm_entry (D : Ctx K) c : wm_ctx D = true -> wm_ty (entry D c) = true.
Proof. unfold entry. induction D as [|D IH A]; cbn [wm_ctx lookup]; [reflexivity|]. intros h. parts. destruct (Nat.eqb c (len D)); auto. Qed.
Lemma wm_step n y c B u : wm_ty B = true -> wm_tm u = true -> wm_sub (step (refl_ cell) n y c B u) = true.
Proof.
  intros mB mu. unfold step, put. apply wm_arguments. intros i. destruct (Nat.eqb i c); [|destruct (Nat.eqb i y); [exact mu|reflexivity]]. apply wm_refl; [|exact mu]. apply wm_subst; [exact mB|now apply wm_set].
Qed.
Lemma wm_reduce chosen D fuel : wm_ctx D = true -> forall s s', wm_sub s = true -> reduce (refl_ cell) chosen fuel D s = Some s' -> wm_sub s' = true.
Proof.
  intros mD. induction fuel as [|fuel IH]; intros s s' ms; cbn [reduce]; destruct (next chosen D s) as [c|]; try discriminate; try (intros [= <-]; exact ms).
  destruct (take _ _ _ _ _) as [s1|] eqn:t; [|discriminate]. apply IH. apply take_parts in t as (B & a & b & y & u & e & g & _ & _ & ->). pose proof (proj1 wm_subst _ _ (wm_entry D c mD) ms) as m1. rewrite e in m1. cbn [wm_ty] in m1. parts.
  apply wm_subst; [exact ms|]. apply wm_step; [assumption|]. apply gone_end_of in g as [[_ <-]|[_ <-]]; assumption.
Qed.
Lemma wm_contraction chosen D G k l : wm_ctx D = true -> contraction cell chosen D = Some (G, k, l) -> wm_sub k = true.
Proof.
  intros h c. apply contract_names in c as (s & xs & r & _ & _ & _ & -> & _). apply wm_subst; [exact (wm_reduce _ _ _ h _ _ (wm_ids _) r)|now apply wm_arguments].
Qed.
End Strict.
Lemma wm_deep {K} (cell : coh_name -> K) same strict : (forall A : Ty K, deep_ty A = true -> wm_ty cell same strict A = true) /\ (forall t : Tm K, deep_tm t = true -> wm_tm cell same strict t = true) /\
  (forall s : Sub K, deep_sub s = true -> wm_sub cell same strict s = true).
Proof. apply syntax_ind; intros; gap_cases; cbn [deep_ty deep_tm deep_sub wm_ty wm_tm wm_sub] in *; try discriminate; parts; rewrite ?andb_true_iff; auto. Qed.
