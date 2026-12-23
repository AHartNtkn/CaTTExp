(* Terms whose heads are coherences, also in the Δ and A of every coherence's
   index ([strict]), or only along the term ([lax], which is mixed_tm). The
   duality D at the kernel's rows reads a typed coherence back as a globular one
   when its Δ and A have coherence heads only and no cell in another gap than
   the last (notes/open-issues.md S129: a cell in the first gap is read by the
   planar rule and not by the globular one), so the strict form also refuses
   those; the proofs of Core/ContractDualSide.v ask the strict form there; at a table
   whose rows are the globular ones the lax form is enough. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Contract Core.Variables Core.ContractRun Core.ContractInduction Core.ContractNatural.
Import ListNotations.

Section Strict.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool) (name_refl : forall k, same k k = true) (strict : bool).
(* Types whose terms are variables, with no cell in another gap than the last *)
Fixpoint v_ty (A : Ty K) : bool := match A with
  | star => true | arrg B t u 0 | eqv B t u => v_ty B && (is_var t && is_var u) | arrg _ _ _ (S _) => false end.
Fixpoint v_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => v_ctx G && v_ty A end.
Fixpoint wm_ty (A : Ty K) : bool := match A with
  | star => true | arrg B t u 0 | eqv B t u => wm_ty B && (wm_tm t && wm_tm u)
  | arrg B t u (S _) => negb strict && (wm_ty B && (wm_tm t && wm_tm u)) end
with wm_tm (t : Tm K) : bool := match t with
  | var _ => true | coh _ _ s => wm_sub s
  | former k ix s => is_plain cell same k && (wm_sub s && (negb strict || wm_data ix)) end
with wm_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => wm_ctx G && wm_ty A end
with wm_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => wm_sub s && wm_tm t end
with wm_data (d : Data K) : bool := match d with d_ctx G _ (d_ty A _) => (if strict then v_ctx G else wm_ctx G) && wm_ty A | _ => true end.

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
Lemma wm_stars n G : wm_ctx G = true -> wm_ctx (fold_left extend (repeat (@star K) n) G) = true.
Proof. revert G. induction n as [|n IH]; intros G h; [exact h|]. cbn [repeat fold_left]. apply IH. cbn [wm_ctx]. now rewrite h. Qed.
(* In a middle gap the generic type keeps the former of the source at the identity
   arguments (Cells.v, sphere_at); wm_ty asks it to be plain *)
Lemma wm_sphere_at mid B : wm_ty B = true ->
  (strict = false -> wm_ctx (fst (fst (sphere_at mid B))) = true /\ wm_ty (snd (fst (sphere_at mid B))) = true) /\ wm_sub (snd (sphere_at mid B)) = true.
Proof.
  revert mid. induction B as [|B IH t u g|B IH t u]; intros mid hB; [now split|..].
  - assert (parts_ : wm_ty B = true /\ wm_tm t = true /\ wm_tm u = true)
      by (destruct g; cbn [wm_ty] in hB; rewrite ?andb_true_iff in hB; tauto).
    destruct parts_ as (b & ht & hu).
    destruct (sphere_arrg_cases mid B t u g) as [(k0 & ix & l & _ & -> & -> & ->) | ->].
    + cbn [wm_tm] in ht. apply andb_true_iff in ht as [hk ht]. apply andb_true_iff in ht as [hl hd]. cbn [fst snd]. split.
      * intros es. split; [apply wm_stars; reflexivity|]. destruct g; cbn [wm_ty wm_tm]; rewrite hk, wm_ids, es; reflexivity.
      * cbn [wm_sub]. now rewrite hl, hu.
    + specialize (IH (match g with S (S _) => true | _ => mid end) b). destruct (sphere_at _ B) as [[P G] r]. cbn [fst snd] in *. destruct IH as [IHc IHs]. split.
      * intros es. destruct (IHc es) as [p q]. split; [cbn [wm_ctx]; now rewrite p, q|]. destruct g; cbn [wm_ty wm_tm]; rewrite ?es, q; reflexivity.
      * cbn [wm_sub]. now rewrite IHs, ht, hu.
  - cbn [wm_ty] in hB. apply andb_true_iff in hB as [b h]. apply andb_true_iff in h as [ht hu].
    specialize (IH mid b). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] r]. cbn [fst snd] in *. destruct IH as [IHc IHs]. split.
    + intros es. destruct (IHc es) as [p q]. split; [cbn [wm_ctx]; now rewrite p, q|]. cbn [wm_ty wm_tm]. now rewrite q.
    + cbn [wm_sub]. now rewrite IHs, ht, hu.
Qed.
Lemma wm_boundary A : wm_ty A = true -> wm_sub (boundary A) = true.
Proof. intros h. exact (proj2 (wm_sphere_at false A h)). Qed.
(* At the strict test every gap is the first (wm_ty) *)
Lemma strict_low_ty A : strict = true -> wm_ty A = true -> low_gaps A = true.
Proof. intros es. induction A as [|B IH t u [|g]|B IH t u]; cbn [wm_ty low_gaps]; rewrite ?es; cbn [negb andb Nat.leb]; auto; intros h; first [discriminate h | apply andb_true_iff in h as [h _]; auto]. Qed.
Lemma strict_low_ctx G : strict = true -> wm_ctx G = true -> low_ctx G = true.
Proof. intros es. induction G as [|G IH A]; cbn [wm_ctx low_ctx]; [reflexivity|]. intros h. apply andb_true_iff in h as [h a]. now rewrite IH, (strict_low_ty A es a). Qed.
Lemma v_wm_ty A : v_ty A = true -> wm_ty A = true.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn [v_ty]; intros h; parts; try discriminate; [reflexivity|..];
    destruct t; try discriminate; destruct u; try discriminate; cbn [wm_ty wm_tm]; now rewrite IH.
Qed.
Lemma v_wm_ctx G : v_ctx G = true -> wm_ctx G = true.
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [v_ctx wm_ctx]. intros h. parts. now rewrite IH, v_wm_ty. Qed.
(* The Δ of a coherence: variables only at the strict test *)
Definition wm_base (D : Ctx K) : bool := if strict then v_ctx D else wm_ctx D.
Lemma wm_base_ctx D : wm_base D = true -> wm_ctx D = true.
Proof. unfold wm_base. destruct strict; [apply v_wm_ctx|exact (fun h => h)]. Qed.
Lemma wm_coherence r D A s : wm_base D = true -> wm_ty A = true -> wm_sub s = true -> wm_tm (coherence cell r D A s) = true.
Proof. intros d a h. unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G k] l]|]; cbn; [|exact h]. unfold is_plain. unfold wm_base in d. rewrite name_refl, h, d, a. now destruct strict. Qed.
Lemma v_sphere B : strict = true -> wm_ty B = true -> v_ctx (poles B) = true /\ v_ty (generic B) = true.
Proof.
  intros es. unfold poles, generic. induction B as [|B IH t u [|g]|B IH t u]; intros hB; [now split|..]; cbn [sphere_at wm_ty] in *; destruct (sphere B) as [[P G] r]; cbn [fst snd v_ctx v_ty is_var] in *;
    parts; try (rewrite es in *; discriminate); destruct (IH ltac:(assumption)) as [-> ->]; now split.
Qed.
Lemma lax_sphere B : strict = false -> wm_ty B = true -> wm_ctx (poles B) = true /\ wm_ty (generic B) = true.
Proof. intros es h. exact (proj1 (wm_sphere_at false B h) es). Qed.
Lemma wm_sphere B : wm_ty B = true -> wm_base (extend (poles B) (generic B)) = true /\ wm_ty (generic B) = true.
Proof.
  intros hB. unfold wm_base. destruct strict eqn:es.
  - destruct (v_sphere B es hB) as [p g]. cbn [v_ctx]. rewrite p, g. split; [reflexivity|now apply v_wm_ty].
  - destruct (lax_sphere B es hB) as [p g]. cbn [wm_ctx]. now rewrite p, g.
Qed.
Lemma wm_refl B u : wm_ty B = true -> wm_tm u = true -> wm_tm (refl_ cell B u) = true.
Proof.
  intros b h. unfold refl_. cbn [refl_at]. destruct (wm_sphere B b) as [p g]. apply wm_coherence; [exact p|..].
  - cbn [wm_ty wm_tm]. now rewrite g.
  - change (wm_sub (boundary B) && wm_tm u = true). now rewrite wm_boundary, h.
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
