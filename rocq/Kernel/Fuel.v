From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing.
Import ListNotations.

(* Fuel computed from the term. Each former name k has a rank, and the
   premises of its rule at an index ix are judgments whose syntax is bounded
   by rank k + the bound of ix. The bound of a term then bounds the nesting
   of premises in every derivation of it, so that much fuel decides typing. *)
Section Fuel.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (rank : K -> nat).

Fixpoint ty_bound (A : Ty K) : nat :=
  match A with star => 0 | arr B t u => Nat.max (ty_bound B) (Nat.max (tm_bound t) (tm_bound u)) end
with tm_bound (t : Tm K) : nat :=
  match t with
  | var _ | cst _ => 0
  | coh D A s => Nat.max (ctx_bound D) (Nat.max (ty_bound A) (sub_bound s))
  | former k ix s => Nat.max (sub_bound s) (S (rank k + data_bound ix))
  end
with ctx_bound (G : Ctx K) : nat :=
  match G with empty => 0 | extend G A => Nat.max (ctx_bound G) (ty_bound A) end
with sub_bound (s : Sub K) : nat :=
  match s with sub_empty => 0 | sub_extend s t => Nat.max (sub_bound s) (tm_bound t) end
with data_bound (ix : Data K) : nat :=
  match ix with
  | d_nil => 0
  | d_ctx G _ rest => Nat.max (ctx_bound G) (data_bound rest)
  | d_ty A rest => Nat.max (ty_bound A) (data_bound rest)
  | d_tm t rest => Nat.max (tm_bound t) (data_bound rest)
  | d_sub s rest => Nat.max (sub_bound s) (data_bound rest)
  end.

Definition premise_bound (ix : Data K) (h : premise K) : nat :=
  match h with
  | has_ctx D _ => ctx_bound D
  | has_ty D _ A => Nat.max (ctx_bound D) (ty_bound A)
  | has_tm D _ t _ _ => Nat.max (ctx_bound D) (tm_bound t)
  | has_sub D _ s _ _ => Nat.max (ctx_bound D) (sub_bound s)
  | has_item D _ _ _ _ _ => Nat.max (ctx_bound D) (data_bound ix)
  end.

(* What a kernel's formers must show *)
Definition ranked := forall k ix r, rule_of kit k ix = Some r ->
  forall h, In h (premises r) -> premise_bound ix h <= rank k + data_bound ix.

Hypothesis bounded : ranked.

Lemma item_bound n ix t : item n ix = Some t -> tm_bound t <= data_bound ix.
Proof.
  revert n. induction ix as [|G ms rest IH|A rest IH|u rest IH|s rest IH]; intros n found;
    cbn [item data_bound] in *; try discriminate; try (specialize (IH n found); lia).
  destruct n as [|n]; [injection found as <-; lia|]. specialize (IH n found). lia.
Qed.

Fixpoint ctx_fuel w G (d : ok_ctx sig kit w G) {struct d} : ctx_depth sig kit w G d <= ctx_bound G
with ty_fuel w G A (d : ok_ty sig kit w G A) {struct d} : ty_depth sig kit w G A d <= Nat.max (ctx_bound G) (ty_bound A)
with tm_fuel w G t A (d : ok_tm sig kit w G t A) {struct d} : tm_depth sig kit w G t A d <= Nat.max (ctx_bound G) (tm_bound t)
with sub_fuel w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} :
  sub_depth sig kit w G s D ns d <= Nat.max (ctx_bound G) (sub_bound s)
with premises_fuel env p ix hs (d : ok_premises sig kit env p ix hs) {struct d} :
  forall n, (forall h, In h hs -> premise_bound ix h <= n) -> premises_depth sig kit env p ix hs d <= n.
Proof.
  - destruct d as [|G A wf a]; simpl ctx_depth; simpl ctx_bound; [lia|].
    pose proof (ctx_fuel _ _ wf). pose proof (ty_fuel _ _ _ a) as T. lia.
  - destruct d as [G wf|G A t u a b]; simpl ty_depth; simpl ty_bound.
    + pose proof (ctx_fuel _ _ wf). lia.
    + pose proof (tm_fuel _ _ _ _ a). pose proof (tm_fuel _ _ _ _ b). lia.
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs]; simpl tm_depth; simpl tm_bound.
    + pose proof (ctx_fuel _ _ wf). lia.
    + pose proof (ctx_fuel _ _ wf). pose proof (ty_fuel _ _ _ a). pose proof (sub_fuel _ _ _ _ _ args).
      cbn [ty_bound] in *. lia.
    + pose proof (sub_fuel _ _ _ _ _ args).
      pose proof (premises_fuel _ _ _ _ hs (rank k + data_bound ix) (bounded k ix r (head_rule _ _ _ _ found))). lia.
  - destruct d as [G ns wf marked|G s D t A ns args term marked]; simpl sub_depth; simpl sub_bound.
    + pose proof (ctx_fuel _ _ wf). lia.
    + pose proof (sub_fuel _ _ _ _ _ args). pose proof (tm_fuel _ _ _ _ term). lia.
  - intros n each. destruct d as [p ix|p ix D ns rest a d|p ix D ns A rest a d|p ix D ns t A tags rest a m d
      |p ix D ns s E ks rest a d|p ix D ns k t A tags lifted rest found a m d]; simpl premises_depth; [lia|..];
      (apply Nat.max_lub; [|apply (premises_fuel _ _ _ _ d); intros h here; apply each; now right]).
    + specialize (each _ (or_introl eq_refl)). cbn [premise_bound] in each. pose proof (ctx_fuel _ _ a). lia.
    + specialize (each _ (or_introl eq_refl)). cbn [premise_bound] in each. pose proof (ty_fuel _ _ _ a). lia.
    + specialize (each _ (or_introl eq_refl)). cbn [premise_bound] in each. pose proof (tm_fuel _ _ _ _ a). lia.
    + specialize (each _ (or_introl eq_refl)). cbn [premise_bound] in each. pose proof (sub_fuel _ _ _ _ _ a). lia.
    + specialize (each _ (or_introl eq_refl)). cbn [premise_bound] in each. pose proof (tm_fuel _ _ _ _ a).
      pose proof (item_bound _ _ _ found). lia.
Qed.

Definition fuel_for (G : Ctx K) (t : Tm K) := Nat.max (ctx_bound G) (tm_bound t).

(* The fuel the term gives decides typing *)
Theorem fuel_decides (name_refl : forall k, eqb_const sig k k = true) w G t A :
  (ok_tm sig kit w G t A -> infer_kernel sig kit (fuel_for G t) w G t = Some A) *
  (infer_kernel sig kit (fuel_for G t) w G t = Some A -> ok_tm sig kit w G t A).
Proof.
  split; [|apply infer_kernel_sound]. intros d.
  apply (infer_kernel_complete sig kit name_refl w G t A d). apply tm_fuel.
Qed.
End Fuel.
