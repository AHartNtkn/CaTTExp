(* The defect of ledger S59 (2026-12-22): Fib(X), as spec 09 §9.2 and the
   kernel summary state it, is not a finite context.

   Fib(X) has E, p and, by (CF-1) and (CF-hom), a lift structure at every
   level n ≥ 0 of the tower of fibred hom maps: a lift ℓ_n, its unit η_n,
   its counit ε_n and the triangle cell τ_n, each a separate entry (the
   levels are given as data, not derived from one another). DESC₀'s arity
   (spec 01, the row of glue^μ_Γ) contains Fib(γ(x)), and the rows of the
   DESC_k fillers, (tr) and (LOC-fib) take Fib data too. A former's arity in the kernel is a context,
   [arity : Ctx K] in Kernel/Rules.v, with finitely many entries ([len]).

   Proved here: no finite list of entries contains the lift of every level,
   and no context can hold every level's lift of Fib(X) in distinct positions.
   This records the defect only; the repair (a cocart scheme mark on p) is
   for the spec. No axioms. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import Syntax.
Import ListNotations.

Inductive fib_entry := total | projection | lift (n : nat) | unit_cell (n : nat) | counit (n : nat) | triangle (n : nat).

Definition level (e : fib_entry) : nat := match e with lift n => n | _ => 0 end.

(* No finite list contains every level's lift. *)
Theorem no_finite_block (l : list fib_entry) : ~ (forall n, In (lift n) l).
Proof.
  intros all. pose (b := list_max (map level l)).
  assert (each : Forall (fun k => k <= b) (map level l)) by (apply list_max_le; unfold b; lia).
  rewrite Forall_forall in each.
  assert (le : S b <= b) by (apply (each (level (lift (S b)))), in_map, all).
  lia.
Qed.

(* No context holds the entries of Fib(X) at distinct positions: there is no
   position map that is injective on the lifts and lands below [len G]. *)
Theorem no_arity_holds_fib {K : Type} (G : Ctx K) (pos : fib_entry -> nat) :
  (forall n m, pos (lift n) = pos (lift m) -> n = m) -> ~ (forall n, pos (lift n) < len G).
Proof.
  intros injective below.
  assert (distinct : NoDup (map (fun n => pos (lift n)) (seq 0 (S (len G))))).
  { apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup].
    intros x y _ _ e. exact (injective x y e). }
  assert (inside : incl (map (fun n => pos (lift n)) (seq 0 (S (len G)))) (seq 0 (len G))).
  { intros y found. apply in_map_iff in found as [n [<- _]]. apply in_seq. split; [lia|]. cbn. apply below. }
  apply NoDup_incl_length in inside; [|exact distinct].
  rewrite length_map, !length_seq in inside. lia.
Qed.
