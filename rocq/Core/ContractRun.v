(* Computing a contraction (Core/Contract.v): what is left when no cell is to go,
   and one step. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables.
Import ListNotations.
Local Ltac parts := repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end.

Lemma index_seq n i : i < n -> index_in i (seq 0 n) = i.
Proof.
  intros lt. pose proof (index_nth (seq 0 n) i (seq_NoDup n 0) ltac:(now rewrite length_seq)) as h. now rewrite seq_nth in h by exact lt.
Qed.

Section Run.
Context {K : Type} (r : Ty K -> Tm K -> Tm K) (chosen : nat -> bool).
Implicit Types (D G : Ctx K) (s k l : Sub K).
Local Notation to_go := (to_go chosen). Local Notation next := (next chosen). Local Notation take := (take r chosen). Local Notation reduce := (reduce r chosen). Local Notation contract := (contract r chosen).

Lemma is_left_ok (s : Sub K) x : is_left s x = true <-> sub_lookup s x = var x.
Proof. unfold is_left. destruct (sub_lookup s x); [rewrite Nat.eqb_eq|..]; split; congruence. Qed.
Lemma to_go_ok D s c : to_go D s c = true <-> chosen c = true /\ sub_lookup s c = var c /\ exists B a b, lookup D c = Some (eqv B a b).
Proof.
  unfold Contract.to_go. rewrite !andb_true_iff, is_left_ok. destruct (lookup D c) as [[|B a b|B a b|]|]; split; intros (h1 & h2 & h3); repeat split; auto; try discriminate; try (destruct h3 as (? & ? & ? & [= ])). now exists B, a, b.
Qed.
Lemma highest_ok (D : Ctx K) cs : match highest D cs with None => cs = [] | Some c => In c cs /\ forall d, In d cs -> level D d <= level D c end.
Proof.
  induction cs as [|c cs IH]; [reflexivity|]. cbn [highest]. destruct (highest D cs) as [d|]; [|subst cs; split; [now left|intros d [<-|[]]; lia]]. destruct IH as [h1 h2].
  destruct (Nat.ltb_spec (level D c) (level D d)); (split; [cbn; auto|]); intros e [<-|he]; try lia; specialize (h2 e he); lia.
Qed.
Lemma next_ok D s : match next D s with None => forall c, c < len D -> to_go D s c = false | Some c => c < len D /\ to_go D s c = true /\ forall d, d < len D -> to_go D s d = true -> level D d <= level D c end.
Proof.
  unfold Contract.next. pose proof (highest_ok D (filter (to_go D s) (seq 0 (len D)))) as h. destruct (highest _ _) as [c|].
  - destruct h as [h1 h2]. apply filter_In in h1 as [h1 h3]. apply in_seq in h1. repeat split; [lia|exact h3|]. intros d ld hd. apply h2, filter_In. split; [apply in_seq; lia|exact hd].
  - intros c lc. destruct (to_go D s c) eqn:e; [|reflexivity]. assert (k : In c (filter (to_go D s) (seq 0 (len D)))) by (apply filter_In; split; [apply in_seq; lia|exact e]). now rewrite h in k.
Qed.
Lemma next_none D s : (forall c, c < len D -> to_go D s c = false) -> next D s = None.
Proof. intros h. pose proof (next_ok D s) as k. destruct (next D s) as [c|]; [|reflexivity]. destruct k as [k1 [k2 _]]. now rewrite h in k2. Qed.
Lemma next_one D s c : c < len D -> to_go D s c = true -> (forall d, d < len D -> to_go D s d = true -> d = c) -> next D s = Some c.
Proof. intros lc hc h. pose proof (next_ok D s) as k. destruct (next D s) as [d|]; [|now rewrite k in hc]. destruct k as [k1 [k2 _]]. f_equal. now apply h. Qed.
Lemma reduce_done fuel D s : next D s = None -> reduce fuel D s = Some s.
Proof. intros h. destruct fuel; cbn [Contract.reduce]; now rewrite h. Qed.

Lemma contract_result D s xs : reduce (len D) D (ids (len D)) = Some s -> filter (is_left s) (seq 0 (len D)) = xs ->
  contract D = Some (let k := compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))) in (context (map (fun x => subst_ty (entry D x) k) xs), k, arguments (map var xs))).
Proof. intros e f. unfold Contract.contract, left_over. now rewrite e, f. Qed.
Lemma contract_names D G k l : contract D = Some (G, k, l) -> exists s xs, reduce (len D) D (ids (len D)) = Some s /\ l = arguments (map (var (K := K)) xs) /\ NoDup xs /\
  (forall x, In x xs <-> x < len D /\ is_left s x = true) /\ k = compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))) /\ G = context (map (fun x => subst_ty (entry D x) k) xs).
Proof.
  unfold Contract.contract. destruct (reduce _ D _) as [s|] eqn:e; [|discriminate]. intros [= <- <- <-]. exists s, (left_over D s). unfold left_over.
  split; [reflexivity|]. split; [reflexivity|]. split; [apply NoDup_filter, seq_NoDup|]. split; [|now split].
  intros x. rewrite filter_In, in_seq. split; intros [h1 h2]; (split; [lia|exact h2]).
Qed.
(* No cell to contract *)
Lemma contract_nothing D : (forall c, c < len D -> to_go D (ids (len D)) c = false) -> contract D = Some (D, ids (len D), ids (len D)).
Proof.
  intros h. set (n := len D).
  assert (f : filter (is_left (ids (K := K) n)) (seq 0 n) = seq 0 n) by (rewrite (filter_ext_in _ (fun _ => true)); [apply filter_true|]; intros x _; apply is_left_ok, ids_lookup).
  assert (new : arguments (map (fun i => var (index_in i (seq 0 n))) (seq 0 n)) = ids (K := K) n).
  { apply arguments_ids. intros i lt. now rewrite index_seq. }
  rewrite (contract_result D (ids n) (seq 0 n)); [|apply reduce_done, next_none, h|exact f].
  cbn zeta. fold n. rewrite new, (proj2 (proj2 (subst_ids n))). rewrite (map_ext _ (entry D)) by (intros x; apply (subst_ids n)). unfold n. now rewrite context_entries, arguments_ids by reflexivity.
Qed.
End Run.
