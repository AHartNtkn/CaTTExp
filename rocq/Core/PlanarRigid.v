(* Rigidity of planar trees, and the listing from the root (ledger S105 (i);
   notes/reviews/planar-rigidity-2026-12-23.md). For trees without cells
   (Core/PlanarTree.v): objects and nodes (X⃗ ▸ Y).

   [listing G x] lists the subtree above the edge x in an order in which every
   entry stands after the variables its type mentions: the subtrees of the
   inputs from left to right, then x, then the node that produces x. The
   checker uses it to put what is left after contraction in order.

   [rigid]: two maps of variables that both preserve the types of nodes (output
   and the order of inputs) from G to a G′ in which each edge has at most one
   producer, and that agree at an edge x, agree on all of [listing G x]. A
   bijection that preserves types sends the root to the root (the one edge that
   is no input), so a type-preserving bijection between two trees is determined,
   and an automorphism is the identity on every entry that the listing reaches.
   [covers] checks that the listing from the root reaches every entry. [covers]
   (and the order check in the examples) are run on the example trees only, not
   proved for every tree.

   With cells at the vertices: [listing2] and [rigid_cells] below, for the
   chain of cells at a vertex that cell_case accepts.

   Not here: higher cells at a vertex (globular rigidity beyond a chain), and
   that a bijection sends the root to the root, which is a hypothesis: the maps
   agree at the root. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Multimap Core.PlanarRule Core.PlanarTree.
Import ListNotations.

Local Abbreviation K := pname.

Section Rigid.
Variable G : Ctx K.
Definition producer0 (x : nat) := find (fun '(_, (_, y)) => Nat.eqb x y) (all_nodes G).
Fixpoint listing (fuel : nat) (x : nat) : list nat := match fuel with 0 => [x] | S f =>
  match producer0 x with
  | Some (n, (xs, _)) => flat_map (listing f) xs ++ [x; n]
  | None => [x] end end.
End Rigid.

Lemma producer0_in G x n xs y : producer0 G x = Some (n, (xs, y)) -> In (n, (xs, y)) (all_nodes G) /\ y = x.
Proof.
  unfold producer0. intros h. apply find_some in h as [i e]. split; [exact i|]. now apply Nat.eqb_eq in e.
Qed.

(* Each edge of G′ has at most one producer *)
Definition unique_out (G : Ctx K) : bool :=
  forallb (fun '(n, (xs, y)) => forallb (fun '(m, (ys, y')) => negb (Nat.eqb y y') || (Nat.eqb n m && list_eqb xs ys)) (all_nodes G)) (all_nodes G).
Lemma list_eqb_eq xs ys : list_eqb xs ys = true -> xs = ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys]; cbn; try discriminate; [reflexivity|].
  intros h. apply andb_true_iff in h as [h1 h2]. apply Nat.eqb_eq in h1. f_equal; [exact h1|]. now apply IH.
Qed.
Lemma unique_out_sound G n m xs ys y : unique_out G = true -> In (n, (xs, y)) (all_nodes G) -> In (m, (ys, y)) (all_nodes G) -> n = m /\ xs = ys.
Proof.
  unfold unique_out. intros u i j. rewrite forallb_forall in u. specialize (u _ i). cbn in u. rewrite forallb_forall in u.
  specialize (u _ j). cbn in u. rewrite Nat.eqb_refl in u. cbn in u. apply andb_true_iff in u as [e1 e2].
  split; [now apply Nat.eqb_eq|now apply list_eqb_eq].
Qed.

Section Map.
Variables (G G' : Ctx K) (phi psi : nat -> nat).
(* Both maps preserve the type of every node *)
Hypothesis phi_nodes : forall n xs y, In (n, (xs, y)) (all_nodes G) -> In (phi n, (map phi xs, phi y)) (all_nodes G').
Hypothesis psi_nodes : forall n xs y, In (n, (xs, y)) (all_nodes G) -> In (psi n, (map psi xs, psi y)) (all_nodes G').
Hypothesis unique : unique_out G' = true.

Lemma map_ext_in_eq (xs : list nat) : map phi xs = map psi xs -> forall x, In x xs -> phi x = psi x.
Proof.
  induction xs as [|a xs IH]; cbn; [tauto|]. intros e x [<-|i]; injection e as e1 e2; [exact e1|]. now apply IH.
Qed.

Theorem rigid fuel x : phi x = psi x -> forall i, In i (listing G fuel x) -> phi i = psi i.
Proof.
  revert x; induction fuel as [|f IH]; intros x ex i inl; cbn in inl.
  - destruct inl as [<-|[]]. exact ex.
  - destruct (producer0 G x) as [[n [xs y]]|] eqn:p.
    + destruct (producer0_in _ _ _ _ _ p) as [inn ->].
      pose proof (phi_nodes _ _ _ inn) as a. pose proof (psi_nodes _ _ _ inn) as b. rewrite ex in a.
      destruct (unique_out_sound _ _ _ _ _ _ unique a b) as [en exs].
      apply in_app_or in inl as [inl|inl].
      * apply in_flat_map in inl as [z [inz inl]]. apply (IH z); [|exact inl]. exact (map_ext_in_eq xs exs z inz).
      * destruct inl as [<-|[<-|[]]]; [exact ex|exact en].
    + destruct inl as [<-|[]]. exact ex.
Qed.
End Map.

(* The listing from the root reaches every entry *)
Definition covers (G : Ctx K) : bool :=
  match total G [] with
  | Some (_, _, z) => let l := listing G (S (length (es G))) z in forallb (fun '(i, _) => mem i l) (es G)
  | None => false end.

(* Cells at the vertices: several nodes of one type at a vertex, joined by
   cells into one chain (the case Core/PlanarTree.v's cell_case accepts). The
   listing at an edge x takes the input subtrees, then x, then the start of the
   chain of producers of x (the producer that no cell enters), then along the
   chain each next node and the cell into it. Rigidity at the vertex is then
   globular rigidity of a chain: the start is determined because a bijection
   that preserves types sends a node no cell enters to one no cell enters
   (hypothesis [*_reflect]), and each next step because each node of G′ has at
   most one cell out of it. *)
Section Cells.
Variable G : Ctx K.
Definition incoming (n : nat) := existsb (fun '(_, (_, b)) => Nat.eqb n b) (cells G).
Definition start (x : nat) := find (fun '(n, (_, y)) => Nat.eqb x y && negb (incoming n)) (all_nodes G).
Definition out_cell (n : nat) := find (fun '(_, (a, _)) => Nat.eqb n a) (cells G).
Fixpoint chain_l (fuel : nat) (n : nat) : list nat := match fuel with 0 => [] | S f =>
  match out_cell n with Some (c, (_, m)) => m :: c :: chain_l f m | None => [] end end.
Fixpoint listing2 (fuel : nat) (x : nat) : list nat := match fuel with 0 => [x] | S f =>
  match start x with
  | Some (n, (xs, _)) => flat_map (listing2 f) xs ++ [x; n] ++ chain_l (S f) n
  | None => [x] end end.
(* At most one start of each chain, and at most one cell out of each node *)
Definition unique_start : bool :=
  forallb (fun '(n, (xs, y)) => forallb (fun '(m, (ys, y')) =>
    negb (Nat.eqb y y' && negb (incoming n) && negb (incoming m)) || (Nat.eqb n m && list_eqb xs ys)) (all_nodes G)) (all_nodes G).
Definition unique_cell : bool :=
  forallb (fun '(c, (a, b)) => forallb (fun '(d, (a', b')) => negb (Nat.eqb a a') || (Nat.eqb c d && Nat.eqb b b')) (cells G)) (cells G).
End Cells.

Lemma start_in G x n xs y : start G x = Some (n, (xs, y)) -> In (n, (xs, y)) (all_nodes G) /\ y = x /\ incoming G n = false.
Proof.
  unfold start. intros h. apply find_some in h as [i e]. apply andb_true_iff in e as [e1 e2].
  apply Nat.eqb_eq in e1. apply negb_true_iff in e2. auto.
Qed.
Lemma out_cell_in G n c a m : out_cell G n = Some (c, (a, m)) -> In (c, (a, m)) (cells G) /\ a = n.
Proof.
  unfold out_cell. intros h. apply find_some in h as [i e]. apply Nat.eqb_eq in e. auto.
Qed.
Lemma unique_start_sound G n m xs ys y : unique_start G = true -> In (n, (xs, y)) (all_nodes G) -> In (m, (ys, y)) (all_nodes G) ->
  incoming G n = false -> incoming G m = false -> n = m /\ xs = ys.
Proof.
  unfold unique_start. intros u i j a b. rewrite forallb_forall in u. specialize (u _ i). cbn in u. rewrite forallb_forall in u.
  specialize (u _ j). cbn in u. rewrite Nat.eqb_refl, a, b in u. cbn in u. apply andb_true_iff in u as [e1 e2].
  split; [now apply Nat.eqb_eq|now apply list_eqb_eq].
Qed.
Lemma unique_cell_sound G c d a b b' : unique_cell G = true -> In (c, (a, b)) (cells G) -> In (d, (a, b')) (cells G) -> c = d /\ b = b'.
Proof.
  unfold unique_cell. intros u i j. rewrite forallb_forall in u. specialize (u _ i). cbn in u. rewrite forallb_forall in u.
  specialize (u _ j). cbn in u. rewrite Nat.eqb_refl in u. cbn in u. apply andb_true_iff in u as [e1 e2].
  split; now apply Nat.eqb_eq.
Qed.

Section MapCells.
Variables (G G' : Ctx K) (phi psi : nat -> nat).
Hypothesis phi_nodes : forall n xs y, In (n, (xs, y)) (all_nodes G) -> In (phi n, (map phi xs, phi y)) (all_nodes G').
Hypothesis psi_nodes : forall n xs y, In (n, (xs, y)) (all_nodes G) -> In (psi n, (map psi xs, psi y)) (all_nodes G').
Hypothesis phi_cells : forall c a b, In (c, (a, b)) (cells G) -> In (phi c, (phi a, phi b)) (cells G').
Hypothesis psi_cells : forall c a b, In (c, (a, b)) (cells G) -> In (psi c, (psi a, psi b)) (cells G').
(* A cell into the image of n comes from a cell into n *)
Hypothesis phi_reflect : forall n, incoming G' (phi n) = true -> incoming G n = true.
Hypothesis psi_reflect : forall n, incoming G' (psi n) = true -> incoming G n = true.
Hypothesis ustart : unique_start G' = true.
Hypothesis ucell : unique_cell G' = true.

Lemma not_incoming f (h : forall n, incoming G' (f n) = true -> incoming G n = true) n : incoming G n = false -> incoming G' (f n) = false.
Proof. intros e. destruct (incoming G' (f n)) eqn:e'; [|reflexivity]. rewrite (h n e') in e. discriminate. Qed.

Lemma rigid_chain fuel n : phi n = psi n -> forall i, In i (chain_l G fuel n) -> phi i = psi i.
Proof.
  revert n; induction fuel as [|f IH]; intros n en i inl; cbn in inl; [destruct inl|].
  destruct (out_cell G n) as [[c [a m]]|] eqn:o; [|destruct inl].
  destruct (out_cell_in _ _ _ _ _ o) as [inc ->].
  pose proof (phi_cells _ _ _ inc) as p. pose proof (psi_cells _ _ _ inc) as q. rewrite en in p.
  destruct (unique_cell_sound _ _ _ _ _ _ ucell p q) as [ec em].
  destruct inl as [<-|[<-|inl]]; [exact em|exact ec|]. exact (IH m em i inl).
Qed.

Theorem rigid_cells fuel x : phi x = psi x -> forall i, In i (listing2 G fuel x) -> phi i = psi i.
Proof.
  revert x; induction fuel as [|f IH]; intros x ex i inl; simpl listing2 in inl.
  - destruct inl as [<-|[]]. exact ex.
  - destruct (start G x) as [[n [xs y]]|] eqn:p.
    + destruct (start_in _ _ _ _ _ p) as [inn [-> noin]].
      pose proof (phi_nodes _ _ _ inn) as a. pose proof (psi_nodes _ _ _ inn) as b. rewrite ex in a.
      destruct (unique_start_sound _ _ _ _ _ _ ustart a b (not_incoming _ phi_reflect _ noin) (not_incoming _ psi_reflect _ noin)) as [en exs].
      apply in_app_or in inl as [inl|inl].
      * apply in_flat_map in inl as [z [inz inl]]. apply (IH z); [|exact inl]. exact (map_ext_in_eq _ _ xs exs z inz).
      * destruct inl as [<-|[<-|inl]]; [exact ex|exact en|]. exact (rigid_chain (S f) n en i inl).
    + destruct inl as [<-|[]]. exact ex.
Qed.
End MapCells.

Definition covers2 (G : Ctx K) (z : nat) : bool :=
  let l := listing2 G (S (length (es G))) z in forallb (fun '(i, _) => mem i l) (es G).
