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
   [covers] checks that the listing from the root reaches every entry.

   Not here: cells at the vertices (each vertex then needs globular rigidity),
   and the statement that a bijection sends the root to the root. *)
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
