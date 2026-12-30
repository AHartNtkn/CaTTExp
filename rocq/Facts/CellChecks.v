(* The positive-dimensional search on pastings, and the finite boundary-order argument. *)
From CaTTExp.Checker Require Import Decide CellOrder CellSearch.
From CaTTExp.Facts Require Import BoundaryOrder CellOrderChecks CellSolver CheckerLists GeneratorChecks TreeChecks TreeEnumeration.

Theorem zero_boundary_empty_under_order D (admissible : gcell -> Prop) (R : gcell -> gcell -> Prop)
    (decide : forall G H, R G H \/ ~ R G H)
    (irreflexive : forall G, ~ R G G)
    (transitive : forall F G H, R F G -> R G H -> R F H)
    (faces_ordered : forall G s H, admissible G -> In (s, H) (boundary D G) ->
      if s then R H G else R G H)
    (negative_face : forall G, admissible G -> exists H, In (true, H) (boundary D G))
    z : Forall admissible z -> Permutation (part D false z) (part D true z) -> z = [].
Proof.
  intros valid zero. destruct z as [|head tail]; [reflexivity|]. exfalso.
  destruct (finite_minimal R decide irreflexive transitive (head :: tail) ltac:(discriminate))
    as (G & inside & minimal).
  rewrite Forall_forall in valid.
  destruct (negative_face G (valid G inside)) as [H negative].
  assert (occurs : In H (part D true (head :: tail))).
  { apply face_in_part. now exists G. }
  symmetry in zero. apply (Permutation_in H zero) in occurs.
  apply face_in_part in occurs as (F & in_chain & positive).
  apply (minimal F in_chain). eapply transitive.
  - exact (faces_ordered F false H (valid F in_chain) positive).
  - exact (faces_ordered G true H (valid G inside) negative).
Qed.

Lemma positive_chain_zero_boundary D xs g Xs Z n z :
  NoDup xs -> pasting D xs ->
  Forall (fun G => piece D xs G Xs Z /\ degree D G = S n /\ stands D g 0 G) z ->
  Permutation (part D false z) (part D true z) -> z = [].
Proof.
  intros distinct pasted allowed zero.
  destruct (pasting_boundary_order D xs distinct pasted)
    as (R & decide & irrefl & trans & ordered & faces).
  eapply (zero_boundary_empty_under_order D _ R decide irrefl trans);
    [| |exact allowed|exact zero].
  - intros G s H [formed _] boundary. exact (ordered Xs Z G H s formed boundary).
  - intros G [formed [dimension _]]. apply (faces Xs Z G true formed).
    rewrite dimension. apply Nat.lt_0_succ.
Qed.

Section PositiveCells.
Context (D : look) (xs : list nat) (g : nat) (Xs : list nat) (Z n : nat) (a b : list gcell).
Context (distinct : NoDup xs) (pasted : pasting D xs).

Local Abbreviation generators :=
  (filter (fun G => (degree D G =? S n) && stands_b D g 0 G) (gens_of D xs Z Xs)).
Local Abbreviation chains := (cell_solutions (map (candidate_of D) generators) a b).
Local Abbreviation admissible := (fun G => piece D xs G Xs Z /\ degree D G = S n /\ stands D g 0 G).

Local Lemma generators_reflect G : In G generators <-> admissible G.
Proof.
  rewrite filter_In, andb_true_iff, Nat.eqb_eq, stands_b_reflect.
  split; intros [recognized checked]; split; [now apply gens_of_sound|exact checked|
    now apply gens_of_complete|exact checked].
Qed.

Local Lemma names_checked :
  mem Z xs && forallb (fun X => mem X xs) Xs = true <->
  Forall (fun X => In X xs) Xs /\ In Z xs.
Proof.
  rewrite andb_true_iff, mem_true_iff, forallb_forall, Forall_forall.
  setoid_rewrite mem_true_iff. tauto.
Qed.

Local Lemma checked_chain_sound z :
  Forall (fun X => In X xs) Xs -> In Z xs -> In z chains -> is_cell D xs g Xs Z (S n) a b z.
Proof.
  intros inputs target found.
  apply cell_solutions_sound in found as [identified balance].
  repeat split; try assumption.
  eapply Forall_impl; [|exact identified]. intros G listed. now apply generators_reflect.
Qed.

Local Lemma checked_chain_complete z :
  is_cell D xs g Xs Z (S n) a b z -> exists out, In out chains /\ Permutation out z.
Proof.
  intros (_ & _ & formed & balance).
  assert (identified : Forall (fun G => In G generators) z).
  { eapply Forall_impl; [|exact formed]. intros G shape. now apply generators_reflect. }
  assert (all_formed : Forall admissible generators).
  { apply Forall_forall. intros G listed. now apply generators_reflect. }
  apply cell_solutions_complete; [| |exact identified|exact balance].
  - apply (order_candidates_pasting_complete D xs Xs Z); try assumption.
    eapply Forall_impl; [|exact all_formed]. intros G [piece_ok _]. exact piece_ok.
  - destruct (pasting_boundary_order D xs distinct pasted) as (R & _ & _ & _ & _ & faces).
    eapply Forall_impl; [|exact all_formed]. intros G [piece_ok [dimension _]] absent.
    destruct (faces Xs Z G true piece_ok ltac:(rewrite dimension; apply Nat.lt_0_succ)) as (H & face).
    assert (occurs : In H (part D true [G])) by (apply face_in_part; exists G; now split; [left|]).
    now rewrite absent in occurs.
Qed.

Theorem find_cells_sound z :
  In z (find_cells D xs g Xs Z (S n) a b) -> is_cell D xs g Xs Z (S n) a b z.
Proof.
  unfold find_cells.
  destruct (mem Z xs && forallb (fun X => mem X xs) Xs) eqn:present; [|contradiction].
  apply names_checked in present as [inputs target].
  now apply checked_chain_sound.
Qed.

Theorem find_cells_complete z :
  is_cell D xs g Xs Z (S n) a b z ->
  exists out, In out (find_cells D xs g Xs Z (S n) a b) /\ Permutation out z.
Proof.
  intros valid. destruct valid as (inputs & target & formed & balance).
  unfold find_cells. rewrite (proj2 names_checked (conj inputs target)).
  apply checked_chain_complete. repeat split; assumption.
Qed.

Theorem is_cell_length_bound z :
  is_cell D xs g Xs Z (S n) a b z ->
  length z <= length generators * length a.
Proof.
  intros valid.
  destruct (checked_chain_complete z valid) as (out & listed & same).
  apply Permutation_length in same. rewrite <- same.
  exact (cell_solutions_length_bound D generators a b out listed).
Qed.

Theorem find_cells_nonempty :
  find_cells D xs g Xs Z (S n) a b <> [] <->
  exists z, is_cell D xs g Xs Z (S n) a b z.
Proof.
  split.
  - destruct (find_cells D xs g Xs Z (S n) a b) as [|z zs] eqn:listed; [contradiction|].
    intros _. exists z. apply find_cells_sound. rewrite listed. now left.
  - intros [z valid] empty.
    destruct (find_cells_complete z valid) as [out [listed _]].
    now rewrite empty in listed.
Qed.

Theorem find_cell_sound z :
  find_cell D xs g Xs Z (S n) a b = Some z -> exactly_one (is_cell D xs g Xs Z (S n) a b) z.
Proof.
  unfold find_cell.
  set (solutions := find_cells D xs g Xs Z (S n) a b).
  assert (accepted_search : all_same solutions = Some z ->
    In z solutions /\ forall w, In w solutions -> Permutation z w).
  { unfold all_same. destruct solutions as [|head tail]; [discriminate|].
    destruct (forallb (perm head) tail) eqn:same; [|discriminate].
    injection 1 as <-. split; [now left|].
    intros w [<-|inside]; [reflexivity|].
    apply perm_sound. rewrite forallb_forall in same. now apply same. }
  intros accepted. apply accepted_search in accepted as [found same].
  split; [now apply find_cells_sound|].
  intros z' valid. destruct (find_cells_complete z' valid) as (out & listed & permuted).
  transitivity out; [now apply same|exact permuted].
Qed.

Theorem find_cell_complete z :
  exactly_one (is_cell D xs g Xs Z (S n) a b) z ->
  exists out, find_cell D xs g Xs Z (S n) a b = Some out /\ Permutation z out.
Proof.
  intros [valid unique].
  destruct (find_cells_complete z valid) as (out & listed & _).
  assert (all_valid : forall w, In w (find_cells D xs g Xs Z (S n) a b) -> Permutation z w).
  { intros w present. apply unique. now apply find_cells_sound. }
  unfold find_cell, all_same.
  destruct (find_cells D xs g Xs Z (S n) a b) as [|head tail]; [contradiction|].
  exists head. split; [|apply all_valid; now left].
  assert (same : forallb (perm head) tail = true).
  { rewrite forallb_forall. intros w inside. apply perm_complete.
    transitivity z; [symmetry|]; apply all_valid; [now left|now right]. }
  now rewrite same.
Qed.
End PositiveCells.
