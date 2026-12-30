(* Canonical vertex tables and their ordered tensor rows. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu PlanarPieces TensorTables BasisAtoms.
Import ListNotations.

(* A finite list of full vertex tables. Its product follows the given
   order, including the empty product at the end of the word. *)
Inductive vertex_tables : list directed_complex -> Type :=
| vertex_tables_nil : vertex_tables []
| vertex_tables_cons K Ks n (x : nu K n) (rest : vertex_tables Ks) :
    vertex_tables (K :: Ks).

Fixpoint vertex_tables_degree Ks (vs : vertex_tables Ks) : nat :=
  match vs with
  | vertex_tables_nil => O
  | vertex_tables_cons _ _ n _ rest => (n + vertex_tables_degree _ rest)%nat
  end.

Fixpoint tensor_vertex_tables Ks (vs : vertex_tables Ks) :
    nu (tensor_product Ks) (vertex_tables_degree Ks vs).
Proof.
  destruct vs as [|K Ks n x rest].
  - exact (exist _ point_table (atom_cell _ _ _ (point_basis_atom tt))).
  - pose (y := tensor_vertex_tables Ks rest).
    exact (exist _ (tensor_table K (tensor_product Ks) (proj1_sig x) (proj1_sig y))
      (tensor_table_cell K (tensor_product Ks) n (vertex_tables_degree Ks rest)
        _ _ (proj2_sig x) (proj2_sig y))).
Defined.

Fixpoint globe_last (x : nat) (branches : list (globe * nat)) : nat :=
  match branches with [] => x | (_,y) :: rest => globe_last y rest end.

Fixpoint globe_height (P : globe) : nat :=
  match P with Glob _ branches =>
    (fix heights bs := match bs with
    | [] => O
    | (Q,_) :: rest => Nat.max (S (globe_height Q)) (heights rest)
    end) branches
  end.

(* Positive rows concatenate the preceding rows of the branches. *)
Fixpoint globe_rows (P : globe) (i : nat) (side : bool) : list nat :=
  match P with
  | Glob s bs =>
    match i with
    | O => [if side then globe_last s bs else s]
    | S j =>
      (fix rows branches :=
        match branches with
        | [] => []
        | (Q, _) :: tail => globe_rows Q j side ++ rows tail
        end) bs
    end
  end.

Definition vertex_globe_height V :=
  match V with Edge _ => O | Vertex P _ _ _ => globe_height P end.

Definition vertex_globe_rows V i side :=
  match V with Edge _ => [] | Vertex P _ _ _ => globe_rows P i side end.

(* The ambient vertex list indexes the labels that may occur in each table. *)
Inductive canonical_vertex_tables D :
  forall vertices (typed : Forall (vertex_globular D) vertices),
    vertex_tables (vertex_complexes D vertices typed) -> Prop :=
| canonical_vertex_tables_nil typed :
    canonical_vertex_tables D [] typed vertex_tables_nil
| canonical_vertex_tables_cons V vertices typed n
    (x : nu (vertex_complex D V (Forall_inv typed)) n)
    (tail : vertex_tables (vertex_complexes D vertices (Forall_inv_tail typed))) :
    n = vertex_globe_height V ->
    (forall i side, map (vertex_basis_name D V (Forall_inv typed)) (proj1_sig x i side) =
      vertex_globe_rows V i side) ->
    canonical_vertex_tables D vertices (Forall_inv_tail typed) tail ->
    canonical_vertex_tables D (V :: vertices) typed (vertex_tables_cons _ _ n x tail).

(* Decode the tensor table into ordered lists of vertex declaration names. *)
Fixpoint total_label_rows (vertices : list tree) (i : nat) (side : bool) : list (list nat) :=
  match vertices with
  | [] => match i with O => [[]] | S _ => [] end
  | V :: rest =>
    flat_map (fun j =>
      map (fun '(name, labels) => name :: labels)
        (list_prod (vertex_globe_rows V j side)
          (total_label_rows rest (i - j)%nat (tensor_side j side))))
      (seq 0 (S i))
  end.

Definition vertices_height vs :=
  fold_right (fun V n => (vertex_globe_height V + n)%nat) O vs.
