(* Planarity witnesses can be aligned using uniqueness of their syntactic proofs. *)
From Stdlib Require Import Arith.PeanoNat Arith.Peano_dec Lists.List Logic.Eqdep_dec.
From CaTTExp.Kernel Require Import Coherence Equal.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import Equality.
Import ListNotations.

Local Definition decidable_type_eq (A B : ty) : {A = B} + {A <> B}.
Proof.
  destruct (eqty A B) eqn:test.
  - left. now apply syntax_eqb_eq.
  - right. intro same. apply syntax_eqb_eq in same. congruence.
Defined.

Local Lemma type_eq_proof_unique (A B : ty) (p q : A = B) : p = q.
Proof. apply UIP_dec, decidable_type_eq. Qed.

Local Lemma globular_eta D g A P (p : globular D g A P) :
  match P as G return globular D g A G -> Prop with
  | Glob x Ps => fun q => exists equal branches, q = pss D g A x Ps equal branches
  end p.
Proof. destruct p; eauto. Qed.

Local Lemma globulars_eta D g A X Ps (p : globulars D g A X Ps) :
  match Ps as rest return globulars D g A X rest -> Prop with
  | [] => fun q => q = ps_nil D g A X
  | (P,y) :: tail => fun q => exists shape equal branches,
      q = ps_cons D g A X P y tail shape equal branches
  end p.
Proof. destruct p; eauto. Qed.

Scheme globular_proof_ind := Induction for globular Sort Prop
  with globulars_proof_ind := Induction for globulars Sort Prop.
Combined Scheme globular_proof_induction from globular_proof_ind, globulars_proof_ind.

Local Lemma globular_proof_unique D g :
  (forall A P (p q : globular D g A P), p = q) /\
  (forall A X Ps (p q : globulars D g A X Ps), p = q).
Proof.
  apply globular_proof_induction.
  - intros A x Ps equal branches IH q.
    destruct (globular_eta D g A (Glob x Ps) q) as (e & tail & ->).
    now rewrite (type_eq_proof_unique _ _ equal e), (IH tail).
  - intros A x q. symmetry. exact (globulars_eta D g A x [] q).
  - intros A x P y Ps face IHface equal rest IHrest q.
    destruct (globulars_eta D g A x ((P,y)::Ps) q) as (head & e & tail & ->).
    now rewrite (IHface head), (type_eq_proof_unique _ _ equal e), (IHrest tail).
Qed.

Local Lemma planar_eta D T (p : planar D T) :
  match T as S return planar D S -> Prop with
  | Edge X => fun q => exists typed, q = planar_edge D X typed
  | Vertex P g Y children => fun q => exists typed bound shape branches,
      q = planar_vertex D P g Y children typed bound shape branches
  end p.
Proof. destruct p; eauto 10. Qed.

Local Lemma forall_eta {A : Type} (P : A -> Prop) xs (p : Forall P xs) :
  match xs as zs return Forall P zs -> Prop with
  | [] => fun q => q = Forall_nil P
  | x :: rest => fun q => exists typed branches, q = Forall_cons x typed branches
  end p.
Proof. destruct p; eauto. Qed.

Lemma planar_proof_unique D T (p q : planar D T) : p = q.
Proof.
  revert p q. induction T as [X|P gap Y children IH] using nested_tree_ind; intros p q.
  - destruct (planar_eta D (Edge X) p) as (e & ->).
    destruct (planar_eta D (Edge X) q) as (e' & ->).
    now rewrite (type_eq_proof_unique _ _ e e').
  - destruct (planar_eta D (Vertex P gap Y children) p) as (e & l & g & f & ->).
    destruct (planar_eta D (Vertex P gap Y children) q) as (e' & l' & g' & f' & ->).
    rewrite (type_eq_proof_unique _ _ e e'), (Peano_dec.le_unique _ _ l l'),
      (proj1 (globular_proof_unique D gap) _ _ g g').
    f_equal.
    clear e e' l l' g g' P gap Y.
    revert f f'. induction IH as [|child children same _ IH].
    + intros a b. now rewrite (forall_eta _ [] a), (forall_eta _ [] b).
    + intros a b. destruct (forall_eta _ (child :: children) a) as (head & tail & ->).
      destruct (forall_eta _ (child :: children) b) as (head' & tail' & ->).
      now rewrite (same head head'), (IH tail tail').
Qed.
