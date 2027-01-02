(* The ordinal category of unary chains, with monotone maps. This is
   the one-dimensional chain geometry used by the unary composition
   head. The planar site also has branching trees and disk labels. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.Soundness Require Import SimplicialSets SimplicialPresheaves SimplicialPresheafRepresentables.

Definition unary_chain_site : PresheafSite :=
  {| site_object := nat;
     site_map := SimplexMap;
     site_identity := simplex_id;
     site_compose := @simplex_comp;
     site_compose_id_right := simplex_comp_id_right;
     site_compose_id_left := simplex_comp_id_left;
     site_compose_assoc := simplex_comp_assoc |}.

Definition unary_chain (n : nat) : SimplicialPresheaf unary_chain_site :=
  @representable_presheaf unary_chain_site n.

Definition unary_chain_site_map {m n} (f : SimplexMap m n) :
  SimplicialPresheafMap unary_chain_site (unary_chain m) (unary_chain n).
Proof.
  refine (Build_SimplicialPresheafMap unary_chain_site (unary_chain m) (unary_chain n)
    (fun T => discrete_simplicial_map (fun a : SimplexMap T m => simplex_comp f a)) _).
  intros X Y a. apply simplicial_map_ext. intros d b. apply simplex_comp_assoc.
Defined.

Lemma unary_chain_site_map_comp {l m n} (f : SimplexMap m n) (g : SimplexMap l m) :
  unary_chain_site_map (simplex_comp f g) =
  presheaf_map_comp (unary_chain_site_map f) (unary_chain_site_map g).
Proof.
  apply presheaf_map_ext. intros. apply simplicial_map_ext. intros.
  symmetry. apply simplex_comp_assoc.
Qed.

Definition unary_edge {n} (s t : SimplexVertex n) (ordered : proj1_sig s <= proj1_sig t) : SimplexMap 1 n.
Proof.
  refine (Build_SimplexMap 1 n (fun v => if Nat.eqb (proj1_sig v) 0 then s else t) _).
  intros [x hx] [y hy] less. cbn in *.
  destruct x as [|x], y as [|y]; cbn; lia.
Defined.

Definition unary_chain_first_vertex : SimplexMap 0 1 :=
  simplex_vertex_map 1 (exist _ 0 (Nat.le_0_l 1)).
Definition unary_chain_last_vertex : SimplexMap 0 1 :=
  simplex_vertex_map 1 (exist _ 1 (Nat.le_refl 1)).

Definition unary_chain_first_edge : SimplexMap 1 2 :=
  unary_edge (exist _ 0 (Nat.le_0_l 2)) (exist _ 1 (Nat.le_succ_diag_r 1)) (Nat.le_0_l 1).
Definition unary_chain_last_edge : SimplexMap 1 2 :=
  unary_edge (exist _ 1 (Nat.le_succ_diag_r 1)) (exist _ 2 (Nat.le_refl 2)) (Nat.le_succ_diag_r 1).
Definition unary_chain_long_edge : SimplexMap 1 2 :=
  unary_edge (exist _ 0 (Nat.le_0_l 2)) (exist _ 2 (Nat.le_refl 2)) (Nat.le_0_l 2).

Lemma unary_chain_joined_vertex :
  simplex_comp unary_chain_first_edge unary_chain_last_vertex =
  simplex_comp unary_chain_last_edge unary_chain_first_vertex.
Proof. apply simplex_map_ext. reflexivity. Qed.

Lemma unary_chain_long_first :
  simplex_comp unary_chain_long_edge unary_chain_first_vertex =
  simplex_comp unary_chain_first_edge unary_chain_first_vertex.
Proof. apply simplex_map_ext. reflexivity. Qed.

Lemma unary_chain_long_last :
  simplex_comp unary_chain_long_edge unary_chain_last_vertex =
  simplex_comp unary_chain_last_edge unary_chain_last_vertex.
Proof. apply simplex_map_ext. reflexivity. Qed.
