(* Every ordered planar tensor piece has a strongly loop-free unital basis. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import BasisAtoms ComplexOrder DirectedComplex.
From CaTTExp.FreeStructure Require Import GlobeAtoms GlobeComplex GlobeOrder PlanarPieces TensorAtoms.

Lemma vertex_variables_nodup T V :
  NoDup (tree_vars T) -> In V (tree_vertices T) -> NoDup (vertex_variables V).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [now intros _ []|].
  intros distinct [<-|inside].
  - cbn [tree_vars vertex_variables] in *.
    apply NoDup_cons_iff in distinct as [_ tail].
    now apply NoDup_app_remove_r in tail.
  - apply in_flat_map in inside as (T & branch & inside).
    rewrite Forall_forall in IH. apply (IH T branch); [|exact inside].
    apply NoDup_cons_iff in distinct as [_ tail].
    apply NoDup_app_remove_l in tail.
    destruct (in_split _ _ branch) as (left & right & ->).
    rewrite flat_map_app in tail. cbn [flat_map] in tail.
    apply NoDup_app_remove_l in tail. now apply NoDup_app_remove_r in tail.
Qed.

Theorem vertex_complex_boundary_terms_ordered D V (typed : vertex_globular D V) :
  NoDup (vertex_variables V) -> ordered_boundary_terms (vertex_complex D V typed).
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  cbn [vertex_variables vertex_complex]. apply lambda_boundary_terms_ordered.
Qed.

Local Lemma vertex_factors_property D (property : directed_complex -> Prop)
    (each : forall V (typed : vertex_globular D V),
      NoDup (vertex_variables V) -> property (vertex_complex D V typed)) vs typed :
  Forall (fun V => NoDup (vertex_variables V)) vs ->
  Forall property (vertex_complexes D vs typed).
Proof.
  intros distinct. revert typed.
  induction distinct as [|V vs head tail IH]; intros typed; cbn [vertex_complexes].
  - constructor.
  - constructor; [now apply each|apply IH].
Qed.

Local Lemma gap_factors_nodup T g :
  NoDup (tree_vars T) -> Forall (fun V => NoDup (vertex_variables V)) (gap_factors T g).
Proof.
  intros distinct. apply Forall_forall. intros V occurs.
  apply gap_factors_spec in occurs as (site & _).
  apply (vertex_variables_nodup T V distinct).
  apply (Permutation_in V (word_vertices_exact T)). now apply (gap_vertex_word T g).
Qed.

Theorem piece_complex_boundary_terms_ordered D T (typed : planar D T) g :
  NoDup (tree_vars T) -> ordered_boundary_terms (piece_complex D T typed g).
Proof.
  intros distinct. unfold piece_complex.
  apply tensor_product_boundary_terms_ordered, vertex_factors_property.
  - apply vertex_complex_boundary_terms_ordered.
  - now apply gap_factors_nodup.
Qed.

Local Lemma vertex_complex_unital D V (typed : vertex_globular D V) :
  NoDup (vertex_variables V) -> unital_basis (vertex_complex D V typed).
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  cbn [vertex_variables vertex_complex]. apply lambda_unital_basis.
Qed.

Theorem piece_complex_unital_basis D T (typed : planar D T) g :
  NoDup (tree_vars T) -> unital_basis (piece_complex D T typed g).
Proof.
  intros distinct. unfold piece_complex.
  apply tensor_product_unital_basis, vertex_factors_property.
  - apply vertex_complex_unital.
  - now apply gap_factors_nodup.
Qed.

Local Definition vertex_basis_eq_dec D V (typed : vertex_globular D V) :
  forall a b : dc_basis (vertex_complex D V typed), {a = b} + {a <> b}.
Proof.
  destruct V as [X|P g Y Ts]; [contradiction|].
  exact (lambda_basis_eq_dec D _ P g typed).
Defined.

Local Fixpoint vertex_product_eq_dec D vs {struct vs} :
  forall typed, forall a b : dc_basis (tensor_product (vertex_complexes D vs typed)),
    {a = b} + {a <> b}.
Proof.
  destruct vs as [|V vs]; intros typed.
  - change (forall a b : unit, {a = b} + {a <> b}). decide equality.
  - intros [a rest] [b tail].
    destruct (vertex_basis_eq_dec D V (Forall_inv typed) a b) as [same_head|different_head].
    + destruct (vertex_product_eq_dec D vs (Forall_inv_tail typed) rest tail) as [same_tail|different_tail].
      * left. now rewrite same_head, same_tail.
      * right. intros same. apply different_tail. now injection same.
    + right. intros same. apply different_head. now injection same.
Defined.

Definition piece_basis_eq_dec D T (typed : planar D T) g :
  forall a b : dc_basis (piece_complex D T typed g), {a = b} + {a <> b} :=
  vertex_product_eq_dec D (gap_factors T g) (gap_factors_typed D T g typed).

Theorem piece_complex_strongly_loop_free D T (typed : planar D T) g :
  NoDup (tree_vars T) ->
  strongly_loop_free (piece_complex D T typed g) (piece_basis_eq_dec D T typed g).
Proof. intros distinct. now apply ordered_terms_strongly_loop_free, piece_complex_boundary_terms_ordered. Qed.

Section ConnectedPieceOrder.
Context (D : look) (T : tree) (typed : planar D T) (S : tree)
  (connected : connected_subtree S T) (g : nat)
  (xs : list nat) (survivors : Permutation (tree_vars T) xs).

Local Abbreviation piece_typed := (proj1 (connected_subtree_properties D T S connected) typed).

Theorem connected_piece_complex_unital_basis :
  NoDup xs -> unital_basis (piece_complex D S piece_typed g).
Proof.
  intro distinct. apply piece_complex_unital_basis.
  exact (connected_subtree_survivors_nodup S T xs connected survivors distinct).
Qed.

Theorem connected_piece_complex_strongly_loop_free :
  NoDup xs ->
  strongly_loop_free (piece_complex D S piece_typed g) (piece_basis_eq_dec D S piece_typed g).
Proof.
  intro distinct. apply piece_complex_strongly_loop_free.
  exact (connected_subtree_survivors_nodup S T xs connected survivors distinct).
Qed.
End ConnectedPieceOrder.
