(* Componentwise positive chain maps yield strict relational functors. *)
From Stdlib Require Import Lists.List.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu NuStrictMaps TensorComposition
  PositiveTransport PositiveTensorTransport.

Definition constant_positive_map A K B L (b : B) f (preserves : positive_chain_map K L f) :
    strict_component_map A K B L.
Proof.
  refine {| strict_action := fun n x => (b, positive_transport_nu K L f preserves n (snd x)) |}.
  - intros n x y [_ same]. split; [reflexivity|]. now apply positive_transport_respects.
  - intros. split; [reflexivity|apply positive_transport_face].
  - intros. split; [reflexivity|apply positive_transport_identity].
  - intros n k below a x y matching. cbn [fst snd].
    repeat split; [now apply positive_map_table_matches|apply positive_map_table_compose].
Defined.

Lemma positive_graph_certificate_agrees A B K L (b b' : B) f g
    (cf : positive_chain_map K L f) (cg : positive_chain_map K L g) :
  b = b' -> (forall c, f c = g c) ->
  forall n (x : component_cells A K n),
    component_equal (strict_action (constant_positive_map A K B L b f cf) n x)
      (strict_action (constant_positive_map A K B L b' g cg) n x).
Proof.
  intros same terms n x. split; [exact same|].
  intros i side test. cbn [constant_positive_map strict_action positive_transport_nu snd proj1_sig].
  rewrite !row_positive_map. apply BasisTransport.row_test_agree. intro c.
  unfold positive_test. now rewrite terms.
Qed.

Definition positive_component_certificate (A : Type) K (B : Type) L :=
  A -> B -> (dc_basis K -> list (dc_basis L)) -> Prop.

Definition positive_component_relation {A K B L} (Cert : positive_component_certificate A K B L) :
    component_relation A K B L :=
  fun n x y => exists b f (cf : positive_chain_map K L f),
    Cert (fst x) b f /\ strict_map_graph (constant_positive_map A K B L b f cf) n x y.

Section Strictness.
Context {A K B L} (Cert : positive_component_certificate A K B L).
Context (total : forall a, exists b f, positive_chain_map K L f /\ Cert a b f).
Context (unique : forall a b b' f g, positive_chain_map K L f -> positive_chain_map K L g ->
  Cert a b f -> Cert a b' g ->
  b = b' /\ forall c, f c = g c).

Local Lemma witness_change n (x : component_cells A K n) y b b' f g cf cg :
  Cert (fst x) b f -> Cert (fst x) b' g ->
  strict_map_graph (constant_positive_map A K B L b f cf) n x y ->
  strict_map_graph (constant_positive_map A K B L b' g cg) n x y.
Proof.
  intros left right acted.
  destruct (unique _ _ _ _ _ cf cg left right) as [same basis].
  unfold strict_map_graph in *.
  eapply NuStrictMaps.component_equal_trans; [|exact acted].
  apply NuStrictMaps.component_equal_sym.
  now apply positive_graph_certificate_agrees.
Qed.

Theorem positive_component_relation_strict : strict_component_relation (positive_component_relation Cert).
Proof.
  constructor.
  - intros n x. destruct (total (fst x)) as (b & f & cf & cert).
    exists (strict_action (constant_positive_map A K B L b f cf) n x).
    exists b, f, cf. split; [exact cert|apply NuStrictMaps.component_equal_refl].
  - intros n x y z (b & f & cf & cert & left) (b' & g & cg & cert' & right).
    eapply (rel_single_valued (strict_map_graph_strict _ _ _ _ (constant_positive_map A K B L b f cf)));
      [exact left|].
    exact (witness_change n x z b' b g f cg cf cert' cert right).
  - intros n x x' y y' eq_x eq_y (b & f & cf & cert & acted).
    exists b, f, cf. split.
    + now rewrite <- (proj1 eq_x).
    + eapply (rel_respects (strict_map_graph_strict _ _ _ _ (constant_positive_map A K B L b f cf)));
        eassumption.
  - intros n k side x y below (b & f & cf & cert & acted).
    exists b, f, cf. split; [exact cert|].
    eapply (rel_faces _ (strict_map_graph_strict _ _ _ _ (constant_positive_map A K B L b f cf)));
      eassumption.
  - intros n x y (b & f & cf & cert & acted).
    exists b, f, cf. split; [exact cert|].
    eapply (rel_identities (strict_map_graph_strict _ _ _ _ (constant_positive_map A K B L b f cf)));
      eassumption.
  - intros n k below a x y matching u w (b & f & cf & cert & left) (b' & g & cg & cert' & right).
    pose proof (witness_change n (a,y) w b' b g f cg cf cert' cert right) as right'.
    destruct (rel_composition (strict_map_graph_strict _ _ _ _ (constant_positive_map A K B L b f cf))
      n k below a x y matching u w left right') as (target_matching & fixed & glued).
    exists target_matching. split; [exact fixed|]. exists b, f, cf. now split.
Qed.
End Strictness.

Section Tensor.
Context {A B C D K L M N}
  (left : positive_component_certificate A K C M) (right : positive_component_certificate B L D N).

Definition tensor_positive_certificate :
    positive_component_certificate (A * B) (tensor_complex K L) (C * D) (tensor_complex M N) :=
  fun parts image h => exists f g, positive_chain_map K M f /\ positive_chain_map L N g /\
    left (fst parts) (fst image) f /\ right (snd parts) (snd image) g /\
    h = positive_tensor_map K L M N f g.

Theorem positive_tensor_relation_strict :
  (forall a, exists c f, positive_chain_map K M f /\ left a c f) ->
  (forall b, exists d g, positive_chain_map L N g /\ right b d g) ->
  (forall a c c' f f', positive_chain_map K M f -> positive_chain_map K M f' ->
    left a c f -> left a c' f' -> c = c' /\ forall k, f k = f' k) ->
  (forall b d d' g g', positive_chain_map L N g -> positive_chain_map L N g' ->
    right b d g -> right b d' g' -> d = d' /\ forall l, g l = g' l) ->
  strict_component_relation (positive_component_relation tensor_positive_certificate).
Proof.
  intros total_left total_right unique_left unique_right.
  apply positive_component_relation_strict.
  - intros [a b]. destruct (total_left a) as (c & f & cf & cert_f).
    destruct (total_right b) as (d & g & cg & cert_g).
    exists (c,d), (positive_tensor_map K L M N f g). split.
    + now apply positive_tensor_chain_map.
    + exists f,g. split; [exact cf|]. split; [exact cg|]. now repeat split.
  - intros [a b] [c d] [c' d'] h h' _ _
      (f & g & pf & pg & cf & cg & ->) (f' & g' & pf' & pg' & cf' & cg' & ->).
    destruct (unique_left _ _ _ _ _ pf pf' cf cf') as [sc sf].
    destruct (unique_right _ _ _ _ _ pg pg' cg cg') as [sd sg].
    cbn [fst snd] in sc, sd. subst c' d'. split; [reflexivity|]. intros [k l]. unfold positive_tensor_map. cbn [fst snd].
    now rewrite sf, sg.
Qed.

Theorem positive_tensor_relation_extension :
  strict_tensor_extension (positive_component_relation left) (positive_component_relation right)
    (positive_component_relation tensor_positive_certificate).
Proof.
  intros n m x y u w (c & f & cf & cert_f & [same_u rows_u])
    (d & g & cg & cert_g & [same_w rows_w]).
  exists (c,d), (positive_tensor_map K L M N f g), (positive_tensor_chain_map K L M N f g cf cg).
  split.
  - exists f,g. split; [exact cf|]. split; [exact cg|]. now repeat split.
  - split.
    + cbn [component_tensor constant_positive_map strict_action fst] in *. now rewrite <- same_u, <- same_w.
    + eapply table_eq_trans; [apply positive_tensor_transport_pure|].
      apply nu_tensor_respects; assumption.
Qed.
End Tensor.
