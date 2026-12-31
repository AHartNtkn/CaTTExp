(* The matching step in the strict section lemma (theorem-r-proof.md, §3). *)
From Stdlib Require Import Arith.Compare_dec Arith.PeanoNat Arith.Peano_dec Logic.Eqdep_dec Lists.List Lia.
From CaTTExp.Soundness Require Import Shapes ShapeReedy ShapeEZ ShapeSections.

Local Definition MatchingAt {P Q} (p : ShapePresheafMap Q P)
  (valid : forall J, shape_value P J -> Prop) J : Type :=
  forall (x : shape_value P J), valid J x -> forall boundary : ShapeBoundary Q J,
    (forall K f face lower,
      map_shape_value p K (boundary_value boundary K f face lower) =
      shape_restrict P f x) ->
    { y : shape_value Q J | map_shape_value p J y = x /\
      forall K f face lower,
        shape_restrict Q f y = boundary_value boundary K f face lower }.

Local Lemma shape_face_proofs {J K} (f : ShapeMap J K) (face face' : IsShapeFace f) :
  face = face'.
Proof.
  destruct face as [span interval], face' as [span' interval'].
  assert (span = span') by (apply UIP_dec; apply list_eq_dec; apply Nat.eq_dec).
  assert (interval = interval') by (apply UIP_dec; apply list_eq_dec; apply Nat.eq_dec).
  now subst.
Qed.

(* Assemble a lift of a proper-face boundary using point lifts at the
   smaller shapes. Values added at one degree use only earlier values. *)
Section BoundaryLifting.
  Context {P Q} (p : ShapePresheafMap Q P) {J} (b : ShapeBoundary P J).
  Context (valid : forall K, shape_value P K -> Prop).
  Context (boundary_valid : forall K f face lower, valid K (boundary_value b K f face lower)).
  Context (fill : forall K, shape_degree K < shape_degree J -> MatchingAt p valid K).

  Record BoundaryBelow n := {
    face_value : forall K (f : ShapeMap K J), IsShapeFace f ->
      shape_degree K < shape_degree J -> shape_degree K < n -> shape_value Q K;
    face_value_over : forall K f face lower bound,
      map_shape_value p K (face_value K f face lower bound) =
      boundary_value b K f face lower;
    face_value_restrict : forall L K (f : ShapeMap K J) (g : ShapeMap L K)
      (face_f : IsShapeFace f) (lower_K : shape_degree K < shape_degree J)
      (face_fg : IsShapeFace (shape_comp f g)) (lower_L : shape_degree L < shape_degree J)
      bound_K bound_L, IsShapeFace g ->
      shape_restrict Q g (face_value K f face_f lower_K bound_K) =
      face_value L (shape_comp f g) face_fg lower_L bound_L;
  }.

  Local Arguments face_value {_} _ _ _ _ _ _.
  Local Arguments face_value_over {_} _ _ _ _ _ _.
  Local Arguments face_value_restrict {_} _ _ _ _ _ _ _ _ _ _ _.

  Local Lemma face_value_proofs n (s : BoundaryBelow n) K f face face' lower lower' bound bound' :
    face_value s K f face lower bound = face_value s K f face' lower' bound'.
  Proof.
    now rewrite (shape_face_proofs f face face'), (le_unique _ _ lower lower'),
      (le_unique _ _ bound bound').
  Qed.

  Local Lemma face_value_maps n (s : BoundaryBelow n) K f f' face face' lower lower' bound bound' :
    f = f' -> face_value s K f face lower bound = face_value s K f' face' lower' bound'.
  Proof. intros ->. apply face_value_proofs. Qed.

  Local Definition boundary_of_face n (s : BoundaryBelow n) K
    (f : ShapeMap K J) (face_f : IsShapeFace f)
    (lower_K : shape_degree K < shape_degree J) (at_most_n : shape_degree K <= n) :
    ShapeBoundary Q K.
  Proof.
    refine {| boundary_value := fun L g face_g lower_L =>
      face_value s L (shape_comp f g) (shape_face_comp_closed _ _ face_f face_g)
        (Nat.lt_trans _ _ _ lower_L lower_K)
        (Nat.lt_le_trans _ _ _ lower_L at_most_n) |}.
    intros M L g h face_g lower_L face_gh lower_M face_h.
    rewrite (face_value_restrict s M L _ h _ _
      (shape_face_comp_closed _ _ (shape_face_comp_closed _ _ face_f face_g) face_h)
      (Nat.lt_trans _ _ _ lower_M lower_K) _
      (Nat.lt_le_trans _ _ _ lower_M at_most_n) face_h).
    apply face_value_maps. symmetry. apply shape_comp_assoc.
  Defined.

  Local Definition fill_face n (s : BoundaryBelow n) K
    (f : ShapeMap K J) (face_f : IsShapeFace f)
    (lower_K : shape_degree K < shape_degree J) (at_most_n : shape_degree K <= n) :
    { y : shape_value Q K | map_shape_value p K y = boundary_value b K f face_f lower_K /\
      forall L g face lower,
        shape_restrict Q g y =
        boundary_value (boundary_of_face n s K f face_f lower_K at_most_n) L g face lower }.
  Proof.
    apply (fill K lower_K _ (boundary_valid K f face_f lower_K)
      (boundary_of_face n s K f face_f lower_K at_most_n)).
    intros L g face lower. cbn [boundary_of_face boundary_value].
    rewrite face_value_over. symmetry. apply boundary_restrict. exact face.
  Defined.

  Local Definition extend_face_value n (s : BoundaryBelow n) K f face lower
    (bound : shape_degree K < S n) : shape_value Q K :=
    match lt_dec (shape_degree K) n with
    | left old => face_value s K f face lower old
    | right _ => proj1_sig (fill_face n s K f face lower (proj1 (Nat.lt_succ_r _ _) bound))
    end.

  Local Lemma extend_face_value_maps n (s : BoundaryBelow n) K f f' face face' lower lower'
    bound bound' :
    f = f' -> extend_face_value n s K f face lower bound =
    extend_face_value n s K f' face' lower' bound'.
  Proof.
    intros ->. now rewrite (shape_face_proofs f' face face'), (le_unique _ _ lower lower'),
      (le_unique _ _ bound bound').
  Qed.

  Local Definition extend_boundary_below n (s : BoundaryBelow n) : BoundaryBelow (S n).
  Proof.
    refine {| face_value := extend_face_value n s |}.
    - intros K f face lower bound. unfold extend_face_value.
      destruct (lt_dec (shape_degree K) n).
      + apply face_value_over.
      + exact (proj1 (proj2_sig (fill_face n s K f face lower (proj1 (Nat.lt_succ_r _ _) bound)))).
    - intros L K f g face_f lower_K face_fg lower_L bound_K bound_L face_g.
      pose proof (shape_face_degree g face_g) as degree.
      destruct (Nat.eq_dec (shape_degree L) (shape_degree K)) as [same | different].
      + destruct (shape_face_full g face_g same) as [e equal].
        destruct e. subst g. cbn [transport_shape].
        rewrite shape_restrict_id.
        apply extend_face_value_maps. symmetry. apply shape_comp_id_right.
      + assert (old_L : shape_degree L < n) by lia.
        unfold extend_face_value.
        destruct (lt_dec (shape_degree L) n) as [old | impossible]; [| lia].
        destruct (lt_dec (shape_degree K) n) as [lower | at_level].
        * apply face_value_restrict. exact face_g.
        * assert (lower_LK : shape_degree L < shape_degree K) by lia.
          rewrite (proj2 (proj2_sig
            (fill_face n s K f face_f lower_K (proj1 (Nat.lt_succ_r _ _) bound_K)))
            L g face_g lower_LK).
          cbn [boundary_of_face boundary_value]. apply face_value_proofs.
  Defined.

  Local Definition empty_boundary_below : BoundaryBelow 0.
  Proof.
    refine {| face_value := fun K _ _ _ bound => False_rect _ (Nat.nlt_0_r _ bound) |};
      intros; lia.
  Defined.

  Local Fixpoint boundary_below n : BoundaryBelow n :=
    match n with
    | 0 => empty_boundary_below
    | S k => extend_boundary_below k (boundary_below k)
    end.

  Local Definition lift_shape_boundary :
    { a : ShapeBoundary Q J | forall K f face lower,
      map_shape_value p K (boundary_value a K f face lower) =
      boundary_value b K f face lower }.
  Proof.
    pose (s := boundary_below (shape_degree J)).
    unshelve eexists.
    - refine {| boundary_value := fun K f face lower => face_value s K f face lower lower |}.
      intros. now apply face_value_restrict.
    - intros. apply face_value_over.
  Defined.
End BoundaryLifting.

(* Endpoint pairs keep their underlying point data separate from the
   condition that the pair lies over one datum. *)
Definition shape_endpoint_pairs (Q : ShapePresheaf) : ShapePresheaf.
Proof.
  refine {| shape_value := fun J => (shape_value Q J * shape_value Q J)%type;
    shape_restrict := fun _ _ f endpoints =>
      (shape_restrict Q f (fst endpoints), shape_restrict Q f (snd endpoints)) |}.
  - intros J [y z]. cbn. now rewrite !shape_restrict_id.
  - intros J K L f g [y z]. cbn. now rewrite !shape_restrict_comp.
Defined.

Definition shape_endpoints_same_fiber {P Q} (p : ShapePresheafMap Q P)
  J (ends : shape_value (shape_endpoint_pairs Q) J) : Prop :=
  map_shape_value p J (fst ends) = map_shape_value p J (snd ends).

(* An instance of path lifting for the relative matching map. The datum
   stays fixed and only the source of the path at J is specified. *)
Record ShapeMatchingPaths {P Q} (p : ShapePresheafMap Q P) := {
  matching_path_space : ShapePresheaf;
  matching_path_ends : ShapePresheafMap matching_path_space (shape_endpoint_pairs Q);
  matching_path_same_fiber : forall J edge, shape_endpoints_same_fiber p J (map_shape_value matching_path_ends J edge);
  lift_matching_path : forall J (start : shape_value Q J)
    (boundary : ShapeBoundary matching_path_space J),
    (forall K f face lower,
      fst (map_shape_value matching_path_ends K (boundary_value boundary K f face lower)) =
      shape_restrict Q f start) ->
    { edge : shape_value matching_path_space J |
      fst (map_shape_value matching_path_ends J edge) = start /\
      forall K f face lower,
        shape_restrict matching_path_space f edge = boundary_value boundary K f face lower };
}.

Arguments matching_path_space {_ _ _} _.
Arguments matching_path_ends {_ _ _} _.
Arguments matching_path_same_fiber {_ _ _} _ _ _.
Arguments lift_matching_path {_ _ _} _ _ _ _ _.

(* The contractibility input is a point in each fiber and recursively in
   each path space with fixed endpoints. Alongside it, depth n records
   the relative matching path lifts for those n iterated path spaces. *)
Fixpoint ShapeFiberPathTower n {P Q} (p : ShapePresheafMap Q P)
  (valid : forall J, shape_value P J -> Prop) : Type :=
  ((forall J (x : shape_value P J), valid J x ->
      { y : shape_value Q J | map_shape_value p J y = x }) *
    match n with
    | 0 => unit
    | S k => { paths : ShapeMatchingPaths p &
        ShapeFiberPathTower k (matching_path_ends paths) (shape_endpoints_same_fiber p) }
    end)%type.

Section BoundaryPaths.
  Context {P Q} {p : ShapePresheafMap Q P} (paths : ShapeMatchingPaths p).
  Context J (start : shape_value Q J) (target : ShapeBoundary Q J).

  Local Definition boundary_path_ends : ShapeBoundary (shape_endpoint_pairs Q) J.
  Proof.
    refine (Build_ShapeBoundary (shape_endpoint_pairs Q) J (fun K f face lower =>
      (shape_restrict Q f start, boundary_value target K f face lower)) _).
    intros L K f g face_f lower_K face_fg lower_L face_g.
    change ((shape_restrict Q g (shape_restrict Q f start),
      shape_restrict Q g (boundary_value target K f face_f lower_K)) =
      (shape_restrict Q (shape_comp f g) start,
       boundary_value target L (shape_comp f g) face_fg lower_L)).
    rewrite <- shape_restrict_comp.
    rewrite (boundary_restrict _ _ target L K f g face_f lower_K face_fg lower_L face_g).
    reflexivity.
  Defined.

  Local Lemma boundary_path_ends_valid x
    (start_over : map_shape_value p J start = x)
    (target_over : forall K f face lower,
      map_shape_value p K (boundary_value target K f face lower) = shape_restrict P f x) :
    forall K f face lower, shape_endpoints_same_fiber p K (boundary_value boundary_path_ends K f face lower).
  Proof.
    intros K f face lower.
    change (map_shape_value p K (shape_restrict Q f start) =
      map_shape_value p K (boundary_value target K f face lower)).
    now rewrite map_shape_restrict, start_over, target_over.
  Qed.

  Local Definition finish_matching_path x
    (start_over : map_shape_value p J start = x)
    (edges : ShapeBoundary (matching_path_space paths) J)
    (ends : forall K f face lower,
      map_shape_value (matching_path_ends paths) K (boundary_value edges K f face lower) =
      boundary_value boundary_path_ends K f face lower) :
    { y : shape_value Q J | map_shape_value p J y = x /\
      forall K f face lower, shape_restrict Q f y = boundary_value target K f face lower }.
  Proof.
    assert (sources : forall K f face lower,
      fst (map_shape_value (matching_path_ends paths) K (boundary_value edges K f face lower)) =
      shape_restrict Q f start).
    { intros. now rewrite ends. }
    destruct (lift_matching_path paths J start edges sources) as [edge [source restricts]].
    exists (snd (map_shape_value (matching_path_ends paths) J edge)). split.
    - pose proof (matching_path_same_fiber paths J edge) as same.
      unfold shape_endpoints_same_fiber in same. now rewrite <- same, source.
    - intros K f face lower.
      pose proof (map_shape_restrict _ _ (matching_path_ends paths) K J f edge) as restrict_ends.
      rewrite (restricts K f face lower), ends in restrict_ends.
      exact (f_equal snd (eq_sym restrict_ends)).
  Defined.
End BoundaryPaths.

(* A provisional solution gives one end of a boundary path. Fill that
   path on smaller faces and lift it from the provisional solution. *)
Local Theorem match_from_fiber_path_tower n :
  forall {P Q} (p : ShapePresheafMap Q P) valid,
    ShapeFiberPathTower n p valid ->
    forall J, shape_degree J <= n -> MatchingAt p valid J.
Proof.
  induction n as [|n smaller];
    intros P Q p valid [centers higher] J bound x valid_x boundary over;
    destruct (centers J x valid_x) as [start start_over].
  - exists start. split; [exact start_over | intros; lia].
  - destruct higher as [paths contractible_paths].
    pose (endpoints := boundary_path_ends J start boundary).
    assert (endpoint_valid : forall K f face lower,
      shape_endpoints_same_fiber p K (boundary_value endpoints K f face lower)).
    { apply (boundary_path_ends_valid J start boundary x start_over over). }
    assert (lower_lifts : forall K, shape_degree K < shape_degree J ->
      MatchingAt (matching_path_ends paths) (shape_endpoints_same_fiber p) K).
    { intros K lower. apply smaller; [exact contractible_paths | lia]. }
    destruct (lift_shape_boundary (matching_path_ends paths) endpoints
      (shape_endpoints_same_fiber p) endpoint_valid lower_lifts) as [edges ends].
    exact (finish_matching_path paths J start boundary x start_over edges ends).
Defined.

Theorem shape_matching_lift_from_contractible_fibers {P Q} (p : ShapePresheafMap Q P) :
  (forall n, ShapeFiberPathTower n p (fun _ _ => True)) -> ShapeMatchingLift p.
Proof.
  intros contractible J x _ boundary over.
  exact (match_from_fiber_path_tower (shape_degree J) p _
    (contractible (shape_degree J)) J (Nat.le_refl _) x I boundary over).
Defined.

Corollary extend_strict_shape_section_from_contractible_fibers {P Q}
  (p : ShapePresheafMap Q P) (roots : forall J (x : shape_value P J), DegeneracyRoot P x)
  (fibers : forall n, ShapeFiberPathTower n p (fun _ _ => True))
  (d : ShapeSectionPrescription p) (decide : DecidePrescription d) :
  { s : StrictShapeSection p | ExtendsShapePrescription d s }.
Proof.
  exact (extend_strict_shape_section p roots
    (shape_matching_lift_from_contractible_fibers p fibers) d decide).
Defined.
