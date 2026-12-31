(* The degree induction of the strict section lemma (theorem-r-proof.md, §3).
   The point-level matching lift is the input to the induction. *)
From Stdlib Require Import Arith.Compare_dec Arith.PeanoNat Arith.Peano_dec Lia.
From CaTTExp.Soundness Require Import Shapes ShapeReedy ShapeEZ.

Record ShapePresheafMap (P Q : ShapePresheaf) : Type := {
  map_shape_value : forall J, shape_value P J -> shape_value Q J;
  map_shape_restrict : forall J K (f : ShapeMap J K) x,
    map_shape_value J (shape_restrict P f x) =
    shape_restrict Q f (map_shape_value K x);
}.

Arguments map_shape_value {_ _} _ _ _.

Record ShapeBoundary (P : ShapePresheaf) (J : Shape) : Type := {
  boundary_value : forall K (f : ShapeMap K J), IsShapeFace f ->
    shape_degree K < shape_degree J -> shape_value P K;
  boundary_restrict : forall L K (f : ShapeMap K J) (g : ShapeMap L K)
    (face_f : IsShapeFace f) (lower_K : shape_degree K < shape_degree J)
    (face_fg : IsShapeFace (shape_comp f g)) (lower_L : shape_degree L < shape_degree J),
    IsShapeFace g ->
    shape_restrict P g (boundary_value K f face_f lower_K) =
    boundary_value L (shape_comp f g) face_fg lower_L;
}.

Arguments boundary_value {_ _} _ _ _ _ _.

(* A lift over a nondegenerate datum with solutions fixed on its proper faces. *)
Definition ShapeMatchingLift {P Q : ShapePresheaf} (p : ShapePresheafMap Q P) : Type :=
  forall J (x : shape_value P J), IsNondegenerate P x ->
    forall boundary : ShapeBoundary Q J,
    (forall K f face lower,
      map_shape_value p K (boundary_value boundary K f face lower) =
      shape_restrict P f x) ->
    { y : shape_value Q J | map_shape_value p J y = x /\
      forall K f face lower,
        shape_restrict Q f y = boundary_value boundary K f face lower }.

Record StrictShapeSection {P Q : ShapePresheaf} (p : ShapePresheafMap Q P) : Type := {
  section_map : ShapePresheafMap P Q;
  section_right_inverse : forall J x, map_shape_value p J (map_shape_value section_map J x) = x;
}.

(* A section prescribed on a subpresheaf of the data. Restriction commutes
   with the prescribed values for any witnesses of membership. *)
Record ShapeSectionPrescription {P Q : ShapePresheaf} (p : ShapePresheafMap Q P) : Type := {
  prescribed_domain : forall J, shape_value P J -> Prop;
  prescribed_closed : forall J K (f : ShapeMap J K) x,
    prescribed_domain K x -> prescribed_domain J (shape_restrict P f x);
  prescribed_value : forall J x, prescribed_domain J x -> shape_value Q J;
  prescribed_over : forall J x member,
    map_shape_value p J (prescribed_value J x member) = x;
  prescribed_restrict : forall J K (f : ShapeMap J K) x
    (member : prescribed_domain K x) (restricts : prescribed_domain J (shape_restrict P f x)),
    shape_restrict Q f (prescribed_value K x member) =
    prescribed_value J (shape_restrict P f x) restricts;
}.

Arguments prescribed_domain {_ _ _} _ _ _.
Arguments prescribed_value {_ _ _} _ _ _ _.

Definition DecidePrescription {P Q : ShapePresheaf} {p : ShapePresheafMap Q P}
  (d : ShapeSectionPrescription p) : Type :=
  forall J (x : shape_value P J), IsNondegenerate P x ->
    {prescribed_domain d J x} + {~ prescribed_domain d J x}.

Definition ExtendsShapePrescription {P Q : ShapePresheaf} {p : ShapePresheafMap Q P}
  (d : ShapeSectionPrescription p) (s : StrictShapeSection p) : Prop :=
  forall J x member,
    map_shape_value (section_map p s) J x = prescribed_value d J x member.

Section DegreeInduction.
  Context {P Q : ShapePresheaf} (p : ShapePresheafMap Q P).
  Context (roots : forall J (x : shape_value P J), DegeneracyRoot P x).
  Context (fill : ShapeMatchingLift p).
  Context (d : ShapeSectionPrescription p) (decide : DecidePrescription d).

  Local Lemma prescribed_restrict_to J K (f : ShapeMap J K)
    (x : shape_value P K) (y : shape_value P J)
    (member : prescribed_domain d K x) (restricts : prescribed_domain d J y) :
    shape_restrict P f x = y ->
    shape_restrict Q f (prescribed_value d K x member) = prescribed_value d J y restricts.
  Proof. intros <-. apply prescribed_restrict. Qed.

  Local Lemma prescribed_value_equal J x (member other : prescribed_domain d J x) :
    prescribed_value d J x member = prescribed_value d J x other.
  Proof.
    rewrite <- (shape_restrict_id Q J (prescribed_value d J x member)) at 1.
    apply prescribed_restrict_to. apply shape_restrict_id.
  Qed.

  (* A section of the root projection recovers membership of the root. *)
  Local Lemma prescribed_root J (x : shape_value P J) (root : DegeneracyRoot P x) :
    prescribed_domain d J x -> prescribed_domain d (root_shape root) (root_element root).
  Proof.
    destruct root as [K q y projection nondegenerate restricts]. cbn.
    intros member.
    pose (end_at := fun _ : nat => false).
    pose proof (prescribed_closed p d _ _ (shape_section q end_at end_at) x member) as root_member.
    rewrite <- restricts, shape_restrict_projection_section in root_member by exact projection.
    exact root_member.
  Qed.

  Record TruncatedSection (n : nat) : Type := {
    truncated_value : forall J, shape_degree J < n -> shape_value P J -> shape_value Q J;
    truncated_right_inverse : forall J bound x,
      map_shape_value p J (truncated_value J bound x) = x;
    truncated_restrict : forall J K (f : ShapeMap J K) jbound kbound x,
      shape_restrict Q f (truncated_value K kbound x) =
      truncated_value J jbound (shape_restrict P f x);
    truncated_agrees : forall J bound x member,
      truncated_value J bound x = prescribed_value d J x member;
  }.

  Local Arguments truncated_value {_} _ _ _ _.
  Local Arguments truncated_right_inverse {_} _ _ _ _.
  Local Arguments truncated_restrict {_} _ _ _ _ _ _ _.
  Local Arguments truncated_agrees {_} _ _ _ _ _.

  Local Lemma truncated_value_bound n (s : TruncatedSection n) J
    (a b : shape_degree J < n) x :
    truncated_value s J a x = truncated_value s J b x.
  Proof. now rewrite (le_unique _ _ a b). Qed.

  Local Definition truncated_boundary n (s : TruncatedSection n)
    J (bound : shape_degree J <= n) (x : shape_value P J) : ShapeBoundary Q J.
  Proof.
    refine {| boundary_value := fun K f _ lower =>
      truncated_value s K (Nat.lt_le_trans _ _ _ lower bound) (shape_restrict P f x) |}.
    intros L K f g face_f lower_K face_fg lower_L face_g.
    rewrite shape_restrict_comp. apply truncated_restrict.
  Defined.

  Local Lemma truncated_boundary_over n (s : TruncatedSection n)
    J (bound : shape_degree J <= n) (x : shape_value P J) :
    forall K f face lower,
      map_shape_value p K (boundary_value (truncated_boundary n s J bound x) K f face lower) =
      shape_restrict P f x.
  Proof. intros. apply truncated_right_inverse. Qed.

  Local Lemma new_layer_nondegenerate n J (bound : shape_degree J <= n)
    (x : shape_value P J) :
    ~ shape_degree (root_shape (roots J x)) < n -> IsNondegenerate P x.
  Proof.
    destruct (roots J x) as [K q y projection nondegenerate restricts]. cbn.
    intros no_lower.
    pose proof (shape_projection_degree q projection).
    assert (same : shape_degree J = shape_degree K) by lia.
    destruct (shape_projection_full q projection same) as [e equal].
    destruct e. cbn in equal. subst q.
    rewrite shape_restrict_id in restricts. now subst x.
  Qed.

  Local Definition fill_new_layer n (s : TruncatedSection n)
    J (bound : shape_degree J <= n) (x : shape_value P J)
    (no_lower : ~ shape_degree (root_shape (roots J x)) < n) :
    { y : shape_value Q J |
      (map_shape_value p J y = x /\ forall K f face lower,
        shape_restrict Q f y = boundary_value (truncated_boundary n s J bound x) K f face lower) /\
      forall member, y = prescribed_value d J x member }.
  Proof.
    pose proof (new_layer_nondegenerate n J bound x no_lower) as nondegenerate.
    destruct (decide J x nondegenerate) as [member | absent].
    - exists (prescribed_value d J x member). split.
      + split.
        * apply prescribed_over.
        * intros K f face lower.
          pose proof (prescribed_closed p d K J f x member) as restricts.
          cbn [truncated_boundary boundary_value].
          rewrite (truncated_agrees s K _ _ restricts). apply prescribed_restrict.
      + intros other. apply prescribed_value_equal.
    - destruct (fill J x nondegenerate (truncated_boundary n s J bound x)
        (truncated_boundary_over n s J bound x)) as [y lifts].
      exists y. split; [exact lifts | contradiction].
  Defined.

  Local Definition new_layer_value n (s : TruncatedSection n)
    J (bound : shape_degree J <= n) (x : shape_value P J) : shape_value Q J :=
    match lt_dec (shape_degree (root_shape (roots J x))) n with
    | left lower => shape_restrict Q (root_projection (roots J x))
        (truncated_value s _ lower (root_element (roots J x)))
    | right no_lower => proj1_sig (fill_new_layer n s J bound x no_lower)
    end.

  Local Lemma new_layer_value_over n (s : TruncatedSection n)
    J (bound : shape_degree J <= n) (x : shape_value P J) :
    map_shape_value p J (new_layer_value n s J bound x) = x.
  Proof.
    unfold new_layer_value.
    destruct (lt_dec (shape_degree (root_shape (roots J x))) n) as [lower | no_lower].
    - rewrite map_shape_restrict, truncated_right_inverse. apply root_restrict.
    - exact (proj1 (proj1 (proj2_sig (fill_new_layer n s J bound x no_lower)))).
  Qed.

  Local Lemma new_layer_agrees n (s : TruncatedSection n)
    J (bound : shape_degree J <= n) (x : shape_value P J) (member : prescribed_domain d J x) :
    new_layer_value n s J bound x = prescribed_value d J x member.
  Proof.
    unfold new_layer_value.
    destruct (lt_dec (shape_degree (root_shape (roots J x))) n) as [lower | no_lower].
    - rewrite (truncated_agrees s _ _ _ (prescribed_root J x (roots J x) member)).
      apply prescribed_restrict_to. apply root_restrict.
    - exact (proj2 (proj2_sig (fill_new_layer n s J bound x no_lower)) member).
  Qed.

  Local Lemma new_layer_face n (s : TruncatedSection n)
    J K (f : ShapeMap J K) (kbound : shape_degree K <= n)
    (jbound : shape_degree J < n) (x : shape_value P K) :
    IsShapeFace f -> shape_degree J < shape_degree K ->
    shape_restrict Q f (new_layer_value n s K kbound x) =
    truncated_value s J jbound (shape_restrict P f x).
  Proof.
    intros face lower. unfold new_layer_value.
    destruct (lt_dec (shape_degree (root_shape (roots K x))) n) as [root_lower | no_root_lower].
    - rewrite <- shape_restrict_comp, (truncated_restrict s J _ _ jbound root_lower).
      now rewrite shape_restrict_comp, root_restrict.
    - rewrite (proj2 (proj1 (proj2_sig (fill_new_layer n s K kbound x no_root_lower)))
        J f face lower).
      apply truncated_value_bound.
  Qed.

  Local Lemma new_layer_projection n (s : TruncatedSection n)
    J K (f : ShapeMap J K) (jbound : shape_degree J <= n)
    (kbound : shape_degree K < n) (x : shape_value P K) :
    IsShapeProjection f ->
    shape_restrict Q f (truncated_value s K kbound x) =
    new_layer_value n s J jbound (shape_restrict P f x).
  Proof.
    intros projection.
    pose (x_root := roots K x).
    pose (fx_root := roots J (shape_restrict P f x)).
    assert (same : exists e : root_shape fx_root = root_shape x_root,
      shape_comp (transport_shape e) (root_projection fx_root) =
      shape_comp (root_projection x_root) f /\
      shape_restrict P (transport_shape e) (root_element x_root) = root_element fx_root).
    { destruct x_root as [L q y is_projection nondegenerate restricts].
      exact (degeneracy_root_unique P _ fx_root
        (compose_degeneracy_root P f x _ projection eq_refl
          (Build_DegeneracyRoot P K x L q y is_projection nondegenerate restricts))). }
    destruct same as [e [maps elements]].
    assert (x_lower : shape_degree (root_shape x_root) < n).
    { pose proof (shape_projection_degree _ (root_is_projection _ _ x_root)). lia. }
    unfold new_layer_value. fold fx_root.
    destruct (lt_dec (shape_degree (root_shape fx_root)) n) as [fx_lower | no_fx_lower].
    - rewrite <- elements, <- (truncated_restrict s _ _ _ fx_lower x_lower).
      rewrite <- shape_restrict_comp, maps, shape_restrict_comp.
      rewrite (truncated_restrict s K _ _ kbound x_lower), root_restrict.
      reflexivity.
    - exfalso. apply no_fx_lower. now rewrite e.
  Qed.

  Local Definition extend_value n (s : TruncatedSection n)
    J (bound : shape_degree J < S n) (x : shape_value P J) : shape_value Q J :=
    match lt_dec (shape_degree J) n with
    | left lower => truncated_value s J lower x
    | right _ => new_layer_value n s J (proj1 (Nat.lt_succ_r _ _) bound) x
    end.

  Local Lemma extend_value_below n (s : TruncatedSection n) J
    (bound : shape_degree J < S n) (lower : shape_degree J < n) x :
    extend_value n s J bound x = truncated_value s J lower x.
  Proof.
    unfold extend_value. destruct (lt_dec (shape_degree J) n).
    - apply truncated_value_bound.
    - contradiction.
  Qed.

  Local Lemma extend_value_at n (s : TruncatedSection n) J
    (bound : shape_degree J < S n) (upper : shape_degree J <= n) x :
    n <= shape_degree J -> extend_value n s J bound x = new_layer_value n s J upper x.
  Proof.
    intro at_level. unfold extend_value.
    destruct (lt_dec (shape_degree J) n) as [lower | no_lower].
    - lia.
    - now rewrite (le_unique _ _ (proj1 (Nat.lt_succ_r _ _) bound) upper).
  Qed.

  Local Lemma extend_value_transport n (s : TruncatedSection n) J K (e : J = K)
    (jbound : shape_degree J < S n) (kbound : shape_degree K < S n) x :
    shape_restrict Q (transport_shape e) (extend_value n s K kbound x) =
    extend_value n s J jbound (shape_restrict P (transport_shape e) x).
  Proof.
    destruct e. cbn [transport_shape]. rewrite !shape_restrict_id.
    now rewrite (le_unique _ _ jbound kbound).
  Qed.

  Local Lemma extend_value_face n (s : TruncatedSection n) J K (f : ShapeMap J K)
    (jbound : shape_degree J < S n) (kbound : shape_degree K < S n) x :
    IsShapeFace f ->
    shape_restrict Q f (extend_value n s K kbound x) =
    extend_value n s J jbound (shape_restrict P f x).
  Proof.
    intros face.
    destruct (Nat.eq_dec (shape_degree J) (shape_degree K)) as [same | different].
    - destruct (shape_face_full f face same) as [e ->]. apply extend_value_transport.
    - pose proof (shape_face_degree f face).
      assert (lower : shape_degree J < shape_degree K) by lia.
      assert (jlower : shape_degree J < n) by lia.
      rewrite (extend_value_below n s J jbound jlower).
      destruct (lt_dec (shape_degree K) n) as [klower | at_level].
      + rewrite (extend_value_below n s K kbound klower). apply truncated_restrict.
      + rewrite (extend_value_at n s K kbound ltac:(lia)) by lia.
        now apply new_layer_face.
  Qed.

  Local Lemma extend_value_projection n (s : TruncatedSection n) J K (f : ShapeMap J K)
    (jbound : shape_degree J < S n) (kbound : shape_degree K < S n) x :
    IsShapeProjection f ->
    shape_restrict Q f (extend_value n s K kbound x) =
    extend_value n s J jbound (shape_restrict P f x).
  Proof.
    intros projection.
    destruct (Nat.eq_dec (shape_degree J) (shape_degree K)) as [same | different].
    - destruct (shape_projection_full f projection same) as [e ->]. apply extend_value_transport.
    - pose proof (shape_projection_degree f projection).
      assert (klower : shape_degree K < n) by lia.
      rewrite (extend_value_below n s K kbound klower).
      destruct (lt_dec (shape_degree J) n) as [jlower | at_level].
      + rewrite (extend_value_below n s J jbound jlower). apply truncated_restrict.
      + rewrite (extend_value_at n s J jbound ltac:(lia)) by lia.
        now apply new_layer_projection.
  Qed.

  Local Definition extend_truncated_section n (s : TruncatedSection n) :
    TruncatedSection (S n).
  Proof.
    refine {| truncated_value := extend_value n s |}.
    - intros J bound x. unfold extend_value.
      destruct (lt_dec (shape_degree J) n).
      + apply truncated_right_inverse.
      + apply new_layer_value_over.
    - intros J K f jbound kbound x.
      pose proof (shape_projection_degree _ (shape_projection_is_projection f)) as degree.
      assert (middle_bound : shape_degree (shape_middle f) < S n) by lia.
      rewrite <- (shape_factorization f), !shape_restrict_comp.
      rewrite (extend_value_face n s _ _ _ middle_bound kbound)
        by apply shape_face_is_face.
      apply extend_value_projection. apply shape_projection_is_projection.
    - intros J bound x member. unfold extend_value.
      destruct (lt_dec (shape_degree J) n).
      + apply truncated_agrees.
      + apply new_layer_agrees.
  Defined.

  Local Definition empty_truncated_section : TruncatedSection 0.
  Proof.
    refine {| truncated_value := fun J bound _ => False_rect _ (Nat.nlt_0_r _ bound) |};
      intros; lia.
  Defined.

  Local Fixpoint section_below n : TruncatedSection n :=
    match n with
    | 0 => empty_truncated_section
    | S k => extend_truncated_section k (section_below k)
    end.

  Local Lemma section_below_agrees n m (sizes : n <= m) J
    (small : shape_degree J < n) (large : shape_degree J < m) x :
    truncated_value (section_below m) J large x = truncated_value (section_below n) J small x.
  Proof.
    induction sizes as [|m sizes induction_hypothesis].
    - apply truncated_value_bound.
    - assert (below_m : shape_degree J < m) by lia.
      cbn [section_below extend_truncated_section truncated_value].
      rewrite (extend_value_below m (section_below m) J large below_m).
      apply induction_hypothesis.
  Qed.

  Local Definition section_value J (x : shape_value P J) : shape_value Q J :=
    truncated_value (section_below (S (shape_degree J))) J (Nat.lt_succ_diag_r _) x.

  Local Lemma section_value_restrict J K (f : ShapeMap J K) x :
    section_value J (shape_restrict P f x) = shape_restrict Q f (section_value K x).
  Proof.
    unfold section_value.
    set (n := S (Nat.max (shape_degree J) (shape_degree K))).
    assert (jbound : shape_degree J < n) by (unfold n; lia).
    assert (kbound : shape_degree K < n) by (unfold n; lia).
    rewrite <- (section_below_agrees (S (shape_degree J)) n ltac:(unfold n; lia) J _ jbound),
      <- (section_below_agrees (S (shape_degree K)) n ltac:(unfold n; lia) K _ kbound).
    symmetry. apply truncated_restrict.
  Qed.

  Theorem extend_strict_shape_section :
    { s : StrictShapeSection p | ExtendsShapePrescription d s }.
  Proof.
    unshelve eexists.
    - refine {| section_map := {| map_shape_value := section_value;
        map_shape_restrict := section_value_restrict |} |}.
      intros J x. apply truncated_right_inverse.
    - intros J x member. apply truncated_agrees.
  Defined.
End DegreeInduction.

Local Definition empty_shape_prescription {P Q : ShapePresheaf} (p : ShapePresheafMap Q P) :
  ShapeSectionPrescription p.
Proof.
  refine {| prescribed_domain := fun _ _ => False;
    prescribed_value := fun _ _ member => False_rect _ member |}; intros; contradiction.
Defined.

Theorem strict_shape_section {P Q : ShapePresheaf} (p : ShapePresheafMap Q P)
  (roots : forall J (x : shape_value P J), DegeneracyRoot P x) (fill : ShapeMatchingLift p) :
  StrictShapeSection p.
Proof.
  refine (proj1_sig (extend_strict_shape_section p roots fill (empty_shape_prescription p) _)).
  intros J x nondegenerate. right. exact (fun impossible => impossible).
Defined.

Corollary strict_shape_section_by_equality {P Q : ShapePresheaf}
  (p : ShapePresheafMap Q P) (decide : DecideShapeValueEquality P) :
  ShapeMatchingLift p -> StrictShapeSection p.
Proof.
  apply strict_shape_section. exact (choose_degeneracy_root_by_equality P decide).
Defined.
