(* Eilenberg–Zilber decomposition for set-valued presheaves on the shape
   category, as used for the data of theorem-r-proof.md, §§1 and 3. *)
From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec Arith.Wf_nat Bool.Bool Lists.List Lia.
From CaTTExp.Soundness Require Import Shapes ShapeReedy.

Record ShapePresheaf : Type := {
  shape_value : Shape -> Type;
  shape_restrict : forall {J K}, ShapeMap J K -> shape_value K -> shape_value J;
  shape_restrict_id : forall J (x : shape_value J), shape_restrict (shape_id J) x = x;
  shape_restrict_comp : forall J K L (g : ShapeMap K L) (f : ShapeMap J K) (x : shape_value L),
    shape_restrict (shape_comp g f) x = shape_restrict f (shape_restrict g x);
}.

Arguments shape_restrict _ {_ _} _ _.

Definition IsNondegenerate (P : ShapePresheaf) {J} (x : shape_value P J) : Prop :=
  forall K (p : ShapeMap J K) (y : shape_value P K),
    IsShapeProjection p -> shape_degree K < shape_degree J ->
    shape_restrict P p y <> x.

Record ProperDegeneracy (P : ShapePresheaf) {J} (x : shape_value P J) : Type := {
  degeneracy_shape : Shape;
  degeneracy_projection : ShapeMap J degeneracy_shape;
  degeneracy_element : shape_value P degeneracy_shape;
  degeneracy_is_projection : IsShapeProjection degeneracy_projection;
  degeneracy_degree : shape_degree degeneracy_shape < shape_degree J;
  degeneracy_restrict : shape_restrict P degeneracy_projection degeneracy_element = x;
}.

Record DegeneracyRoot (P : ShapePresheaf) {J} (x : shape_value P J) : Type := {
  root_shape : Shape;
  root_projection : ShapeMap J root_shape;
  root_element : shape_value P root_shape;
  root_is_projection : IsShapeProjection root_projection;
  root_is_nondegenerate : IsNondegenerate P root_element;
  root_restrict : shape_restrict P root_projection root_element = x;
}.

Arguments root_shape {_ _ _} _.
Arguments root_projection {_ _ _} _.
Arguments root_element {_ _ _} _.

Lemma transport_shape_is_face {J K} (e : J = K) : IsShapeFace (transport_shape e).
Proof. destruct e. apply shape_face_id. Qed.

Lemma nondegenerate_restriction_is_face (P : ShapePresheaf) {J K}
  (f : ShapeMap J K) (y : shape_value P K) :
  IsNondegenerate P (shape_restrict P f y) -> IsShapeFace f.
Proof.
  intros nondegenerate.
  assert (projection := shape_projection_is_projection f).
  pose proof (shape_projection_degree _ projection) as degree.
  assert (same : shape_degree J = shape_degree (shape_middle f)).
  { assert (not_lower : ~ shape_degree (shape_middle f) < shape_degree J).
    { intro lower.
      apply (nondegenerate _ (shape_projection f) (shape_restrict P (shape_face f) y)
        projection lower).
      now rewrite <- shape_restrict_comp, shape_factorization. }
    lia. }
  destruct (shape_projection_full _ projection same) as [e transported].
  rewrite <- (shape_factorization f), transported.
  apply shape_face_comp_closed; [apply shape_face_is_face|apply transport_shape_is_face].
Qed.

Lemma shape_restrict_projection_section (P : ShapePresheaf) {J K}
  (p : ShapeMap J K) (y : shape_value P K) span_end interval_end :
  IsShapeProjection p ->
  shape_restrict P (shape_section p span_end interval_end) (shape_restrict P p y) = y.
Proof.
  intros projection. now rewrite <- shape_restrict_comp, shape_projection_section, shape_restrict_id.
Qed.

Lemma nondegenerate_recover_projection_support (P : ShapePresheaf) {J K L}
  (p : ShapeMap J K) (q : ShapeMap J L) (y : shape_value P K) (z : shape_value P L) :
  IsShapeProjection p -> IsNondegenerate P y ->
  shape_restrict P p y = shape_restrict P q z ->
  incl (retained_indices (coordinate_word (span_coordinates p)))
    (retained_indices (coordinate_word (span_coordinates q))) /\
  incl (retained_indices (coordinate_word (interval_coordinates p)))
    (retained_indices (coordinate_word (interval_coordinates q))).
Proof.
  intros projection root same.
  pose (negative_end := fun _ : nat => false).
  assert (face : IsShapeFace (shape_comp q (shape_section p negative_end negative_end))).
  { apply (nondegenerate_restriction_is_face P _ z). rewrite shape_restrict_comp, <- same.
    now rewrite shape_restrict_projection_section. }
  destruct face as [span interval]. split.
  - exact (coordinate_recover_retained _ _ _ span).
  - exact (coordinate_recover_retained _ _ _ interval).
Qed.

Theorem nondegenerate_decomposition_unique (P : ShapePresheaf) {J K L}
  (p : ShapeMap J K) (q : ShapeMap J L) (y : shape_value P K) (z : shape_value P L) :
  IsShapeProjection p -> IsShapeProjection q ->
  IsNondegenerate P y -> IsNondegenerate P z ->
  shape_restrict P p y = shape_restrict P q z ->
  exists e : K = L,
    shape_comp (transport_shape e) p = q /\ shape_restrict P (transport_shape e) z = y.
Proof.
  intros proj_p proj_q nondeg_y nondeg_z same.
  destruct (nondegenerate_recover_projection_support P p q y z proj_p nondeg_y same) as [ps pi].
  destruct (nondegenerate_recover_projection_support P q p z y proj_q nondeg_z (eq_sym same)) as [qs qi].
  destruct proj_p as [p_span p_interval], proj_q as [q_span q_interval].
  destruct (coordinate_projection_support_ext _ _ p_span q_span (fun i => conj (ps i) (qs i)))
    as [span_dims span_word].
  destruct (coordinate_projection_support_ext _ _ p_interval q_interval (fun i => conj (pi i) (qi i)))
    as [interval_dims interval_word].
  assert (e : K = L) by (destruct K, L; cbn in *; now subst).
  exists e. destruct e. cbn. rewrite shape_comp_id_left, shape_restrict_id.
  assert (p = q).
  { apply shape_map_ext; now apply coordinate_map_ext. }
  subst q. split; [reflexivity|].
  rewrite <- (shape_restrict_projection_section P p y (fun _ => false) (fun _ => false))
    by (now split).
  rewrite same. now rewrite shape_restrict_projection_section.
Qed.

Corollary degeneracy_root_unique (P : ShapePresheaf) {J} (x : shape_value P J)
  (r s : DegeneracyRoot P x) :
  exists e : root_shape r = root_shape s,
    shape_comp (transport_shape e) (root_projection r) = root_projection s /\
    shape_restrict P (transport_shape e) (root_element s) = root_element r.
Proof.
  destruct r as [K p y proj_p nondeg_y eq_y], s as [L q z proj_q nondeg_z eq_z].
  cbn. eapply nondegenerate_decomposition_unique; try eassumption. now rewrite eq_y, eq_z.
Qed.

Definition nondegenerate_own_root (P : ShapePresheaf) {J} (x : shape_value P J)
  (nondegenerate : IsNondegenerate P x) : DegeneracyRoot P x :=
  Build_DegeneracyRoot P J x J (shape_id J) x (shape_projection_id J)
    nondegenerate (shape_restrict_id P J x).

Definition compose_degeneracy_root (P : ShapePresheaf) {J K}
  (p : ShapeMap J K) (y : shape_value P K) (x : shape_value P J) :
  IsShapeProjection p -> shape_restrict P p y = x ->
  DegeneracyRoot P y -> DegeneracyRoot P x.
Proof.
  intros projection restricts [L q z q_projection z_nondeg q_restrict].
  refine (Build_DegeneracyRoot P J x L (shape_comp q p) z _
    z_nondeg _).
  - now apply shape_projection_comp_closed.
  - now rewrite shape_restrict_comp, q_restrict.
Defined.

(* Deciding degeneracy with a witness gives a computable root. *)
Definition DecideDegeneracy (P : ShapePresheaf) : Type :=
  forall J (x : shape_value P J), (ProperDegeneracy P x + {IsNondegenerate P x})%type.

Theorem choose_degeneracy_root (P : ShapePresheaf) (decide : DecideDegeneracy P) J
  (x : shape_value P J) : DegeneracyRoot P x.
Proof.
  refine (well_founded_induction_type (well_founded_ltof Shape shape_degree)
    (fun J => forall x : shape_value P J, DegeneracyRoot P x) _ J x).
  clear J x. intros J smaller x.
  destruct (decide J x) as [[K p y projection lower restricts]|nondegenerate].
  - apply (compose_degeneracy_root P p y x projection restricts).
    exact (smaller K lower y).
  - now apply nondegenerate_own_root.
Defined.

(* With only a logical decision, existence is still a proposition. *)
Theorem degeneracy_root_exists (P : ShapePresheaf) :
  (forall J (x : shape_value P J), inhabited (ProperDegeneracy P x) \/ IsNondegenerate P x) ->
  forall J (x : shape_value P J), inhabited (DegeneracyRoot P x).
Proof.
  intros decide.
  refine (well_founded_induction (well_founded_ltof Shape shape_degree)
    (fun J => forall x : shape_value P J, inhabited (DegeneracyRoot P x)) _).
  intros J smaller x.
  destruct (decide J x) as [[[K p y projection lower restricts]]|nondegenerate].
  - destruct (smaller K lower y) as [root].
    constructor. exact (compose_degeneracy_root P p y x projection restricts root).
  - constructor. now apply nondegenerate_own_root.
Qed.

(* No decidability or classical axiom is needed for double-negated existence. *)
Theorem degeneracy_root_exists_double_negation (P : ShapePresheaf) J (x : shape_value P J) :
  ~~ inhabited (DegeneracyRoot P x).
Proof.
  refine (well_founded_induction (well_founded_ltof Shape shape_degree)
    (fun J => forall x : shape_value P J, ~~ inhabited (DegeneracyRoot P x)) _ J x).
  clear J x. intros J smaller x no_root.
  assert (nondegenerate : IsNondegenerate P x).
  { intros K p y projection lower restricts. apply (smaller K lower y).
    intros [root]. apply no_root. constructor.
    exact (compose_degeneracy_root P p y x projection restricts root). }
  apply no_root. constructor. now apply nondegenerate_own_root.
Qed.

(* A projection is a finite choice of increasing retained indices. For
   a candidate projection p, any x in its image satisfies p*(s*x), where
   s is a section of p. This tests degeneracy using only equality in P(J). *)
Import ListNotations.

Fixpoint words_of_length {A : Type} (alphabet : list A) (len : nat) : list (list A) :=
  match len with
  | 0 => [[]]
  | S len => flat_map (fun c => map (cons c) (words_of_length alphabet len)) alphabet
  end.

Lemma words_of_length_complete {A : Type} (alphabet word : list A) :
  incl word alphabet -> In word (words_of_length alphabet (length word)).
Proof.
  induction word as [|c word IH]; intros inside; cbn; [now left|].
  apply in_flat_map. exists c. split; [apply inside; now left|].
  apply in_map. apply IH. intros d in_tail. apply inside. now right.
Qed.

Definition checked_coordinate_word n m (word : list Coordinate) : list (CoordinateMap n m).
Proof.
  destruct (bool_dec (word_valid n m word) true) as [valid | invalid].
  - exact [Build_CoordinateMap n m word valid].
  - exact [].
Defined.

Lemma checked_coordinate_word_complete {n m} (f : CoordinateMap n m) :
  In f (checked_coordinate_word n m (coordinate_word f)).
Proof.
  unfold checked_coordinate_word.
  destruct (bool_dec (word_valid n m (coordinate_word f)) true) as [valid | invalid].
  - left. now apply coordinate_map_ext.
  - exact (False_rect _ (invalid (coordinate_valid f))).
Qed.

Definition coordinate_projection_candidates n m : list (CoordinateMap n m) :=
  flat_map (checked_coordinate_word n m)
    (words_of_length (map Retained (seq 0 n)) m).

Lemma coordinate_projection_candidates_complete {n m} (f : CoordinateMap n m) :
  IsCoordinateProjection f -> In f (coordinate_projection_candidates n m).
Proof.
  intro projection. unfold coordinate_projection_candidates. apply in_flat_map.
  exists (coordinate_word f). split; [|apply checked_coordinate_word_complete].
  pose proof (words_of_length_complete (map Retained (seq 0 n)) (coordinate_word f)) as complete.
  rewrite coordinate_length in complete. apply complete.
  intros c inside. rewrite projection in inside at 1.
  apply in_map_iff in inside as [i [<- at_i]]. apply in_map.
  apply in_seq. pose proof (retained_indices_bound f i at_i). lia.
Qed.

Definition TargetedShapeMap J : Type := { K : Shape & ShapeMap J K }.

Definition shape_projection_candidates (J : Shape) : list (TargetedShapeMap J) :=
  flat_map (fun dims =>
    let K := Build_Shape (fst dims) (snd dims) in
    map (fun fs => existT (ShapeMap J) K (Build_ShapeMap J K (fst fs) (snd fs)))
      (list_prod (coordinate_projection_candidates (span_count J) (span_count K))
        (coordinate_projection_candidates (interval_count J) (interval_count K))))
    (list_prod (seq 0 (S (span_count J))) (seq 0 (S (interval_count J)))).

Lemma shape_projection_candidates_complete {J K} (p : ShapeMap J K) :
  IsShapeProjection p ->
  In (existT (ShapeMap J) K p) (shape_projection_candidates J).
Proof.
  intros [ps pi]. unfold shape_projection_candidates. apply in_flat_map.
  destruct K as [s i]. exists (s, i). split.
  - apply in_prod; apply in_seq.
    + pose proof (coordinate_projection_degree _ ps). cbn in *. lia.
    + pose proof (coordinate_projection_degree _ pi). cbn in *. lia.
  - cbn. apply in_map_iff. exists (span_coordinates p, interval_coordinates p).
    split; [now destruct p|].
    apply in_prod; now apply coordinate_projection_candidates_complete.
Qed.

Definition coordinate_eq_dec (a b : Coordinate) : {a = b} + {a <> b}.
Proof. decide equality; [apply bool_dec|apply Nat.eq_dec]. Defined.

Definition coordinate_projection_dec {n m} (f : CoordinateMap n m) :
  {IsCoordinateProjection f} + {~ IsCoordinateProjection f}.
Proof. unfold IsCoordinateProjection. apply list_eq_dec, coordinate_eq_dec. Defined.

Definition shape_projection_dec {J K} (f : ShapeMap J K) :
  {IsShapeProjection f} + {~ IsShapeProjection f}.
Proof.
  destruct (coordinate_projection_dec (span_coordinates f)),
    (coordinate_projection_dec (interval_coordinates f)); unfold IsShapeProjection; tauto.
Defined.

Definition DecideShapeValueEquality (P : ShapePresheaf) : Type :=
  forall J (x y : shape_value P J), {x = y} + {x <> y}.

Definition NoDegeneracyAlong (P : ShapePresheaf) {J} (x : shape_value P J)
  (candidate : TargetedShapeMap J) : Prop :=
  match candidate with
  | existT _ K p =>
      IsShapeProjection p -> shape_degree K < shape_degree J ->
      forall y : shape_value P K, shape_restrict P p y <> x
  end.

Definition test_degeneracy (P : ShapePresheaf) (decide : DecideShapeValueEquality P)
  {J} (x : shape_value P J) (candidate : TargetedShapeMap J) :
  (ProperDegeneracy P x + {NoDegeneracyAlong P x candidate})%type.
Proof.
  destruct candidate as [K p]. cbn. destruct (shape_projection_dec p) as [projection|no_proj].
  2: right; contradiction.
  destruct (lt_dec (shape_degree K) (shape_degree J)) as [lower|not_lower].
  2: right; contradiction.
  pose (section := shape_section p (fun _ => false) (fun _ => false)).
  pose (y := shape_restrict P section x).
  destruct (decide J (shape_restrict P p y) x) as [same|different].
  - left. exact (Build_ProperDegeneracy P J x K p y projection lower same).
  - right. intros _ _ z same. apply different. unfold y. rewrite <- same.
    unfold section. now rewrite shape_restrict_projection_section.
Defined.

Definition search_degeneracy (P : ShapePresheaf) (decide : DecideShapeValueEquality P)
  {J} (x : shape_value P J) (candidates : list (TargetedShapeMap J)) :
  (ProperDegeneracy P x +
    {forall candidate, In candidate candidates -> NoDegeneracyAlong P x candidate})%type.
Proof.
  induction candidates as [|candidate tail search_tail].
  - right. intros c [].
  - destruct (test_degeneracy P decide x candidate) as [found|not_here]; [now left|].
    destruct search_tail as [found|not_later]; [now left|].
    right. intros c [<-|inside]; [exact not_here|now apply not_later].
Defined.

Definition decide_degeneracy_by_equality (P : ShapePresheaf)
  (decide : DecideShapeValueEquality P) : DecideDegeneracy P.
Proof.
  intros J x.
  destruct (search_degeneracy P decide x (shape_projection_candidates J)) as [found|not_found].
  - now left.
  - right. intros K p y projection lower.
    apply (not_found (existT (ShapeMap J) K p)).
    + now apply shape_projection_candidates_complete.
    + exact projection.
    + exact lower.
Defined.

Definition choose_degeneracy_root_by_equality (P : ShapePresheaf)
  (decide : DecideShapeValueEquality P) J (x : shape_value P J) : DegeneracyRoot P x :=
  choose_degeneracy_root P (decide_degeneracy_by_equality P decide) J x.
