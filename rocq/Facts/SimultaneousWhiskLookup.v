(* Lookup equality in the planar and generator judgments. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain ContractionIdentity.
From CaTTExp.FreeStructure Require Import PlanarPieces.
Import ListNotations.

Lemma planar_equal_lookup D E : (forall c, D c = E c) -> forall T, planar D T -> planar E T.
Proof.
  intro same. induction T as [X|P g Y Ts IH] using nested_tree_ind; intro typed.
  - inversion typed; subst. constructor. now rewrite <- same.
  - inversion typed as [|? ? ? ? output gap shape children]; subst.
    constructor; [now rewrite <- same|exact gap| |].
    + now apply (ContractionIdentity.globular_lookup D E g).
    + rewrite Forall_forall in *. intros U inside. now apply IH, children.
Qed.

Lemma piece_equal_lookup D E names : (forall c, D c = E c) ->
  (forall G ins out, piece D names G ins out -> piece E names G ins out) /\
  (forall Gs ins roots, pieces D names Gs ins roots -> pieces E names Gs ins roots).
Proof.
  intro same. apply CoherenceDomain.piece_pieces_ind.
  - intros X found object. constructor; [exact found|now rewrite <- same].
  - intros c Xs Y Gs ins inside out base dir children IH.
    econstructor; try eassumption; now rewrite <- same.
  - constructor.
  - intros G Gs ins rest X Xs head head_E tail tail_E. now constructor.
Qed.

Lemma degree_equal_lookup D E : (forall c, D c = E c) -> forall G, degree D G = degree E G.
Proof.
  intro same. induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [degree]. rewrite same. f_equal.
  induction IH; cbn [fold_right]; [reflexivity|now rewrite H, IHIH].
Qed.

Scheme lookup_value_ind := Induction for value_of Sort Prop
with lookup_cell_ind := Induction for the_cell Sort Prop.
Combined Scheme lookup_value_cell_ind from lookup_value_ind, lookup_cell_ind.

Lemma value_equal_lookup D E names : (forall c, D c = E c) ->
  forall t z, value_of D names t z -> value_of E names t z.
Proof.
  assert (both :
    (forall D names t z, value_of D names t z ->
      forall E, (forall c, D c = E c) -> value_of E names t z) /\
    (forall D names A z, the_cell D names A z -> True)).
  { apply lookup_value_cell_ind.
    - intros D' ns X member object E' same. apply value_ob; [exact member|now rewrite <- same].
    - intros D' ns c Xs Y member inputs output base dir E' same.
      eapply value_var; try eassumption; now rewrite <- same.
    - intros. eapply value_coh; try eassumption. intros x occurs. solve [eauto].
    - intros; exact I.
    - intros; exact I.
    - intros; exact I. }
  intros same t z typed. exact (Logic.proj1 both D names t z typed E same).
Qed.

Lemma boundary_equal_lookup D E : (forall c, D c = E c) -> forall G, boundary D G = boundary E G.
Proof.
  intro same. induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [boundary]. rewrite same.
  assert (sum_same : forall Gs, sum (degree D) Gs = sum (degree E) Gs).
  { intro Gs'. unfold sum. induction Gs' as [|G Gs' step]; cbn [fold_right]; [reflexivity|].
    now rewrite (degree_equal_lookup D E same), step. }
  rewrite sum_same.
  f_equal.
  lazymatch goal with
  | |- ?left 0 [] 0 Gs = ?right 0 [] 0 Gs =>
      set (go_D := left); set (go_E := right)
  end.
  assert (walk : forall i before prior, go_D i before prior Gs = go_E i before prior Gs).
  { induction IH as [|G Gs local _ step]; intros i before prior; [reflexivity|].
    cbn beta iota zeta delta [go_D go_E] in *.
    now rewrite local, (degree_equal_lookup D E same), step. }
  apply walk.
Qed.

Lemma part_equal_lookup D E : (forall c, D c = E c) -> forall s z, part D s z = part E s z.
Proof.
  intros same s z. unfold part. apply flat_map_ext. intros G. now rewrite (boundary_equal_lookup D E same).
Qed.

Lemma stands_equal_lookup D E : (forall c, D c = E c) ->
  forall G g offset, stands D g offset G <-> stands E g offset G.
Proof.
  intro lookup. induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros g offset; [reflexivity|].
  cbn [stands]. rewrite lookup.
  assert (same : forall offset',
      (fix go o Gs := match Gs with [] => True | G :: tail => stands D g o G /\ go (o + leaves G) tail end) offset' Gs <->
      (fix go o Gs := match Gs with [] => True | G :: tail => stands E g o G /\ go (o + leaves G) tail end) offset' Gs).
  { induction IH as [|G Gs local _ rest]; intro offset'; [reflexivity|].
    cbn beta iota zeta. now rewrite local, rest. }
  now rewrite same.
Qed.

Lemma the_cell_equal_lookup D E names : (forall c, D c = E c) ->
  forall A z, the_cell D names A z -> the_cell E names A z.
Proof.
  intros same A z result.
  assert (pieces : forall G ins out, piece D names G ins out <-> piece E names G ins out).
  { intros G ins out. split.
    - exact (Logic.proj1 (piece_equal_lookup D E names same) G ins out).
    - exact (Logic.proj1 (piece_equal_lookup E D names (fun c => eq_sym (same c))) G ins out). }
  assert (map_iff : forall ins out v, is_map D names ins out v <-> is_map E names ins out v).
  { intros ins out v. unfold is_map.
    setoid_rewrite pieces. now setoid_rewrite (degree_equal_lookup D E same). }
  assert (cell_iff : forall g ins out n a b v,
    is_cell D names g ins out n a b v <-> is_cell E names g ins out n a b v).
  { intros g ins out n a b v. unfold is_cell.
    rewrite !(part_equal_lookup D E same).
    assert (valid :
      Forall (fun G => piece D names G ins out /\ degree D G = n /\ stands D g 0 G) v <->
      Forall (fun G => piece E names G ins out /\ degree E G = n /\ stands E g 0 G) v).
    { rewrite !Forall_forall. split; intros all G occurs; specialize (all G occurs).
      - now rewrite <- pieces, <- (degree_equal_lookup D E same), <- (stands_equal_lookup D E same).
      - now rewrite pieces, (degree_equal_lookup D E same), (stands_equal_lookup D E same). }
    now rewrite valid. }
  destruct result as [D' ns ins out v found|D' ns g A' t u ins out a b v base left right found|D' ns g A' t u a b left right equal]; subst.
  - apply one_map. destruct found as [existence unique].
    split; [now apply map_iff|]. intros v' shaped. apply unique. now apply map_iff.
  - eapply one_cell; [exact base|eapply value_equal_lookup; eassumption|eapply value_equal_lookup; eassumption|].
    destruct found as [existence unique]. split; [now apply cell_iff|].
    intros v' shaped. apply unique. now apply cell_iff.
  - eapply one_eq; [eapply value_equal_lookup; eassumption|eapply value_equal_lookup; eassumption|exact equal].
Qed.
