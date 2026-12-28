(* Both faces of a positive generator are present, with their signs determining the order. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces GeneratorOrder PastingOrder.
Import ListNotations.

Scheme piece_mut_ind := Induction for piece Sort Prop
with pieces_mut_ind := Induction for pieces Sort Prop.
Combined Scheme piece_mutual_ind from piece_mut_ind, pieces_mut_ind.

Section BoundaryOrder.
Context (D : look) (xs : list nat) (position : nat -> nat) (gap : option (list tm * tm) -> nat).
Context (labels : forall c k h B t u, In c xs -> D c = cell k h B t u ->
  exists a b, t = var a /\ u = var b /\ In a xs /\ In b xs /\ D a = B /\ D b = B /\
    position a < position c /\ position c < position b /\ canonical_gap D gap c = h).

Local Abbreviation word := (generator_word D gap).
Local Abbreviation earlier s G H := (signed_lex D position s (word G) (word H)).

Local Lemma positive_label c :
  In c xs -> 0 < levels (D c) ->
  exists k h a b B, D c = cell k h B (var a) (var b) /\
    D a = B /\ D b = B /\ position a < position c /\ position c < position b /\
    canonical_gap D gap c = h.
Proof.
  intros occurs positive.
  destruct (D c) as [|Xs Z|k h B t u] eqn:decl; try solve [cbn in positive; lia].
  destruct (labels _ _ _ _ _ _ occurs decl) as (a & b & -> & -> & _ & _ & A & B' & lo & hi & at_gap).
  exists k, h, a, b, B. repeat split; assumption || reflexivity.
Qed.

Local Lemma node_face_order c Gs s F :
  In c xs -> node_face D c Gs s F -> earlier s (GN c Gs) F.
Proof.
  intros occurs (k & a & b & tail & last & side).
  assert (positive : 0 < levels (D c)).
  { rewrite <- view_dimension. unfold dim. rewrite <- length_rev, last. cbn [length]. lia. }
  destruct (positive_label c occurs positive) as (j & h & x & y & B & decl & L & R & lo & hi & at_gap).
  rewrite decl in last. cbn [view faces] in last. rewrite rev_app_distr in last.
  cbn [rev app] in last. injection last as <- <- <- <-.
  assert (gap_x : canonical_gap D gap x = h).
  { unfold canonical_gap in *. rewrite L. now rewrite decl in at_gap. }
  assert (gap_y : canonical_gap D gap y = h).
  { unfold canonical_gap in *. rewrite R. now rewrite decl in at_gap. }
  rewrite decl in side. cbn [view gap_of] in side.
  destruct side as [[-> ->]|[-> ->]]; cbn [generator_word]; rewrite at_gap, ?gap_x, ?gap_y;
    unfold label_append; apply signed_lex_prefix; rewrite !firstn_map, generator_words_degree.
  - destruct (Nat.odd (sum (degree D) (firstn h Gs))); now left.
  - destruct (Nat.odd (sum (degree D) (firstn h Gs))); now left.
Qed.

Local Lemma child_sign_weight c pre :
  In c xs ->
  (if length pre <? gap_of (view (D c)) then sum (degree D) pre
   else sum (degree D) pre + dim (view (D c))) =
  (if length pre <? canonical_gap D gap c then sum (degree D) pre
   else levels (D c) + sum (degree D) pre).
Proof.
  intro occurs. rewrite view_dimension.
  destruct (D c) as [|Xs Z|k h B t u] eqn:decl; cbn [view gap_of levels].
  - destruct (_ <? _), (_ <? _); lia.
  - destruct (_ <? _), (_ <? _); lia.
  - destruct (labels _ _ _ _ _ _ occurs decl) as (a & b & _ & _ & _ & _ & _ & _ & _ & _ & at_gap).
    rewrite at_gap. destruct (_ <? _); lia.
Qed.

Local Lemma child_face_order c pre G post s H :
  In c xs -> earlier s G H ->
  let sign := xorb s (Nat.odd (if length pre <? gap_of (view (D c)) then sum (degree D) pre
                            else sum (degree D) pre + dim (view (D c)))) in
  earlier sign (GN c (pre ++ G :: post)) (GN c (pre ++ H :: post)).
Proof.
  intros occurs smaller. cbn zeta. rewrite child_sign_weight by exact occurs.
  cbn [generator_word]. rewrite !map_app. cbn [map].
  destruct (length pre <? canonical_gap D gap c) eqn:slot.
  - apply Nat.ltb_lt in slot.
    rewrite !label_append_before by now rewrite length_map.
    apply signed_lex_prefix. rewrite generator_words_degree.
    destruct s, (Nat.odd (sum (degree D) pre)); now apply signed_lex_suffix.
  - apply Nat.ltb_ge in slot.
    rewrite !label_append_after by now rewrite length_map.
    apply signed_lex_prefix. rewrite label_append_weight, generator_words_degree.
    destruct s, (Nat.odd (levels (D c) + sum (degree D) pre)); now apply signed_lex_suffix.
Qed.

Local Lemma node_faces_present c Gs s :
  In c xs -> 0 < levels (D c) -> exists F, node_face D c Gs s F.
Proof.
  intros occurs positive.
  destruct (positive_label c occurs positive) as (k & h & a & b & B & decl & _).
  set (q := Nat.odd (sum (degree D) (firstn (gap_of (view (D c))) Gs))).
  destruct (Bool.bool_dec s q) as [same|different].
  - exists (GN b Gs). exists k, a, b, (rev (faces (view B))).
    split; [rewrite decl; cbn [view faces]; now rewrite rev_app_distr|now left].
  - assert (same : s = negb q) by (destruct s, q; cbn in *; congruence).
    exists (GN a Gs). exists k, a, b, (rev (faces (view B))).
    split; [rewrite decl; cbn [view faces]; now rewrite rev_app_distr|now right].
Qed.

Local Lemma positive_child Gs :
  0 < sum (degree D) Gs -> exists G, In G Gs /\ 0 < degree D G.
Proof.
  induction Gs as [|G Gs IH]; cbn [sum fold_right In]; [lia|].
  change (0 < degree D G + sum (degree D) Gs -> exists H, (G = H \/ In H Gs) /\ 0 < degree D H).
  intros positive.
  destruct (Nat.eq_dec (degree D G) 0) as [zero|nonzero].
  - destruct (IH ltac:(lia)) as (H & inside & high). exists H. split; [now right|exact high].
  - exists G. split; [now left|lia].
Qed.

Local Definition ordered_faces G :=
  (forall s F, In (s,F) (boundary D G) -> earlier s G F) /\
  (forall s, 0 < degree D G -> exists F, In (s,F) (boundary D G)).

Local Lemma piece_boundary_properties :
  (forall G ins Z, piece D xs G ins Z -> ordered_faces G) /\
  (forall Gs ins Xs, pieces D xs Gs ins Xs -> Forall ordered_faces Gs).
Proof.
  apply piece_mutual_ind.
  - intros X occurs declaration. split; [contradiction|cbn [degree]; lia].
  - intros c ins Z Gs used occurs output base directed children IH.
    rewrite Forall_forall in IH.
    split.
    + intros s F boundary. apply boundary_node in boundary as [local|child].
      * now apply node_face_order.
      * destruct child as (pre & G & post & b & H & -> & present & -> & ->).
        apply child_face_order; [exact occurs|].
        assert (child_in : In G (pre ++ G :: post)) by (apply in_or_app; now right; left).
        now apply (proj1 (IH G child_in)).
    + intros s high. destruct (Nat.eq_dec (levels (D c)) 0) as [zero|nonzero].
      * assert (children_positive : 0 < sum (degree D) Gs) by (change (0 < levels (D c) + sum (degree D) Gs) in high; lia).
        destruct (positive_child Gs children_positive) as (G & inside & G_positive).
        destruct (in_split _ _ inside) as (pre & post & shape).
        set (q := Nat.odd (if length pre <? gap_of (view (D c)) then sum (degree D) pre
                         else sum (degree D) pre + dim (view (D c)))).
        destruct (proj2 (IH G inside) (xorb s q) G_positive) as (F & present).
        exists (GN c (pre ++ F :: post)). apply boundary_node. right.
        exists pre, G, post, (xorb s q), F. repeat split; try assumption.
        fold q. destruct s, q; reflexivity.
      * destruct (node_faces_present c Gs s occurs ltac:(lia)) as (F & present).
        exists F. apply boundary_node. now left.
  - constructor.
  - intros G Gs ins ins' X Xs first IH1 tail IH2. now constructor.
Qed.

End BoundaryOrder.

Theorem pasting_boundary_order D xs :
  NoDup xs -> pasting D xs -> exists R : gcell -> gcell -> Prop,
    (forall G H, R G H \/ ~ R G H) /\
    (forall G, ~ R G G) /\
    (forall F G H, R F G -> R G H -> R F H) /\
    (forall ins Z G H s, piece D xs G ins Z -> In (s,H) (boundary D G) ->
      if s then R H G else R G H) /\
    (forall ins Z G s, piece D xs G ins Z -> 0 < degree D G -> exists H, In (s,H) (boundary D G)).
Proof.
  intros fresh planar.
  destruct (pasting_label_order D xs fresh planar) as (position & gap & labels).
  pose proof (proj1 (piece_boundary_properties D xs position gap labels)) as order.
  exists (fun G H => signed_lex D position false (generator_word D gap G) (generator_word D gap H)).
  repeat split.
  - intros G H. apply signed_lex_dec.
  - intro G. apply signed_lex_irrefl.
  - intros F G H. apply signed_lex_trans.
  - intros ins Z G H s formed face.
    pose proof (proj1 (order _ _ _ formed) s H face) as compared.
    destruct s; [now apply signed_lex_reverse in compared|exact compared].
  - intros ins Z G s formed high. exact (proj2 (order _ _ _ formed) s high).
Qed.

Lemma face_in_part D s H z : In H (part D s z) <->
  exists G, In G z /\ In (s, H) (boundary D G).
Proof.
  unfold part. rewrite in_flat_map.
  split.
  - intros (G & occurs & selected).
    apply in_map_iff in selected as ([sign face] & <- & selected).
    apply filter_In in selected as [inside checked]. cbn [fst] in checked.
    apply (proj1 (eqb_true_iff sign s)) in checked. subst sign. now exists G.
  - intros (G & occurs & inside). exists G. split; [exact occurs|].
    apply in_map_iff. exists (s, H). split; [reflexivity|].
    apply filter_In. split; [exact inside|apply eqb_reflx].
Qed.

Lemma finite_minimal {A} (R : A -> A -> Prop)
    (decide : forall x y, R x y \/ ~ R x y)
    (irreflexive : forall x, ~ R x x)
    (transitive : forall x y z, R x y -> R y z -> R x z)
    xs : xs <> [] -> exists x, In x xs /\ forall y, In y xs -> ~ R y x.
Proof.
  induction xs as [|x xs IH]; [contradiction|].
  intros _. destruct xs as [|head tail].
  - exists x. split; [now left|]. intros y [<-|[]]. apply irreflexive.
  - destruct (IH ltac:(discriminate)) as (best & occurs & minimal).
    destruct (decide x best) as [before | not_before].
    + exists x. split; [now left|].
      intros y [<-|inside] smaller; [now apply (irreflexive x)|].
      apply (minimal y inside). now apply (transitive y x best).
    + exists best. split; [now right|].
      intros y [<-|inside]; [exact not_before | now apply minimal].
Qed.
