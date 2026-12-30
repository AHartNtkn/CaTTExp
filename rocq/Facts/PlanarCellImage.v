(* Positive chain images retain their ordered objects, degree and gap. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain PlanarMapSubstitution.
Import ListNotations.

Local Fixpoint graft_forest (Gs args : list gcell) : list gcell * list gcell :=
  match Gs with
  | [] => ([], args)
  | G :: Gs =>
      let '(H, args') := graft G args in
      let '(Hs, args'') := graft_forest Gs args' in
      (H :: Hs, args'')
  end.

(* A gap predicate accounts for reindexing after each input is replaced by
   an entire input word. It applies only to positive-dimensional labels. *)
Local Fixpoint placement D (ok : nat -> Prop) (G : gcell) : Prop :=
  match G with
  | GE _ => True
  | GN c Gs =>
      (levels (D c) = 0 \/ ok (sum leaves (firstn (gap_of (view (D c))) Gs))) /\
      (fix forest ok Gs :=
        match Gs with
        | [] => True
        | K :: Ks => placement D ok K /\ forest (fun i => ok (leaves K + i)) Ks
        end) ok Gs
  end.

Local Fixpoint forest_placement D (ok : nat -> Prop) (Gs : list gcell) : Prop :=
  match Gs with
  | [] => True
  | G :: Gs => placement D ok G /\ forest_placement D (fun i => ok (leaves G + i)) Gs
  end.

Fixpoint forest_stands D g o (Gs : list gcell) : Prop :=
  match Gs with
  | [] => True
  | G :: Gs => stands D g o G /\ forest_stands D g (o + leaves G) Gs
  end.

Local Lemma placement_vertex D c Gs p :
  placement D p (GN c Gs) <->
  (levels (D c) = 0 \/ p (sum leaves (firstn (gap_of (view (D c))) Gs))) /\ forest_placement D p Gs.
Proof.
  cbn [placement]. apply and_iff_compat_l.
  revert p. induction Gs as [|G Gs IH]; intro p; [reflexivity|].
  cbn [forest_placement].
  apply and_iff_compat_l, IH.
Qed.

Local Lemma stands_vertex D c Gs g o :
  stands D g o (GN c Gs) <->
  (levels (D c) = 0 \/ o + sum leaves (firstn (gap_of (view (D c))) Gs) = g) /\ forest_stands D g o Gs.
Proof.
  cbn [stands]. apply and_iff_compat_l.
  revert o. induction Gs as [|G Gs IH]; intro o; [reflexivity|].
  cbn [forest_stands].
  apply and_iff_compat_l, IH.
Qed.

Local Lemma sum_leaves_firstn_le i Gs :
  sum leaves (firstn i Gs) <= sum leaves Gs.
Proof.
  revert i. induction Gs as [|G Gs IH]; intros [|i]; try (cbn [firstn sum fold_right]; lia).
  specialize (IH i).
  change (leaves G + sum leaves (firstn i Gs) <= leaves G + sum leaves Gs).
  lia.
Qed.

Local Lemma placement_weaken D xs :
  (forall G ins out, piece D xs G ins out ->
    forall (p q : nat -> Prop), (forall i, i <= leaves G -> p i -> q i) ->
      placement D p G -> placement D q G) /\
  (forall Gs ins outs, pieces D xs Gs ins outs ->
    forall (p q : nat -> Prop), (forall i, i <= sum leaves Gs -> p i -> q i) ->
      forest_placement D p Gs -> forest_placement D q Gs).
Proof.
  apply piece_pieces_ind.
  - intros. exact I.
  - intros c Xs out Gs ins _ _ _ _ _ IH p q implication fit.
    apply placement_vertex in fit as [root children].
    apply placement_vertex.
    split.
    + destruct root as [zero|positive]; [now left|right].
      apply implication; [apply sum_leaves_firstn_le|exact positive].
    + exact (IH p q implication children).
  - intros. exact I.
  - intros G Gs ins ins' X Xs _ IH _ IH' p q implication [head tail].
    cbn [forest_placement]. split.
    + apply (IH p q); [|exact head].
      intros i bound; apply implication.
      change (i <= leaves G + sum leaves Gs). lia.
    + eapply IH'; [|exact tail]. intros i bound. apply implication.
      change (leaves G + i <= leaves G + sum leaves Gs). lia.
Qed.

Local Lemma stands_placement D xs :
  (forall G ins out, piece D xs G ins out ->
    forall g o, stands D g o G <-> placement D (fun i => o + i = g) G) /\
  (forall Gs ins outs, pieces D xs Gs ins outs ->
    forall g o, forest_stands D g o Gs <-> forest_placement D (fun i => o + i = g) Gs).
Proof.
  apply piece_pieces_ind.
  - intros. reflexivity.
  - intros c Xs out Gs ins _ _ _ _ _ IH g o.
    now rewrite stands_vertex, placement_vertex, IH.
  - intros. reflexivity.
  - intros G Gs ins ins' X Xs _ IH forest IH' g o. cbn [forest_stands forest_placement].
    rewrite IH, IH'. apply and_iff_compat_l.
    split; intro fit.
    + eapply (proj2 (placement_weaken D xs)); [exact forest| |exact fit].
      intros i _ eq. cbn beta in *. lia.
    + eapply (proj2 (placement_weaken D xs)); [exact forest| |exact fit].
      intros i _ eq. cbn beta in *. lia.
Qed.

Local Lemma sum_app (f : gcell -> nat) left right :
  sum f (left ++ right) = sum f left + sum f right.
Proof.
  induction left as [|G left IH]; [reflexivity|].
  unfold sum in *. cbn [app fold_right]. rewrite IH. lia.
Qed.

Local Lemma sum_leaves_firstn_app left right i :
  sum leaves (firstn (length left + i) (left ++ right)) =
  sum leaves left + sum leaves (firstn i right).
Proof.
  rewrite firstn_app, firstn_all2, sum_app by lia.
  now replace (length left + i - length left) with i by lia.
Qed.

Local Lemma piece_leaf_count D xs :
  (forall G ins out, piece D xs G ins out -> leaves G = length ins) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> sum leaves Gs = length ins).
Proof.
  apply piece_pieces_ind.
  - reflexivity.
  - intros c Xs out Gs ins _ _ _ _ _ IH. exact IH.
  - reflexivity.
  - intros G Gs ins ins' X Xs _ IH _ IH'.
    change (leaves G + sum leaves Gs = length (ins ++ ins')).
    now rewrite length_app, IH, IH'.
Qed.

Local Lemma forest_length D xs Gs ins outs :
  pieces D xs Gs ins outs -> length Gs = length outs.
Proof. induction 1; cbn [length]; congruence. Qed.

Local Lemma forest_split D xs Ks all left right :
  pieces D xs Ks all (left ++ right) ->
  exists Ks_left Ks_right ins_left ins_right,
    Ks = Ks_left ++ Ks_right /\ all = ins_left ++ ins_right /\
    pieces D xs Ks_left ins_left left /\ pieces D xs Ks_right ins_right right.
Proof.
  revert Ks all. induction left as [|Y left IH]; intros Ks all formed.
  - exists [], Ks, [], all. repeat split; [constructor|exact formed].
  - cbn [app] in formed.
    inversion formed as [|K rest ins ins' X Xs head tail]; subst.
    destruct (IH _ _ tail) as (Ks_left & Ks_right & ins_left & ins_right & split_args &
      split_inputs & formed_left & formed_right).
    subst rest ins'.
    exists (K :: Ks_left), Ks_right, (ins ++ ins_left), ins_right.
    split; [reflexivity|]. split; [now rewrite app_assoc|].
    split; [now constructor|exact formed_right].
Qed.

Local Lemma forest_stands_app D g o left right :
  forest_stands D g o (left ++ right) <->
  forest_stands D g o left /\ forest_stands D g (o + sum leaves left) right.
Proof.
  revert o. induction left as [|G left IH]; intro o; cbn [app forest_stands].
  - change (forest_stands D g o right <-> True /\ forest_stands D g (o + 0) right).
    rewrite Nat.add_0_r. tauto.
  - rewrite IH.
    replace (o + sum leaves (G :: left)) with (o + leaves G + sum leaves left)
      by (unfold sum; cbn [fold_right]; lia).
    tauto.
Qed.

Local Definition expanded o args i := o + sum leaves (firstn i args).

Local Lemma graft_stands_mutual D xs :
  (forall G ins out, piece D xs G ins out ->
    forall args inputs rest g o, pieces D xs args inputs ins ->
    placement D (fun i => expanded o args i = g) G ->
    forest_stands D g o args ->
    exists H, graft G (args ++ rest) = (H, rest) /\ piece D xs H inputs out /\ stands D g o H) /\
  (forall Gs ins outs, pieces D xs Gs ins outs ->
    forall args inputs rest g o, pieces D xs args inputs ins ->
    forest_placement D (fun i => expanded o args i = g) Gs ->
    forest_stands D g o args ->
    exists Hs, graft_forest Gs (args ++ rest) = (Hs, rest) /\ pieces D xs Hs inputs outs /\
      forest_stands D g o Hs /\
      forall i, sum leaves (firstn i Hs) = sum leaves (firstn (sum leaves (firstn i Gs)) args)).
Proof.
  apply piece_pieces_ind.
  - intros X _ _ args inputs rest g o formed _ allowed.
    inversion formed as [|K Ks ins ins' X' Xs head tail]; subst.
    inversion tail; subst. exists K. split; [reflexivity|].
    cbn [forest_stands] in allowed. now rewrite app_nil_r.
  - intros c Xs out Gs ins declared output base directed forest IH args inputs rest g o formed fit allowed.
    apply placement_vertex in fit as [root children].
    destruct (IH args inputs rest g o formed children allowed) as (Hs & grafted & built & fits & prefix).
    exists (GN c Hs). split.
    + cbn [graft]. fold graft_forest. now rewrite grafted.
    + split; [eapply piece_vertex; eassumption|].
      apply stands_vertex. rewrite prefix. now split.
  - intros args inputs rest g o formed _ _. inversion formed; subst.
    exists []. repeat split; try constructor. now intros [|i].
  - intros G Gs ins ins' X Xs built IHhead forest IHtail args inputs rest g o formed [head tail] allowed.
    destruct (forest_split D xs args inputs ins ins' formed)
      as (left & right & ins_left & ins_right & -> & -> & formed_left & formed_right).
    pose proof (forest_length D xs _ _ _ formed_left) as length_left.
    pose proof (proj1 (piece_leaf_count D xs) _ _ _ built) as leaves_G.
    apply forest_stands_app in allowed as [fits_left fits_right].
    assert (head' : placement D (fun i => expanded o left i = g) G).
    { (* Only the original leaf indices are used, including both end gaps. *)
      eapply (proj1 (placement_weaken D xs)); [exact built| |exact head].
      intros i bound. unfold expanded.
      rewrite firstn_app.
      replace (i - length left) with 0 by lia.
      now cbn [firstn]; rewrite app_nil_r. }
    assert (tail' : forest_placement D (fun i => expanded (o + sum leaves left) right i = g) Gs).
    { eapply (proj2 (placement_weaken D xs)); [exact forest| |exact tail].
      intros i _ gap. cbn beta in *. unfold expanded in *. rewrite leaves_G, <- length_left in gap.
      rewrite sum_leaves_firstn_app in gap. lia. }
    destruct (IHhead _ _ (right ++ rest) _ _ formed_left head' fits_left)
      as (H & grafted_head & built_head & fits_head).
    destruct (IHtail _ _ rest _ _ formed_right tail' fits_right)
      as (Hs & grafted_tail & built_tail & fits_tail & prefix).
    assert (leaves_H : leaves H = sum leaves left).
    { rewrite (proj1 (piece_leaf_count D xs) _ _ _ built_head).
      symmetry. exact (proj2 (piece_leaf_count D xs) _ _ _ formed_left). }
    exists (H :: Hs). split.
    + rewrite <- app_assoc. cbn [graft_forest]. now rewrite grafted_head, grafted_tail.
    + split; [now constructor|].
      split; [cbn [forest_stands]; now rewrite leaves_H|].
      intros [|i]; [reflexivity|].
      change (leaves H + sum leaves (firstn i Hs) =
        sum leaves (firstn (leaves G + sum leaves (firstn i Gs)) (left ++ right))).
      now rewrite leaves_H, prefix, leaves_G, <- length_left, sum_leaves_firstn_app.
Qed.

Local Lemma zero_placement D xs :
  (forall G ins out, piece D xs G ins out -> degree D G = 0 ->
    forall p, placement D p G) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> sum (degree D) Gs = 0 ->
    forall p, forest_placement D p Gs).
Proof.
  apply piece_pieces_ind.
  - intros. exact I.
  - intros c Xs out Gs ins _ _ _ _ _ IH zero p.
    change (levels (D c) + sum (degree D) Gs = 0) in zero.
    apply placement_vertex. split; [left; lia|apply IH; lia].
  - intros. exact I.
  - intros G Gs ins ins' X Xs _ IH _ IH' zero p.
    change (degree D G + sum (degree D) Gs = 0) in zero.
    cbn [forest_placement]. split; [apply IH|apply IH']; lia.
Qed.

(* When the original generator contributes positive degree, its gap
   expands by the input words preceding it. The arguments are placed in the
   destination gap with their final offsets. *)
Theorem graft_piece_degree_gap D xs G ins out args inputs rest h g o :
  piece D xs G ins out -> pieces D xs args inputs ins ->
  stands D h 0 G -> (degree D G = 0 \/ o + sum leaves (firstn h args) = g) ->
  forest_stands D g o args ->
  exists H, graft G (args ++ rest) = (H, rest) /\ piece D xs H inputs out /\
    degree D H = degree D G + sum (degree D) args /\ stands D g o H.
Proof.
  intros formed arguments at_h gap at_g.
  assert (fits : placement D (fun i => expanded o args i = g) G).
  { destruct gap as [zero|shifted].
    - exact (proj1 (zero_placement D xs) _ _ _ formed zero _).
    - apply (proj1 (placement_weaken D xs) G ins out formed (fun i => i = h)).
      + intros i _ eq. now subst i.
      + now apply (proj1 (proj1 (stands_placement D xs) G ins out formed h 0)). }
  destruct (proj1 (graft_stands_mutual D xs) _ _ _ formed args inputs rest g o arguments fits at_g)
    as (H & inserted & built & at_gap).
  destruct (graft_piece_arguments D xs G ins out args inputs rest formed arguments)
    as (K & inserted' & _ & degree_H).
  rewrite inserted in inserted'. inversion inserted'; subst K.
  now exists H.
Qed.

Record generator_image_assignment D xs E ys (rho : nat -> nat) (v : nat -> list gcell) : Prop := {
  generator_object_image : forall X, In X xs -> D X = star ->
    In (rho X) ys /\ E (rho X) = star /\ v X = [GE (rho X)];
  generator_chain_image : forall c ins out, In c xs ->
    base_of (view (D c)) = Some (map var ins, var out) -> all_to (D c) ->
    Forall (fun G => piece E ys G (map rho ins) (rho out) /\ degree E G = levels (D c) /\
      stands E (gap_of (view (D c))) 0 G) (v c)
}.

Local Definition image_arguments v Gs : list (list gcell) :=
  fold_right (fun Ks Kss => flat_map (fun K => map (cons K) Kss) Ks) [[]]
    (map (image v) Gs).

Section Image.
Context (D E : look) (xs ys : list nat) (rho : nat -> nat) (v : nat -> list gcell).
Context (assignment : generator_image_assignment D xs E ys rho v).

Local Lemma image_pieces :
  (forall G ins out, piece D xs G ins out -> forall g o, stands D g o G ->
    Forall (fun H => piece E ys H (map rho ins) (rho out) /\ degree E H = degree D G /\
      stands E g o H) (image v G)) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> forall g o, forest_stands D g o Gs ->
    forall args, In args (image_arguments v Gs) ->
    pieces E ys args (map rho ins) (map rho outs) /\
    sum (degree E) args = sum (degree D) Gs /\ forest_stands E g o args /\
    forall i, sum leaves (firstn i args) = sum leaves (firstn i Gs)).
Proof.
  apply piece_pieces_ind.
  - intros X declared object g o _.
    destruct (generator_object_image _ _ _ _ _ _ assignment X declared object)
      as (found & typed & value).
    cbn [image]. rewrite value. constructor; [|constructor].
    split; [now constructor|now split].
  - intros c Xs out Gs ins declared output base directed forest IH g o fits.
    apply stands_vertex in fits as [root children].
    cbn [image]. fold (image_arguments v Gs).
    apply Forall_forall. intros H occurs.
    apply in_flat_map in occurs as (K & in_value & options).
    apply in_map_iff in options as (args & <- & chosen).
    destruct (IH g o children args chosen) as (formed & degrees & args_fit & prefix).
    pose proof (generator_chain_image _ _ _ _ _ _ assignment c Xs out declared base directed) as values.
    apply Forall_forall with (x := K) in values; [|exact in_value].
    destruct values as (built & K_degree & K_gap).
    assert (expanded_gap : degree E K = 0 \/ o + sum leaves (firstn (gap_of (view (D c))) args) = g).
    { destruct root as [zero|position]; [left; congruence|right; now rewrite prefix]. }
    destruct (graft_piece_degree_gap E ys K (map rho Xs) (rho out) args (map rho ins) []
      (gap_of (view (D c))) g o built formed K_gap expanded_gap args_fit)
      as (H & inserted & H_piece & H_degree & H_fits).
    rewrite app_nil_r in inserted. rewrite inserted. cbn [fst].
    split; [exact H_piece|]. split; [|exact H_fits].
    change (degree E H = levels (D c) + sum (degree D) Gs).
    now rewrite H_degree, K_degree, degrees.
  - intros g o _ args [<-|[]]. repeat split; try constructor.
  - intros G Gs ins ins' X Xs head IH_head tail IH_tail g o [fits_head fits_tail] args chosen.
    change (In args (flat_map (fun K => map (cons K) (image_arguments v Gs)) (image v G))) in chosen.
    apply in_flat_map in chosen as (K & in_head & options).
    apply in_map_iff in options as (Ks & <- & in_tail).
    pose proof (IH_head g o fits_head) as head_images.
    apply Forall_forall with (x := K) in head_images; [|exact in_head].
    destruct head_images as (built & deg & K_fits).
    destruct (IH_tail g (o + leaves G) fits_tail Ks in_tail) as (rebuilt & degs & Ks_fit & prefix).
    assert (same_leaves : leaves K = leaves G).
    { rewrite (proj1 (piece_leaf_count E ys) _ _ _ built), (proj1 (piece_leaf_count D xs) _ _ _ head).
      apply length_map. }
    split; [rewrite map_app; now constructor|].
    split.
    + change (degree E K + sum (degree E) Ks = degree D G + sum (degree D) Gs).
      now rewrite deg, degs.
    + split; [cbn [forest_stands]; now rewrite same_leaves|].
      intros [|i]; [reflexivity|].
      change (leaves K + sum leaves (firstn i Ks) = leaves G + sum leaves (firstn i Gs)).
      now rewrite same_leaves, prefix.
Qed.

Theorem image_generator_formed g o ins out G :
  piece D xs G ins out -> stands D g o G ->
  Forall (fun H => piece E ys H (map rho ins) (rho out) /\ degree E H = degree D G /\
    stands E g o H) (image v G).
Proof. exact (fun formed => proj1 image_pieces G ins out formed g o). Qed.

Theorem image_chain_formed g o ins out n z :
  Forall (fun G => piece D xs G ins out /\ degree D G = n /\ stands D g o G) z ->
  Forall (fun G => piece E ys G (map rho ins) (rho out) /\ degree E G = n /\ stands E g o G)
    (flat_map (image v) z).
Proof.
  induction 1 as [|G z (formed & degree_G & fits) _ IH]; cbn [flat_map]; [constructor|].
  apply Forall_app. split; [|exact IH]. rewrite <- degree_G.
  now apply image_generator_formed.
Qed.
End Image.
