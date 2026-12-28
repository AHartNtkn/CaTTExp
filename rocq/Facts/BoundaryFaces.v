(* The two sources of a boundary summand are the node and its children. *)
From CaTTExp.Kernel Require Import Coherence.
Import ListNotations.

Lemma part_app D s a b : part D s (a ++ b) = part D s a ++ part D s b.
Proof. unfold part. apply flat_map_app. Qed.

Lemma part_cons D s a b : part D s (a :: b) = part D s [a] ++ part D s b.
Proof. now rewrite <- part_app. Qed.

Lemma view_dimension A : dim (view A) = levels A.
Proof.
  induction A as [|Xs Z|k h A IH t u]; [reflexivity|reflexivity|].
  unfold dim in *. cbn [view faces levels]. rewrite length_app. cbn [length]. lia.
Qed.

Definition node_face D c Gs sign F : Prop :=
  exists k a b tail,
    rev (faces (view (D c))) = (k, var a, var b) :: tail /\
    let q := Nat.odd (sum (degree D) (firstn (gap_of (view (D c))) Gs)) in
    (sign = q /\ F = GN b Gs) \/ (sign = negb q /\ F = GN a Gs).

Definition child_face D c Gs sign F : Prop :=
  exists pre G post s H,
    Gs = pre ++ G :: post /\ In (s, H) (boundary D G) /\ F = GN c (pre ++ H :: post) /\
    sign = xorb s
      (Nat.odd (if length pre <? gap_of (view (D c)) then sum (degree D) pre
                else sum (degree D) pre + dim (view (D c)))).

Lemma sum_degree_snoc D pre G :
  sum (degree D) (pre ++ [G]) = sum (degree D) pre + degree D G.
Proof.
  unfold sum. induction pre as [|P pre IH]; cbn [app fold_right]; lia.
Qed.

Lemma boundary_node D c Gs sign F :
  In (sign,F) (boundary D (GN c Gs)) <-> node_face D c Gs sign F \/ child_face D c Gs sign F.
Proof.
  cbn [boundary].
  set (h := gap_of (view (D c))).
  set (d := dim (view (D c))).
  lazymatch goal with
  | |- In _ (_ ++ ?walk 0 [] 0 Gs) <-> _ => set (go := walk)
  end.
  assert (walk_spec : forall remaining pre,
    In (sign,F) (go (length pre) pre (sum (degree D) pre) remaining) <->
    exists left G right s H, remaining = left ++ G :: right /\ In (s,H) (boundary D G) /\
      F = GN c ((pre ++ left) ++ H :: right) /\
      sign = xorb s
        (Nat.odd (if length (pre ++ left) <? h then sum (degree D) (pre ++ left)
                  else sum (degree D) (pre ++ left) + d))).
  { induction remaining as [|G remaining IH]; intro pre.
    - change (go (length pre) pre (sum (degree D) pre) []) with ([] : list (bool * gcell)).
      split; [contradiction|intros ([|X left] & P & right & s & H & impossible & _); discriminate].
    - change (go (length pre) pre (sum (degree D) pre) (G :: remaining)) with
        (map
          (fun '(b, G') => (xorb b (Nat.odd (if length pre <? h then sum (degree D) pre else sum (degree D) pre + d)),
                            GN c (pre ++ G' :: remaining))) (boundary D G)
          ++ go (S (length pre)) (pre ++ [G]) (sum (degree D) pre + degree D G) remaining).
      rewrite <- sum_degree_snoc.
      replace (S (length pre)) with (length (pre ++ [G])) by (rewrite length_app; cbn [length]; lia).
      rewrite in_app_iff, IH. split.
      + intros [head|tail].
        * apply in_map_iff in head as ((s,H) & same & face).
          injection same as <- <-.
          exists [], G, remaining, s, H. now rewrite app_nil_r.
        * destruct tail as (left & P & right & s & H & shape & face & output & parity).
          exists (G :: left), P, right, s, H.
          repeat rewrite <- app_assoc in output. repeat rewrite <- app_assoc in parity. cbn [app] in output, parity.
          split; [now rewrite shape|rewrite <- app_assoc; exact (conj face (conj output parity))].
      + intros ([|W left] & P & right & s & H & shape & face & output & parity).
        * cbn [app] in shape. injection shape as <- <-.
          rewrite app_nil_r in output, parity.
          left. apply in_map_iff. exists (s,H). now rewrite output, parity.
        * cbn [app] in shape. injection shape as <- shape.
          right. exists left, P, right, s, H.
          rewrite <- app_assoc with (l := pre) (m := [G]) (n := left).
          now split. }
  change (go 0 [] 0 Gs) with (go (@length gcell []) [] (sum (degree D) []) Gs).
  rewrite in_app_iff, walk_spec.
  assert (head_spec :
    In (sign,F) (match rev (faces (view (D c))) with
    | (_, var a, var b) :: _ =>
      let q := Nat.odd (sum (degree D) (firstn h Gs)) in [(q, GN b Gs); (negb q, GN a Gs)]
    | _ => [] end) <-> node_face D c Gs sign F).
  { unfold node_face. fold h.
    destruct (rev (faces (view (D c)))) as [|[[k a] b] tail].
    - split; [contradiction|intros (? & ? & ? & ? & impossible & _); discriminate].
    - destruct a, b; try solve [split; [contradiction|intros (? & ? & ? & ? & impossible & _); discriminate]].
      cbn [In]. split.
      + intros [same|[same|[]]]; injection same as <- <-;
          exists k, n, n0, tail; tauto.
      + intros (k' & a & b & rest & same & faces).
        injection same as <- <- <- <-.
        destruct faces as [[-> ->]|[-> ->]]; [now left|now right; left]. }
  now rewrite head_spec.
Qed.

Local Definition sign_count b (faces : list (bool * gcell)) : nat :=
  length (filter (fun p => eqb (fst p) b) faces).

Local Lemma sign_count_app b left right :
  sign_count b (left ++ right) = sign_count b left + sign_count b right.
Proof. unfold sign_count. now rewrite filter_app, length_app. Qed.

Local Lemma sign_count_map b q f faces :
  sign_count b (map (fun '(s, G) => (xorb s q, f G)) faces) =
    sign_count (xorb b q) faces.
Proof.
  unfold sign_count.
  induction faces as [|[s G] faces IH]; [reflexivity|].
  destruct b, q, s; cbn [map filter fst xorb eqb length] in *; now rewrite IH.
Qed.

Local Lemma boundary_sign_count D G :
  sign_count false (boundary D G) = sign_count true (boundary D G).
Proof.
  revert G. fix balanced 1. intros [X|c Gs]; cbn [boundary]; [reflexivity|].
  set (h := gap_of (view (D c))).
  set (d := dim (view (D c))).
  lazymatch goal with
  | |- sign_count _ (_ ++ ?walk 0 [] 0 Gs) = _ => set (go := walk)
  end.
  rewrite !sign_count_app. apply f_equal2.
  - destruct (rev (faces (view (D c)))) as [|[[k a] b] tail]; [reflexivity|].
    destruct a; try reflexivity. destruct b; try reflexivity.
    destruct (Nat.odd (sum (degree D) (firstn h Gs))); reflexivity.
  - assert (all : forall i pre p, sign_count false (go i pre p Gs) = sign_count true (go i pre p Gs)).
    { induction Gs as [|G Gs IH]; intros i pre p; [reflexivity|].
      set (q := Nat.odd (if i <? h then p else p + d)).
      change (go i pre p (G :: Gs)) with
        (map (fun '(b,H) => (xorb b q, GN c (pre ++ H :: Gs))) (boundary D G)
         ++ go (S i) (pre ++ [G]) (p + degree D G) Gs).
      rewrite !sign_count_app. apply f_equal2.
      - rewrite !sign_count_map. destruct q; [symmetry|]; apply balanced.
      - apply IH. }
    apply all.
Qed.

Lemma boundary_packet_balance D G :
  length (part D false [G]) = length (part D true [G]).
Proof.
  cbn [part flat_map]. rewrite !app_nil_r, !length_map.
  apply boundary_sign_count.
Qed.
