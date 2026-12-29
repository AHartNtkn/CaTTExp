(* The two presentations of an ordinary comma record the same ordered
   pair of legs and their actual maps. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientCommaShape PlacesAmbientFamilies PlacesAmbientSyntax
  SliceProjectionSteps SourceSubstitution StructureSourceWeakening Substitution.

Local Definition last_map t := match t with coh _ _ (p :: _) => p | _ => var 0 end.

Local Lemma last_map_thenm X Y Z p q : last_map (thenm X Y Z p q) = q.
Proof. reflexivity. Qed.

Local Definition ordered_comma_data Q :=
  match entries Q with
  | field (cell To g (maps [_] C) p q) _ ::
    field (maps [_] Y) _ :: field (maps [_] X) _ :: carrier :: [] =>
    Some (g, unwk 1 X, unwk 2 Y, unwk 3 C, unwk 3 (last_map p), unwk 3 (last_map q))
  | _ => None
  end.

Local Lemma ordered_comma_data_true g N X C n x :
  ordered_comma_data (comma_ob_sg true g N X C n x) = Some (g, X, N, C, x, n).
Proof.
  change (Some (g, unwk 1 (wk 1 X), unwk 2 (wk 2 N), unwk 3 (wk 3 C),
    unwk 3 (last_map (thenm (var 2) (wk 3 X) (wk 3 C) (var 1) (wk 3 x))),
    unwk 3 (last_map (thenm (var 2) (wk 3 N) (wk 3 C) (var 0) (wk 3 n)))) = Some (g, X, N, C, x, n)).
  now rewrite !last_map_thenm, !unwk_wk.
Qed.

Lemma comma_ob_sg_swap flip g N X C n x :
  comma_ob_sg (negb flip) g X N C x n = comma_ob_sg flip g N X C n x.
Proof. now destruct flip. Qed.

Lemma comma_ob_sg_same_orientation flip g g' N N' X X' C C' n n' x x' :
  comma_ob_sg flip g N X C n x = comma_ob_sg flip g' N' X' C' n' x' ->
  g = g' /\ N = N' /\ X = X' /\ C = C' /\ n = n' /\ x = x'.
Proof.
  intro same. apply (f_equal ordered_comma_data) in same.
  destruct flip.
  - rewrite !ordered_comma_data_true in same. now injection same as -> -> -> -> -> ->.
  - rewrite <- !(comma_ob_sg_swap false) in same.
    change (ordered_comma_data (comma_ob_sg true g X N C x n) =
      ordered_comma_data (comma_ob_sg true g' X' N' C' x' n')) in same.
    rewrite !ordered_comma_data_true in same. now injection same as -> -> -> -> -> ->.
Qed.

Lemma comma_ob_sg_orientations flip flip' g g' N N' X X' C C' n n' x x' :
  comma_ob_sg flip g N X C n x = comma_ob_sg flip' g' N' X' C' n' x' ->
  (flip' = flip /\ g = g' /\ N = N' /\ X = X' /\ C = C' /\ n = n' /\ x = x') \/
  (flip' = negb flip /\ g = g' /\ N = X' /\ X = N' /\ C = C' /\ n = x' /\ x = n').
Proof.
  intro same. destruct (Bool.bool_dec flip' flip) as [->|different].
  - left. split; [reflexivity|]. now apply comma_ob_sg_same_orientation in same.
  - assert (opposite : flip' = negb flip) by (destruct flip, flip'; cbn; congruence).
    right. subst flip'. split; [reflexivity|].
    rewrite comma_ob_sg_swap in same. now apply comma_ob_sg_same_orientation in same.
Qed.

Local Lemma sub_over_ctx_unchanged k f t :
  (forall j, k <= j -> f j = var j) -> over_ctx k t -> sub f t = t.
Proof.
  intros preserved [u <-]. rewrite wk_as_sub.
  apply sub_tm_comp. intro j. apply preserved. lia.
Qed.

Lemma ordinary_carrier_comma_not_over_ctx k flip g i N C n x :
  i < k -> ~ over_ctx k (gen (comma_ob_sg flip g N (var i) C n x) 0).
Proof.
  intros bound weakened.
  set (away := fun j => if j <? k then var k else var j).
  assert (preserved : forall j, k <= j -> away j = var j).
  { intros j above. unfold away. apply Nat.ltb_ge in above. now rewrite above. }
  pose proof (sub_over_ctx_unchanged _ _ _ preserved weakened) as same.
  rewrite comma_gen_substitution in same.
  pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => Sg First [] end) same) as signatures.
  change (comma_ob_sg flip g (sub away N) (sub away (var i)) (sub away C) (sub away n) (sub away x) =
    comma_ob_sg flip g N (var i) C n x) in signatures.
  destruct (comma_ob_sg_same_orientation _ _ _ _ _ _ _ _ _ _ _ _ _ signatures)
    as (_ & _ & dependent & _).
  change (away i = var i) in dependent. unfold away in dependent.
  assert (inside : (i <? k) = true) by now apply Nat.ltb_lt.
  rewrite inside in dependent. injection dependent. lia.
Qed.

Theorem ordinary_carrier_comma_projection_origin hid Z vis flip g i N C n x q :
  i < total entry_size vis ->
  lies_over hid Z vis (gen (comma_ob_sg flip g N (var i) C n x) 0) q ->
  let P := comma_ob_sg flip g N (var i) C n x in
  let B := core_at vis Z in
  (exists p, lies_over hid Z vis (var i) p /\
    ((fixed_in vis hid N /\ fixed_in vis hid C /\ fixed_in vis hid n) \/
      (C = B /\ x = p /\ lies_over hid Z vis N n)) /\
    q = thenm (gen P 0) (var i) B (gen P (comma_leg flip)) p) \/
  (C = B /\ lies_over hid Z vis N n /\ lies_over hid Z vis (var i) x /\
    q = thenm (gen P 0) N B (gen P (comma_leg (negb flip))) n).
Proof.
  intros inside projection P B. unfold P, B.
  remember (gen (comma_ob_sg flip g N (var i) C n x) 0) as S_ eqn:displayed in projection.
  destruct projection as
    [hid Z vis
    |hid Z vis j A found declaration field
    |hid Z vis j F p family nested
    |hid Z vis w term base
    |hid Z vis disk_flip S k p nested
    |hid Z vis Q over slice
    |hid Z vis flip' g' N' X' C' n' x' p nested side
    |hid Z vis flip' N' X' F x' M G r p nested fixed].
  - unfold core_at in displayed. rewrite StructureSourceWeakening.core_weakening in displayed.
    pose proof (f_equal (fun t => match t with gen Q _ => length (entries Q) | _ => 0 end) displayed)
      as size. destruct flip; discriminate size.
  - discriminate displayed.
  - destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ family) as (v & s & a & -> & _).
    discriminate displayed.
  - exfalso. apply (ordinary_carrier_comma_not_over_ctx _ flip g i N C n x inside).
    now exists (val_total w).
  - destruct disk_flip, flip; discriminate displayed.
  - pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => Sg First [] end) displayed) as same.
    change (Q = comma_ob_sg flip g N (var i) C n x) in same. subst Q.
    exfalso. exact (ordinary_carrier_comma_not_sliced_structure hid Z vis flip g N i C n x inside over slice).
  - pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => Sg First [] end) displayed) as same.
    change (comma_ob_sg flip' g' N' X' C' n' x' = comma_ob_sg flip g N (var i) C n x) in same.
    symmetry in same. apply comma_ob_sg_orientations in same.
    destruct same as [(-> & <- & <- & <- & <- & <- & <-)|(-> & <- & <- & <- & <- & <- & <-)].
    + left. exists p. now repeat split; try assumption.
    + destruct side as [[fixed _]|(base & -> & carrier)].
      * exfalso. eapply PlacesAmbientCommaShape.protected_variable_not_fixed; [|exact fixed].
        rewrite total_entry_size_app. lia.
      * right. unfold S_. rewrite comma_ob_sg_swap. now repeat split.
  - destruct flip', flip; discriminate displayed.
Qed.

Local Lemma fixed_not_visible_variable vis hid bz i :
  i < total entry_size vis -> ~ fixed vis hid bz (var i).
Proof.
  intros inside valid. remember (var i) as X eqn:displayed in valid.
  destruct valid as [vis hid bz t ambient|vis hid bz w nonempty term|vis hid Z].
  - subst t. eapply (PlacesAmbientCommaShape.protected_variable_not_fixed vis hid i); [|exact ambient].
    rewrite total_entry_size_app. lia.
  - destruct (val_total w) as [j| | | | | | | | |]; try discriminate displayed.
    change (var (total entry_size vis + j) = var i) in displayed. injection displayed. lia.
  - discriminate displayed.
Qed.

Theorem ordinary_from_carrier_fixed_map vis hid bz es flip g i N C n x :
  is_carrier es i = true ->
  from_carrier vis hid bz es (gen (comma_ob_sg flip g N (var i) C n x) 0) ->
  fixed_map (es ++ vis) hid bz N C n.
Proof.
  intros carrier valid.
  remember (gen (comma_ob_sg flip g N (var i) C n x) 0) as X eqn:displayed in valid.
  destruct valid as
    [vis hid bz es j local
    |vis hid bz es j N' C' n' x' flip' g' local gap fixed_N fixed_C fixed_n
    |vis hid bz es j N' F x' M G flip' r local source fixed_N family_N family_M].
  - discriminate displayed.
  - pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => Sg First [] end) displayed) as same.
    change (comma_ob_sg flip' g' N' (var j) C' n' x' = comma_ob_sg flip g N (var i) C n x) in same.
    symmetry in same. apply comma_ob_sg_orientations in same.
    destruct same as [(_ & _ & -> & _ & -> & -> & _)|(_ & _ & _ & same & _)].
    + exact fixed_n.
    + subst N'. exfalso. eapply (fixed_not_visible_variable (es ++ vis) hid bz i); [|exact fixed_N].
      rewrite total_entry_size_app. pose proof (is_carrier_inside _ _ carrier). lia.
  - destruct flip', flip; discriminate displayed.
Qed.
