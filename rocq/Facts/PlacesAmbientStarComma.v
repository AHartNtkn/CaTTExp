(* A star comma over a local carrier must project along that carrier leg. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientCommaShape PlacesAmbientFamilies PlacesAmbientOrdinaryComma
  PlacesAmbientSyntax SliceProjectionSteps SourceSubstitution StructureSourceWeakening.

Local Definition star_comma_legs Q :=
  match entries Q with
  | star_cell _ _ _ _ _ :: field (maps [_] Y) _ :: field (maps [_] X) _ :: carrier :: [] =>
    Some (unwk 1 X, unwk 2 Y)
  | _ => None
  end.

Local Lemma star_comma_legs_shape flip N X F x M G r :
  star_comma_legs (star_comma_sg flip N X F x M G r) = if flip then Some (X, N) else Some (N, X).
Proof.
  destruct flip.
  - change (Some (unwk 1 (wk 1 X), unwk 2 (wk 2 N)) = Some (X, N)). now rewrite !unwk_wk.
  - change (Some (unwk 1 (wk 1 N), unwk 2 (wk 2 X)) = Some (N, X)). now rewrite !unwk_wk.
Qed.

Local Lemma star_carrier_comma_not_over_ctx k flip i N F x M G r :
  i < k -> ~ over_ctx k (gen (star_comma_sg flip N (var i) F x M G r) 0).
Proof.
  intros bound weakened.
  set (away := fun j => if j <? k then var k else var j).
  assert (preserved : forall j, k <= j -> away j = var j).
  { intros j above. unfold away. apply Nat.ltb_ge in above. now rewrite above. }
  pose proof (PlacesAmbientOrdinaryComma.sub_over_ctx_unchanged _ _ _ preserved weakened) as same.
  rewrite star_comma_gen_substitution in same.
  pose proof (f_equal (fun t => match t with gen Q _ => star_comma_legs Q | _ => None end) same) as legs.
  cbn beta iota in legs. rewrite !star_comma_legs_shape in legs.
  change ((if flip then Some (away i, sub away N) else Some (sub away N, away i)) =
    (if flip then Some (var i, N) else Some (N, var i))) in legs.
  assert (inside : (i <? k) = true) by now apply Nat.ltb_lt.
  destruct flip; unfold away in legs; rewrite inside in legs; injection legs; lia.
Qed.

Theorem star_carrier_comma_projection_origin hid Z vis flip i N F x M G r q :
  i < total entry_size vis ->
  lies_over hid Z vis (gen (star_comma_sg flip N (var i) F x M G r) 0) q ->
  let P := star_comma_sg flip N (var i) F x M G r in
  exists p, lies_over hid Z vis (var i) p /\ fixed_in vis hid N /\
    q = thenm (gen P 0) (var i) (core_at vis Z) (gen P (comma_leg flip)) p.
Proof.
  intros inside projection P. unfold P.
  remember (gen (star_comma_sg flip N (var i) F x M G r) 0) as S_ eqn:displayed in projection.
  destruct projection as
    [hid Z vis
    |hid Z vis j A found declaration field
    |hid Z vis j H p family nested
    |hid Z vis w term base
    |hid Z vis disk_flip S k p nested
    |hid Z vis Q over slice
    |hid Z vis flip' g' N' X' C' n' x' p nested side
    |hid Z vis flip' N' X' F' x' M' G' r' p nested fixed].
  - unfold core_at in displayed. rewrite StructureSourceWeakening.core_weakening in displayed.
    pose proof (f_equal (fun t => match t with gen Q _ => length (entries Q) | _ => 0 end) displayed)
      as size. destruct flip; discriminate size.
  - discriminate displayed.
  - destruct (PlacesAmbientFamilies.protected_el_parts _ _ _ family) as (v & s & a & -> & _).
    discriminate displayed.
  - exfalso. apply (star_carrier_comma_not_over_ctx _ flip i N F x M G r inside).
    now exists (val_total w).
  - destruct disk_flip, flip; discriminate displayed.
  - pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => Sg First [] end) displayed) as same.
    change (Q = star_comma_sg flip N (var i) F x M G r) in same. subst Q.
    exfalso. exact (star_carrier_comma_not_sliced_structure hid Z vis flip N i F x M G r inside over slice).
  - destruct flip', flip; discriminate displayed.
  - pose proof (f_equal (fun t => match t with gen Q _ => star_comma_legs Q | _ => None end) displayed) as legs.
    change (star_comma_legs (star_comma_sg flip' N' X' F' x' M' G' r') =
      star_comma_legs (star_comma_sg flip N (var i) F x M G r)) in legs.
    rewrite !star_comma_legs_shape in legs.
    apply (f_equal (fun t => match t with gen Q _ => Q | _ => Sg First [] end)) in displayed.
    cbn beta iota in displayed.
    destruct flip', flip; injection legs as first second; subst N' X'.
    + exists p. repeat split; try assumption. now rewrite displayed.
    + exfalso. eapply (PlacesAmbientCommaShape.protected_variable_not_fixed vis hid i); [|exact fixed].
      rewrite total_entry_size_app. lia.
    + exfalso. eapply (PlacesAmbientCommaShape.protected_variable_not_fixed vis hid i); [|exact fixed].
      rewrite total_entry_size_app. lia.
    + exists p. repeat split; try assumption. now rewrite displayed.
Qed.
