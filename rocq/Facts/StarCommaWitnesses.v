(* Exact checking and typed selection of projections through star commas. *)
From CaTTExp.Checker Require Import RecursiveSliceWitnesses.
From CaTTExp.Facts Require Import Equality PlaceChecks PlaceDecoders PlacesAmbientSyntax.
From CaTTExp.Facts Require Import Presupposition ProductProjectionTyping SliceWitnesses
  SourceMap SourceSubstitution Substitution TypedSliceProjectionSources.

Local Lemma undo_family_weakening n F :
  tr_fam (nat -> nat) (fun f i => var (f i)) up_ren (fun i => i - n) (wk_fam n F) = F.
Proof.
  transitivity (sub_fam var F).
  - unfold wk_fam, sub_fam.
    assert (cross :
      forall m (f g : nat -> nat) (h : nat -> tm),
      (forall i, var (g (f i)) = h i) ->
      forall i, var (up_ren m g (up_ren m f i)) = up_sub m h i).
    { intros m f g h compatible i. unfold up_ren, up_sub.
      destruct (i <? m) eqn:inside; [now rewrite inside|].
      assert (outside : (m + f (i - m) <? m) = false) by (apply Nat.ltb_ge; lia).
      rewrite outside.
      replace (m + f (i - m) - m) with (f (i - m)) by lia.
      now rewrite <- (compatible (i - m)). }
    pose proof (Substitution.traverse_comp
      (fun f i => var (f i)) (fun f i => var (f i)) (fun f i => f i)
      up_ren up_ren up_sub (fun f g h => forall i, var (g (f i)) = h i)
      (fun f g h compatible i => compatible i) cross)
      as (_ & _ & _ & _ & _ & _ & fusion & _).
    apply fusion. intro i. f_equal. lia.
  - destruct Substitution.traverse_identity as (_ & _ & _ & _ & _ & _ & identity & _).
    apply identity. intro i. reflexivity.
Qed.

Local Lemma star_comma_at_complete flip N X F x M G r u v :
  let P := star_comma_sg flip N X F x M G r in
  let a := pulled (var 2) (var u) (wk 3 N) (wk_fam 3 F) in
  let arrow := match x with
    | Some t => thenm (var 2) (wk 3 X) (wk 3 M) (var v) (wk 3 t)
    | None => var v
    end in
  let b := pulled (var 2) arrow (wk 3 M) (wk_fam 3 G) in
  star_comma_at P X r flip a b = Some (flip, N, F, x, M, G).
Proof.
  intros P a arrow b.
  assert (exact_arrow : (match arrow with coh _ _ (t :: _) => Some (unwk 3 t) | _ => None end) = x).
  { unfold arrow. destruct x as [t|]; [|reflexivity].
    change (Some (unwk 3 (wk 3 t)) = Some t). now rewrite unwk_wk. }
  unfold a, b, star_comma_at. cbn beta iota zeta.
  rewrite exact_arrow, !unwk_wk, !undo_family_weakening.
  now rewrite (Logic.proj2 (eqsg_eq _ _) eq_refl).
Qed.

Local Lemma displayed_star_comma_args_complete flip N X F x M G r :
  displayed_star_comma_args flip (star_comma_sg flip N X F x M G r) = Some (flip, N, X).
Proof.
  set (P := star_comma_sg flip N X F x M G r).
  destruct flip.
  - change (option_map (fun '(direction, N_, _, _, _, _) => (direction, N_, unwk 1 (wk 1 X)))
      (star_comma_at P (unwk 1 (wk 1 X)) r true
        (pulled (var 2) (var 0) (wk 3 N) (wk_fam 3 F))
        (pulled (var 2)
          (match x with Some t => thenm (var 2) (wk 3 X) (wk 3 M) (var 1) (wk 3 t) | None => var 1 end)
          (wk 3 M) (wk_fam 3 G))) = Some (true, N, X)).
    unfold P. now rewrite unwk_wk, (star_comma_at_complete true N X F x M G r 0 1).
  - change (option_map (fun '(direction, N_, _, _, _, _) => (direction, N_, unwk 2 (wk 2 X)))
      (star_comma_at P (unwk 2 (wk 2 X)) r false
        (pulled (var 2) (var 1) (wk 3 N) (wk_fam 3 F))
        (pulled (var 2)
          (match x with Some t => thenm (var 2) (wk 3 X) (wk 3 M) (var 0) (wk 3 t) | None => var 0 end)
          (wk 3 M) (wk_fam 3 G))) = Some (false, N, X)).
    unfold P. now rewrite unwk_wk, (star_comma_at_complete false N X F x M G r 1 0).
Qed.

Local Lemma displayed_star_comma_args_sound flip P direction N X :
  displayed_star_comma_args flip P = Some (direction, N, X) ->
  exists F x M G r, P = star_comma_sg direction N X F x M G r.
Proof.
  unfold displayed_star_comma_args.
  destruct (entries P) as [|e1 es]; [discriminate|].
  destruct e1 as [| | | | | | |k F G r bs| | |]; try discriminate.
  destruct k; try discriminate.
  destruct bs; try discriminate.
  destruct es as [|e2 es]; [discriminate|].
  destruct e2 as [| | |A s| | | | | | |]; try discriminate.
  destruct A as [|Ys second|]; try discriminate.
  destruct es as [|e3 es]; [discriminate|].
  destruct e3 as [| | |B t| | | | | | |]; try discriminate.
  destruct B as [|Xs first|]; try discriminate.
  destruct es as [|e4 es]; [discriminate|].
  destruct e4; try discriminate.
  destruct es; try discriminate.
  destruct flip; cbn [option_map];
    match goal with
    | |- context [star_comma_at ?P ?Y ?r ?flip ?U ?V] =>
        destruct (star_comma_at P Y r flip U V)
          as [[[[[[direction' N'] F'] x] M] G']|] eqn:decoded; [|discriminate]
    end;
    intros [= <- <- <-]; exists F', x, M, G', r;
    exact (PlaceDecoders.star_comma_at_sound _ _ _ _ _ _ _ decoded).
Qed.

Lemma displayed_star_comma_projection_sound source hid Z vis flip P demanded :
  projection_test_sound source ->
  displayed_star_comma_projection_b source hid Z vis flip P demanded = true ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  intros sound. unfold displayed_star_comma_projection_b.
  destruct (displayed_star_comma_args flip P) as [[[direction N] X]|] eqn:decoded; [|discriminate].
  destruct (hd_error (displayed_coherence_args demanded)) as [p|]; [|discriminate].
  rewrite !andb_true_iff. intros [[exact_demand source_ok] fixed].
  apply eqtm_eq in exact_demand. subst demanded.
  apply displayed_star_comma_args_sound in decoded as (F & x & M & G & r & ->).
  apply lies_star_comma; [now apply sound|now apply fixed_in_b_sound].
Qed.

Lemma displayed_star_comma_projection_complete source hid Z vis flip N X F x M G r p :
  let P := star_comma_sg flip N X F x M G r in
  source hid Z vis X p = true -> fixed_in vis hid N ->
  displayed_star_comma_projection_b source hid Z vis flip P
    (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p) = true.
Proof.
  intros P source_ok fixed. unfold displayed_star_comma_projection_b.
  assert (decoded : displayed_star_comma_args flip P = Some (flip, N, X))
    by apply displayed_star_comma_args_complete.
  rewrite decoded.
  change (eqtm (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p)
    (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg flip)) p) &&
    source hid Z vis X p && fixed_in_b vis hid N = true).
  rewrite (Logic.proj2 (eqtm_eq _ _) eq_refl), source_ok.
  now apply over_last_iff.
Qed.

Lemma slice_carrier_projection_sound hid Z vis i p :
  slice_carrier_projection Z vis i = Some p ->
  lies_over hid Z vis (var i) p.
Proof.
  intro accepted.
  assert (carrier : carrier_at vis i).
  { apply is_carrier_iff. destruct i as [|i]; [discriminate accepted|].
    destruct (is_carrier vis (S i)) eqn:located; [reflexivity|].
    cbn [slice_carrier_projection] in accepted. now rewrite located in accepted. }
  exact (Logic.proj1 (slice_carrier_projection_iff hid Z vis i p carrier) accepted).
Qed.

Lemma star_carrier_projection_sound hid Z vis flip P demanded :
  star_carrier_projection hid Z vis flip P = Some demanded ->
  lies_over hid Z vis (gen P 0) demanded.
Proof.
  unfold star_carrier_projection.
  destruct (displayed_star_comma_args flip P) as [[[direction N] X]|] eqn:decoded; [|discriminate].
  destruct X as [i| | | | | | | | |]; try discriminate.
  destruct (fixed_in_b vis hid N) eqn:fixed; [|discriminate].
  destruct (slice_carrier_projection Z vis i) as [p|] eqn:source; [|discriminate].
  intros [= <-]. apply displayed_star_comma_args_sound in decoded as (F & x & M & G & r & ->).
  apply lies_star_comma; [exact (slice_carrier_projection_sound hid Z vis i p source)|now apply fixed_in_b_sound].
Qed.

Lemma star_carrier_projection_complete hid Z vis flip N i F x M G r q :
  let P := star_comma_sg flip N (var i) F x M G r in
  carrier_at vis i -> lies_over hid Z vis (gen P 0) q ->
  exists p, lies_over hid Z vis (var i) p /\
    star_carrier_projection hid Z vis flip P =
      Some (thenm (gen P 0) (var i) (core_at vis Z) (gen P (comma_leg flip)) p).
Proof.
  intros P carrier over.
  destruct (TypedSliceProjectionSources.star_carrier_comma_projection_origin hid Z vis flip i N F x M G r q
    (carrier_at_inside _ _ carrier) over) as (p & source & fixed).
  exists p. split; [exact source|].
  unfold star_carrier_projection.
  assert (decoded : displayed_star_comma_args flip P = Some (flip, N, var i))
    by apply displayed_star_comma_args_complete.
  apply over_last_iff in fixed.
  change (fixed_in_b vis hid N = true) in fixed.
  now rewrite decoded, fixed, (Logic.proj2 (slice_carrier_projection_iff hid Z vis i p carrier) source).
Qed.

Theorem recovered_star_carrier_projection_typed Σ Γ hid Z vis flip N i F x M G r q :
  let P := star_comma_sg flip N (var i) F x M G r in
  let C := core_at vis Z in
  carrier_at vis i ->
  lies_over hid Z vis (gen P 0) q ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) (gen P 0) star) ->
  derivable Σ (j_tm (sg_ctx vis ++ Γ) C star) ->
  exists demanded,
    star_carrier_projection hid Z vis flip P = Some demanded /\
    lies_over hid Z vis (gen P 0) demanded /\
    derivable Σ (j_tm (sg_ctx vis ++ Γ) demanded (maps [gen P 0] C)).
Proof.
  intros P C carrier raw object base.
  destruct (star_carrier_projection_complete hid Z vis flip N i F x M G r q carrier raw)
    as (p & projected & decoded).
  exists (thenm (gen P 0) (var i) C (gen P (comma_leg flip)) p).
  split; [exact decoded|]. split; [now apply (star_carrier_projection_sound hid Z vis flip P)|].
  pose proof (Presupposition.term_context _ _ _ _ object) as formed.
  apply ProductProjectionTyping.thenm_typed; [exact object| |exact base| |].
  - exact (TypedSliceProjectionSources.carrier_variable_typed _ _ _ _ carrier formed).
  - exact (TypedSliceProjectionSources.star_comma_carrier_leg_typed Σ (sg_ctx vis ++ Γ) flip N
      (var i) F x M G r object).
  - exact (TypedSliceProjectionSources.carrier_slice_projection_typed _ _ _ _ _ _ _ carrier projected formed).
Qed.
