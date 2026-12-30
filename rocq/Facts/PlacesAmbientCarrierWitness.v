(* The projection of a carrier in a slice is its own companion field. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientSyntax SourceMap.

Local Lemma el_total_is_not_carrier es i F j :
  el_of es i = Some F -> fam_total F = var j -> is_carrier es j = false.
Proof.
  unfold el_of, locate.
  destruct (locate_ [] es i) as [(((later, e), rs), p)|] eqn:located; [|discriminate].
  destruct (locate_decomposition _ _ _ _ _ _ _ located) as (layout & part & width).
  destruct later as [|d later]; [discriminate|].
  destruct d as [|B|v s| | | | | | | |]; try discriminate.
  - destruct later as [|d later]; [discriminate|].
    destruct d as [| |v s| | | | | | | |]; try discriminate.
    destruct e; try discriminate.
    intros [= <-] total_is_var.
    cbn [total entry_size] in width, part. unfold fib_size in width.
    change (var (7 + (i - 1 - 8)) = var j) in total_is_var.
    injection total_is_var as index.
    assert (position : j = total entry_size (rev later) + 7).
    { rewrite reversed_entry_width. lia. }
    cbn [rev] in layout. rewrite <- !app_assoc in layout. cbn [app] in layout.
    rewrite <- layout, position. unfold is_carrier, locate.
    rewrite locate_after_prefix; [reflexivity|change (7 < 8); lia].
  - destruct e; try discriminate.
    intros [= <-] total_is_var.
    cbn [total entry_size] in width, part. unfold fib_size in width.
    change (var (7 + (i - 8)) = var j) in total_is_var.
    injection total_is_var as index.
    assert (position : j = total entry_size (rev later) + 7).
    { rewrite reversed_entry_width. lia. }
    cbn [rev] in layout. rewrite <- app_assoc in layout. cbn [app] in layout.
    rewrite <- layout, position. unfold is_carrier, locate.
    rewrite locate_after_prefix; [reflexivity|change (7 < 8); lia].
Qed.

Theorem carrier_projection_lookup hid Z vis i q :
  is_carrier vis i = true ->
  lies_over hid Z vis (var i) q ->
  exists j A, i = S j /\ q = var j /\ nth_error (sg_ctx vis) j = Some A /\
    wk_ty (S j) A = maps [var (S j)] (core_at vis Z).
Proof.
  intros carrier valid. remember (var i) as S_ eqn:source in valid.
  destruct valid as
    [hid Z vis
    |hid Z vis S_ q core fixed_source fixed_q
    |hid Z vis j A found declared declaration
    |hid Z vis j F q family nested
    |hid Z vis E p origin
    |hid Z vis flip S k q nested
    |hid Z vis P _ _ _
    |hid Z vis flip g N X P n x q nested side
    |hid Z vis flip N X F x M G r q nested fixed].
  - discriminate source.
  - exfalso. rewrite source in fixed_source.
    destruct fixed_source as [[j| | | | | | | | |] lifted]; try discriminate.
    change (var (total entry_size (vis ++ hid) + j) = var i) in lifted.
    injection lifted as index. apply is_carrier_inside in carrier.
    rewrite total_entry_size_app in index. lia.
  - exists j, A. now repeat split; try congruence.
  - exfalso. assert (total_is_var : fam_total F = var i) by congruence.
    now rewrite (el_total_is_not_carrier _ _ _ _ family total_is_var) in carrier.
  - exfalso. destruct E as [n| | | | | | | | |]; try discriminate.
    first [change (var (total entry_size vis + n) = var i) in source
          |change (var i = var (total entry_size vis + n)) in source].
    assert (index : i = total entry_size vis + n) by congruence.
    apply is_carrier_inside in carrier. lia.
  - now destruct flip.
  - discriminate source.
  - discriminate source.
  - discriminate source.
Qed.

Theorem carrier_projection_is_companion hid Z vis i q :
  is_carrier vis i = true ->
  lies_over hid Z vis (var i) q ->
  exists j, and (i = S j) (q = var j).
Proof.
  intros carrier over.
  destruct (carrier_projection_lookup _ _ _ _ _ carrier over) as (j & A & index & projection & _).
  now exists j.
Qed.
