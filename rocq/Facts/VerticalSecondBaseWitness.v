(* The dependent base witness uses the first declaration's posted comparison. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import DirectedInverseProofTransport EqualityPathTransport
  GroupoidEvaluation Presupposition ResultTypeFormation UnaryArrowTransport UnaryPostWhiskSyntax
  UnaryPostWhiskTemplate UnaryPostedInverseArrow VerticalCellPullback VerticalGroupoidDatum
  VerticalNativeInversePair.
Import ListNotations.

Local Definition vertical_endpoint g X B p (first : bool) :=
  let W := vertical_cell_pullback g 0 X B p in let U := cell_object g 1 X in
  let q := vertical_cell_projection g 0 X B p in
  let pair := ends g 1 X 0 in
  thenm W U X q (if first then fst pair else snd pair).

Local Definition posted_inverse_term g X B p e :=
  let W := vertical_cell_pullback g 0 X B p in
  let H := Hom (Some ([W],X)) g [] in
  term (postc (Cel (with_face H Eq (vertical_endpoint g X B p true) (vertical_endpoint g X B p false)) e) B p).

Local Definition vertical_posted_first_agreement_type g X B p e f :=
  let W := vertical_cell_pullback g 0 X B p in
  let a := thenm W X B (vertical_endpoint g X B p true) p in
  let b := thenm W X B (vertical_endpoint g X B p false) p in
  cell Eq g (cell Eq g (maps [W] B) a b) (posted_inverse_term g X B p e) f.

Definition vertical_second_base_witness g X B p e f r o :=
  let W := vertical_cell_pullback g 0 X B p in
  let a := vertical_endpoint g X B p true in let b := vertical_endpoint g X B p false in
  let A := thenm W X B a p in let D := thenm W X B b p in
  let T := unary_arrow g W B A D in
  let H := Hom (Some ([W],X)) g [] in let J := Hom (Some ([W],B)) g [] in
  let z := term (vertical_native_post g X B p) in
  let e' := posted_inverse_term g X B p e in
  let left := term (postc (Cel (with_face H To a b) (arrow_of H a b e)) B p) in
  let center := arrow_of J A D e' in
  let a0 := unary_posted_inverse_arrow g W X B a b e p in
  let a1 := directed_inverse_proof_transport false g (maps [W] B) A D z f e' o r in
  equality_path_rebase true g T left center z a0 a1.

Lemma vertical_comparison_type g Y C s e :
  g <= 1 ->
  let V := vertical_cell_pullback g 0 Y C s in
  let v := vertical_cell_projection g 0 Y C s in
  snd (vertical_groupoid_datum g 0 Y C s) e = cell Eq g
    (unary_arrow g V Y
      (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
      (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0))))
    (arrow_of (Hom (Some ([V],Y)) g [])
      (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
      (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0))) e)
    (term (vertical_pullback_cell g 0 Y C s)).
Proof.
  intros gap V v.
  unfold vertical_groupoid_datum,restricted_groupoid_datum. cbn [snd].
  change (restricted_evaluation g 0 Y (vertical_cell_pullback g 0 Y C s)
    (vertical_cell_projection g 0 Y C s)) with (vertical_pullback_cell g 0 Y C s).
  pose proof (VerticalNativeInversePair.restricted_rank1_shape g Y V v gap) as raw.
  cbv zeta in raw.
  change (vertical_pullback_cell g 0 Y C s =
    Cel (view (cell To g (maps [V] Y)
      (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
      (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0)))))
      (term (vertical_pullback_cell g 0 Y C s))) in raw.
  rewrite raw at 1.
  exact (Logic.proj2 (directed_cell_inverse_shape g (maps [V] Y)
    (thenm V (cell_object g 1 Y) Y v (fst (ends g 1 Y 0)))
    (thenm V (cell_object g 1 Y) Y v (snd (ends g 1 Y 0)))
    (term (vertical_pullback_cell g 0 Y C s))) e).
Qed.

Local Lemma vertical_second_post_shape g X B p e :
  g <= 1 ->
  let W := vertical_cell_pullback g 0 X B p in
  let a := vertical_endpoint g X B p true in let b := vertical_endpoint g X B p false in
  let H := Hom (Some ([W],X)) g [] in let J := Hom (Some ([W],B)) g [] in
  let A := thenm W X B a p in let D := thenm W X B b p in
  ty_of (unary_post_result_hom B p (view (snd (vertical_groupoid_datum g 0 X B p) e))) =
  cell Eq g (unary_arrow g W B A D)
    (term (postc (Cel (with_face H To a b) (arrow_of H a b e)) B p))
    (term (vertical_native_post g X B p)).
Proof.
  intros gap W a b H J A D.
  rewrite (vertical_comparison_type g X B p e gap).
  pose proof (VerticalNativeInversePair.restricted_rank1_shape g X W
    (vertical_cell_projection g 0 X B p) gap) as source.
  cbv zeta in source.
  change (restricted_evaluation g 0 X W (vertical_cell_projection g 0 X B p) =
    Cel (view (cell To g (maps [W] X) a b))
      (term (restricted_evaluation g 0 X W (vertical_cell_projection g 0 X B p)))) in source.
  change (restricted_evaluation g 0 X W (vertical_cell_projection g 0 X B p))
    with (vertical_pullback_cell g 0 X B p) in source.
  change (ty_of (unary_post_result_hom B p
    (with_face (with_face H To a b) Eq (arrow_of H a b e) (term (vertical_pullback_cell g 0 X B p)))) =
    cell Eq g (unary_arrow g W B A D)
      (term (postc (Cel (with_face H To a b) (arrow_of H a b e)) B p))
      (term (vertical_native_post g X B p))).
  rewrite unary_post_result_type_snoc.
  unfold vertical_native_post. rewrite source at 2.
  destruct g as [|[|g]]; [reflexivity|reflexivity|lia].
Qed.

Theorem vertical_second_base_witness_typed Sigma Gamma g X B p e f r o :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma e (fst (vertical_groupoid_datum g 0 X B p))) ->
  derivable Sigma (j_tm Gamma f (inverse1 g (vertical_native_post g X B p))) ->
  derivable Sigma (j_tm Gamma r (inverse2 g (vertical_native_post g X B p) f)) ->
  derivable Sigma (j_tm Gamma o (vertical_posted_first_agreement_type g X B p e f)) ->
  let A := snd (vertical_groupoid_datum g 0 X B p) e in
  derivable Sigma (j_tm Gamma (vertical_second_base_witness g X B p e f r o)
    (ty_of (unary_post_result_hom B p (view A)))).
Proof.
  intros checked gap Xt Bt pt et ft rt ot base.
  set (W := vertical_cell_pullback g 0 X B p).
  set (a := vertical_endpoint g X B p true). set (b := vertical_endpoint g X B p false).
  set (A := thenm W X B a p). set (D := thenm W X B b p).
  set (T := unary_arrow g W B A D).
  set (c := vertical_native_post g X B p). set (z := term c).
  set (e' := posted_inverse_term g X B p e).
  set (H := Hom (Some ([W],X)) g []). set (J := Hom (Some ([W],B)) g []).
  set (left := term (postc (Cel (with_face H To a b) (arrow_of H a b e)) B p)).
  set (center := arrow_of J A D e').
  pose proof (vertical_cell_pullback_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as Wt.
  destruct (vertical_pullback_cell_typed Sigma Gamma g 0 X B p checked gap Xt Bt pt) as [formed _].
  pose proof (VerticalNativeInversePair.restricted_rank1_shape g X W
    (vertical_cell_projection g 0 X B p) gap) as source.
  cbv zeta in source.
  change (restricted_evaluation g 0 X W (vertical_cell_projection g 0 X B p) =
    Cel (view (cell To g (maps [W] X) a b))
      (term (restricted_evaluation g 0 X W (vertical_cell_projection g 0 X B p)))) in source.
  change (restricted_evaluation g 0 X W (vertical_cell_projection g 0 X B p)) with
    (vertical_pullback_cell g 0 X B p) in source.
  rewrite source in formed.
  change (derivable Sigma (j_ty Gamma (unary_arrow g W X a b))) in formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [at' bt'].
  change (fst (vertical_groupoid_datum g 0 X B p)) with (inverse1 g (vertical_pullback_cell g 0 X B p)) in et.
  rewrite source in et.
  change (derivable Sigma (j_tm Gamma e (cell Eq g (maps [W] X) a b))) in et.
  pose proof (unary_posted_inverse_arrow_typed Sigma Gamma g W X B a b e p gap Wt Xt Bt at' bt' et pt) as first.
  change (derivable Sigma (j_tm Gamma (unary_posted_inverse_arrow g W X B a b e p)
    (cell Eq g T left center))) in first.
  pose proof (VerticalNativeInversePair.vertical_native_post_shape g X B p gap) as native.
  cbv zeta in native. fold c z a b A D T in native.
  pose proof (VerticalNativeInversePair.vertical_native_post_typed Sigma Gamma g X B p checked gap Xt Bt pt) as zt.
  cbv zeta in zt. fold c z a b A D T in zt.
  set (K := DirectedInverseProofTransport.inv_cell g (maps [W] B) A D z).
  assert (raw_native : c = K) by exact native.
  destruct (directed_cell_inverse_shape g (maps [W] B) A D z) as [sh1 sh2].
  fold K in sh1,sh2.
  assert (K_inv : inverse1 g K = cell Eq g (maps [W] B) A D).
  { exact sh1. }
  assert (K_cmp : forall x, inverse2 g K x = cell Eq g T (arrow_of J A D x) z).
  { intro x. exact (sh2 x). }
  unfold vertical_posted_first_agreement_type in ot. cbv zeta in ot. fold W a b A D e' in ot.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked ot)))
    as [e'_t _].
  fold c in ft,rt.
  rewrite raw_native in ft,rt. rewrite <- K_inv in ot,e'_t.
  pose proof (directed_inverse_proof_transport_typed Sigma Gamma false g (maps [W] B) A D z
    f e' o r checked ltac:(discriminate) zt ft e'_t ot rt) as second.
  cbv zeta in second. fold K in second. rewrite K_cmp in second. fold center in second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked first)) as mid.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ mid) as [left_t center_t].
  unfold base. rewrite vertical_second_post_shape by exact gap.
  unfold vertical_second_base_witness. cbv zeta. fold W a b A D T c z H J e' left center.
  assert (side : derivable Sigma (j_side (s_gap Eq g T))).
  { eapply derive; [apply r_side|constructor]. split; [discriminate|reflexivity]. }
  exact (equality_path_rebase_typed Sigma Gamma true g T left center z _ _
    checked (Logic.proj2 (term_presupposition _ _ _ _ checked zt)) side left_t center_t zt first second).
Qed.
