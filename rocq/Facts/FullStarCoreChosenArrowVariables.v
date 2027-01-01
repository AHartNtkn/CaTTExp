(* Read the four slots introduced by the sliced chosen arrow (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering FullStarCoreBoundaries FullStarCoreChosenArrowTyping FullStarCoreFillerGenerators FullStarCoreProduct
  RelativeElAtCut RenamingSyntax SignatureOverCellPartsSubstitution SourceSubstitution PasteSubstitution StructurePairComparisonActions TypedRenaming.
Import ListNotations.

Local Lemma projected_arrow_variables Σ Γ d o a b :
  let Δ := eq_snd_over a b :: eq_fst a b :: o :: d :: Γ in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_tm Δ (var 3) (wk_ty 4 d)) /\
  derivable Σ (j_tm Δ (var 2) (wk_ty 3 o)) /\
  derivable Σ (j_tm Δ (var 1) (eq_fst (wk_pair 2 a) (wk_pair 2 b))) /\
  derivable Σ (j_tm Δ (var 0) (eq_snd (wk_pair 2 a) (wk_pair 2 b) (var 1))).
Proof.
  intros Δ frame. repeat split.
  - exact (variable_derivable Σ Δ 3 d frame eq_refl).
  - exact (variable_derivable Σ Δ 2 o frame eq_refl).
  - rewrite <- raised_first_comparison. exact (variable_derivable Σ Δ 1 (eq_fst a b) frame eq_refl).
  - rewrite <- second_pair_variable_type. exact (variable_derivable Σ Δ 0 (eq_snd_over a b) frame eq_refl).
Qed.

Lemma full_star_core_chosen_arrow_context_shape es i p C v s G chosen :
  proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) ->
  full_star_core_chosen_arrow es i = Some chosen ->
  let X := var i in let F := Fam v s G in
  let P := full_star_core_arrows C X p F in let H := gen P in
  let A := arrv Cocart s (H 0) X (H 2) (H 4) in
  let posted := followed A C p in
  let B := eqT (ty_of (hom_of posted)) (term posted) (full_star_core_arrow_over C X p s H) in
  let T := transport 1 (wk_fam 2 F) (view (wk_ty 2 A)) (var 1) in
  let '(w,c) := full_star_core_classifier_value H X F in
  let V := Pair (pT T) (pS T) (wk 2 w) (wk 2 c) in
  sg_ctx chosen = eq_snd_over T V :: eq_fst T V :: B :: A :: sg_ctx es.
Proof.
  intros projection lookup selected X F P H A posted B T.
  set (d := record es (field A [])).
  set (o := over (full_star_core_arrow_over C X p s H)).
  set (prefix := o :: d :: es).
  pose proof (FullStarCoreChosenArrowTyping.projection_lookup_after_prefix [d] es i p C projection) as p_shift.
  assert (prefix_shape : sg_ctx prefix = B :: A :: sg_ctx es).
  { exact (projected_field_context_after_over es A [shortest es (H 0)]
      (full_star_core_arrow_over C X p s H) p C p_shift). }
  assert (transported : cell_transport prefix = T).
  { unfold T, cell_transport.
    change (declared prefix) with (wk_ty 2 A,[shortest es (H 0)],1).
    cbv zeta. unfold target_fam. change (target_of (wk_ty 2 A)) with (2+i).
    exact (f_equal (fun o => transport 1
      (match o with Some F => F | None => no_fam end) (view (wk_ty 2 A)) (var 1))
      (el_of_shifted_present [o;d] es i F lookup)). }
  unfold full_star_core_chosen_arrow in selected. rewrite projection, lookup in selected.
  change ((let '(w,c) := full_star_core_classifier_value H X F in
    Some (over_cell (wk 2 w) (wk 2 c) []
      (hd None (map (shortest prefix) (inputs (view (pT (cell_transport prefix)))))) :: prefix)) =
    Some chosen) in selected.
  destruct (full_star_core_classifier_value H X F) as [w c].
  cbn beta iota zeta in selected |- *. injection selected as <-.
  cbn [sg_ctx part_ty entry_size seq rev map app].
  unfold cell_over. now rewrite transported, prefix_shape.
Qed.

Local Lemma raise_core_comma_pair v s G W X a b d :
  length G = fib_size ->
  wk_pair 2 (comma_pair (Fam v s (map (wk 2) G)) (wk 2 W) (wk 2 X) To (wk 2 a) (wk 2 b) d) =
  comma_pair (Fam v s (map (wk 4) G)) (wk 4 W) (wk 4 X) To (wk 4 a) (wk 4 b) (wk 2 d).
Proof.
  intro width.
  assert (parts : length (map (wk 2) G) = fib_size) by now rewrite length_map.
  rewrite weaken_pair_as_sub, SignatureOverCellPartsSubstitution.comma_pair_substitution by exact parts.
  assert (args : sub_args (fun i => var (2+i)) (map (wk 2) G) = map (wk 4) G).
  { unfold sub_args. rewrite map_map. apply map_ext. intro t. now rewrite <- wk_as_sub, wk_add. }
  now rewrite args, <- !wk_as_sub, !wk_add.
Qed.

Local Lemma raised_core_arrow_comparison s W X C p a b u q o :
  let posted := followed (arrv Cocart s W X a b) C p in
  let current := eqT (ty_of (hom_of posted)) (term posted)
    (based (hom_of posted) (wk 1 u) (wk 1 q) (wk 1 o)) in
  let W' := wk 4 W in let X' := wk 4 X in let C' := wk 4 C in let p' := wk 4 p in
  let a' := wk 4 a in let b' := wk 4 b in
  let A' := thenm W' X' C' a' p' in let B' := thenm W' X' C' b' p' in
  wk_ty 3 current =
  eqT (arrv Cocart s W' C' A' B')
    (post_lift_cell Cocart s W' X' C' a' b' (var 3) p')
    (core_unary_based s W' C' A' B' (wk 4 u) (wk 4 q) (wk 4 o)).
Proof.
  intros posted current W' X' C' p' a' b' A' B'.
  unfold current, posted.
  rewrite FullStarCoreBoundaries.unary_followed_hom.
  rewrite (FullStarCoreFillerGenerators.unary_followed_term s W X C p a b).
  set (A := thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 a) (wk 1 p)).
  set (B := thenm (wk 1 W) (wk 1 X) (wk 1 C) (wk 1 b) (wk 1 p)).
  assert (shape : ty_of (view (arrv Cocart s (wk 1 W) (wk 1 C) A B)) =
    arrv Cocart s (wk 1 W) (wk 1 C) A B) by (destruct s; reflexivity).
  rewrite shape.
  change (based (view (arrv Cocart s (wk 1 W) (wk 1 C) A B)) (wk 1 u) (wk 1 q) (wk 1 o)) with
    (core_unary_based s (wk 1 W) (wk 1 C) A B (wk 1 u) (wk 1 q) (wk 1 o)).
  unfold wk_ty, A, B.
  rewrite ren_ty_as_sub, FullStarCoreFillerGenerators.projected_core_comparison_substitution.
  cbv zeta. now rewrite <- !wk_as_sub, !wk_add.
Qed.

Theorem full_star_core_chosen_arrow_variables Σ Γ es i p C v s G chosen :
  proj_of es i = Some (p,C) -> el_of es i = Some (Fam v s G) -> length G = fib_size ->
  full_star_core_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx chosen ++ Γ in
  derivable Σ (j_ctx Δ) ->
  let X := var i in let X' := wk 4 X in let C' := wk 4 C in let p' := wk 4 p in
  let F := Fam v s G in let F' := Fam v s (map (wk 4) G) in
  let H := gen (full_star_core_arrows C' X' p' F') in
  let W := H 0 in let l := H 2 in let r := H 4 in
  let A := thenm W X' C' l p' in let B := thenm W X' C' r p' in
  let g := full_star_core_arrow s W C' A B (H 1) (H 3) (H 5) in
  derivable Σ (j_tm Δ (var 3) (arrv Cocart s W X' l r)) /\
  derivable Σ (j_tm Δ (var 2) (eqT (arrv Cocart s W C' A B)
    (post_lift_cell Cocart s W X' C' l r (var 3) p')
    (core_unary_based s W C' A B g (H 1) (H 3)))) /\
  (let '(a,b) := match v with Cart => (l,r) | Cocart => (r,l) end in
   let '(w,c) := full_star_core_classifier_value H X' F' in
   let T := comma_pair F' W X' To b a (var 3) in
   let V := Pair (pT T) (pS T) w c in
   derivable Σ (j_tm Δ (var 1) (eq_fst T V)) /\
   derivable Σ (j_tm Δ (var 0) (eq_snd T V (var 1)))).
Proof.
  intros projection family width selected Δ frame X X' C' p' F F' H W l r A B g.
  set (P := full_star_core_arrows C X p F).
  set (H0 := gen P).
  set (D := arrv Cocart s (H0 0) X (H0 2) (H0 4)).
  set (overD := followed D C p).
  set (E := eqT (ty_of (hom_of overD)) (term overD) (full_star_core_arrow_over C X p s H0)).
  set (F2 := Fam v s (map (wk 2) G)).
  set (T := transport 1 F2 (view (wk_ty 2 D)) (var 1)).
  pose proof (full_star_core_chosen_arrow_context_shape es i p C v s G chosen projection family selected) as shape.
  cbv zeta in shape. fold X F P H0 D overD E in shape.
  change (wk_fam 2 F) with F2 in shape. fold T in shape.
  pose proof (full_star_core_classifier_value_weaken 4 P X v s G width) as values.
  cbv zeta in values. fold F H0 in values.
  destruct (full_star_core_classifier_value H0 X F) as [w c] eqn:original.
  cbv beta iota zeta in shape, values.
  assert (H_shift : gen (wk_sg 4 P) = H).
  { unfold P, H, C', X', p', F'. rewrite full_star_core_classifier_weaken. reflexivity. }
  rewrite H_shift in values.
  change (wk_fam 4 F) with F' in values. fold X' in values.
  rewrite <- values.
  set (V := Pair (pT T) (pS T) (wk 2 w) (wk 2 c)) in *.
  assert (frame' : derivable Σ (j_ctx (eq_snd_over T V :: eq_fst T V :: E :: D :: sg_ctx es ++ Γ))).
  { unfold Δ in frame. now rewrite shape in frame. }
  destruct (projected_arrow_variables Σ (sg_ctx es ++ Γ) D E T V frame')
    as (d_type & core_type & delta_type & delta_eq_type).
  assert (D_shift : wk_ty 4 D = arrv Cocart s W X' l r).
  { unfold D, W, l, r. rewrite <- H_shift. destruct s; reflexivity. }
  rewrite D_shift in d_type.
  unfold Δ. rewrite shape. split; [exact d_type|].
  split.
  - set (a := H0 2). set (b := H0 4). set (Y := H0 0).
    set (u := full_star_core_arrow s Y C (thenm Y X C a p) (thenm Y X C b p) (H0 1) (H0 3) (H0 5)).
    assert (E_shape : E = eqT (ty_of (hom_of overD)) (term overD)
      (based (hom_of overD) (wk 1 u) (wk 1 (H0 1)) (wk 1 (H0 3)))) by reflexivity.
    unfold overD, D in E_shape. rewrite E_shape, raised_core_arrow_comparison in core_type.
    assert (u_shift : wk 4 u = g).
    { rewrite (wk_as_sub 4 u). unfold u.
      rewrite FullStarCoreFillerGenerators.core_arrow_substitution, !subst_thenm, <- !wk_as_sub.
      unfold g, A, B, W,l,r. rewrite <- H_shift. reflexivity. }
    rewrite u_shift in core_type.
    unfold A,B,W,l,r. rewrite <- H_shift.
    exact core_type.
  - set (typed := fun U =>
      let Z := Pair (pT U) (pS U) (wk 4 w) (wk 4 c) in
      derivable Σ (j_tm (eq_snd_over T V :: eq_fst T V :: E :: D :: sg_ctx es ++ Γ) (var 1) (eq_fst U Z)) /\
      derivable Σ (j_tm (eq_snd_over T V :: eq_fst T V :: E :: D :: sg_ctx es ++ Γ) (var 0) (eq_snd U Z (var 1)))).
    assert (V_shift : wk_pair 2 V = Pair (pT (wk_pair 2 T)) (pS (wk_pair 2 T)) (wk 4 w) (wk 4 c)).
    { unfold V, wk_pair. cbn [pT pS fst_ snd_]. now rewrite !wk_add. }
    rewrite V_shift in delta_type, delta_eq_type.
    assert (input : typed (wk_pair 2 T)) by exact (conj delta_type delta_eq_type).
    destruct v; cbv beta iota zeta.
    + assert (T_shape : T = comma_pair F2 (wk 2 (H0 0)) (wk 2 X) To (wk 2 (H0 2)) (wk 2 (H0 4)) (var 1)) by reflexivity.
      assert (T_shift : wk_pair 2 T = comma_pair F' W X' To l r (var 3)).
      { rewrite T_shape.
        transitivity (comma_pair F' (wk 4 (H0 0)) X' To (wk 4 (H0 2)) (wk 4 (H0 4)) (var 3)).
        - exact (raise_core_comma_pair Cocart s G (H0 0) X (H0 2) (H0 4) (var 1) width).
        - unfold W, l, r. now rewrite <- H_shift. }
      exact (eq_rect _ typed input _ T_shift).
    + assert (T_shape : T = comma_pair F2 (wk 2 (H0 0)) (wk 2 X) To (wk 2 (H0 4)) (wk 2 (H0 2)) (var 1)) by reflexivity.
      assert (T_shift : wk_pair 2 T = comma_pair F' W X' To r l (var 3)).
      { rewrite T_shape.
        transitivity (comma_pair F' (wk 4 (H0 0)) X' To (wk 4 (H0 4)) (wk 4 (H0 2)) (var 3)).
        - exact (raise_core_comma_pair Cart s G (H0 0) X (H0 4) (H0 2) (var 1) width).
        - unfold W, l, r. now rewrite <- H_shift. }
      exact (eq_rect _ typed input _ T_shift).
Qed.

Local Lemma core_chosen_arrow_prefix es i chosen :
  full_star_core_chosen_arrow es i = Some chosen ->
  exists prefix, chosen = prefix ++ es /\ total entry_size prefix = 4.
Proof.
  unfold full_star_core_chosen_arrow.
  destruct (proj_of es i) as [[p C]|]; [|discriminate].
  destruct (el_of es i) as [[v s G|u]|]; try discriminate.
  cbv zeta.
  lazymatch goal with
  | |- context [full_star_core_classifier_value ?H ?X ?F] =>
      destruct (full_star_core_classifier_value H X F)
  end.
  cbn beta iota. intro selected. injection selected as <-.
  lazymatch goal with
  | |- exists _, ?a :: ?o :: ?d :: es = _ /\ _ => exists [a;o;d]
  end.
  split; reflexivity.
Qed.
