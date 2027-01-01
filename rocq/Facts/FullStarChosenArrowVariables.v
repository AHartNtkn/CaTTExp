(* The three variables introduced by the chosen arrow and its annotation (Def 19, §8). *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import FullStar Judgments.
From CaTTExp.Facts Require Import FullStarValueSubstitution InverseResidualSubstitution MorphismContractionComputation RelativeElAtCut RenamingSyntax SourceSubstitution StructurePairInstantiation StructurePairSubstitution
  Substitution SignatureOverCellPartsSubstitution TypedRenaming.
Import ListNotations.

Local Lemma weaken_pair_as_sub n a :
  wk_pair n a = sub_pair (fun i => var (n+i)) a.
Proof.
  destruct a as [T S_ t s]. unfold wk_pair, sub_pair. cbn [pT pS fst_ snd_].
  unfold wk_ty, wk_in. rewrite !ren_ty_as_sub, !wk_as_sub. f_equal.
  apply sub_ty_ext. intro i. symmetry. apply up_sub_ren_as_sub.
Qed.

Local Lemma weaken_pair_twice a :
  wk_pair 1 (wk_pair 1 a) = wk_pair 2 a.
Proof.
  destruct a as [T S_ t s]. unfold wk_pair. cbn [pT pS fst_ snd_].
  rewrite wk_ty_plus, !wk_add. f_equal. unfold wk_in.
  apply ren_ty_ren. intros [|i]; cbn [up_ren]; reflexivity.
Qed.

Local Lemma second_pair_variable_type a b :
  wk_ty 1 (eq_snd_over a b) = eq_snd (wk_pair 2 a) (wk_pair 2 b) (var 1).
Proof.
  unfold wk_ty, eq_snd_over. rewrite ren_ty_as_sub, eq_snd_substitution.
  rewrite <- !weaken_pair_as_sub, !weaken_pair_twice. reflexivity.
Qed.

Local Lemma first_pair_variable_type a b :
  wk_ty 2 (eq_fst a b) = eq_fst (wk_pair 2 a) (wk_pair 2 b).
Proof. unfold wk_ty. now rewrite ren_ty_as_sub, eq_fst_substitution, <- !weaken_pair_as_sub. Qed.

Local Lemma chosen_arrow_variables Σ Γ d a b :
  let Δ := eq_snd_over a b :: eq_fst a b :: d :: Γ in
  derivable Σ (j_ctx Δ) ->
  derivable Σ (j_tm Δ (var 2) (wk_ty 3 d)) /\
  derivable Σ (j_tm Δ (var 1) (eq_fst (wk_pair 2 a) (wk_pair 2 b))) /\
  derivable Σ (j_tm Δ (var 0) (eq_snd (wk_pair 2 a) (wk_pair 2 b) (var 1))).
Proof.
  intros Δ frame. split.
  - exact (variable_derivable Σ Δ 2 d frame eq_refl).
  - split.
    + rewrite <- first_pair_variable_type. exact (variable_derivable Σ Δ 1 (eq_fst a b) frame eq_refl).
    + rewrite <- second_pair_variable_type. exact (variable_derivable Σ Δ 0 (eq_snd_over a b) frame eq_refl).
Qed.

Local Lemma sub_pair_empty p : sub_pair (at_ []) p = p.
Proof.
  assert (empty : forall i, at_ [] i = var i).
  { intro i. unfold at_. rewrite nth_overflow by (cbn; lia). now rewrite Nat.sub_0_r. }
  unfold sub_pair. destruct p as [A B l r]. cbn [pT pS fst_ snd_]. f_equal.
  - now apply sub_ty_identity.
  - apply sub_ty_identity. intros [|i]; [reflexivity|].
    change (up_sub 1 (at_ []) (1+i) = var (S i)). rewrite up_sub_shift, empty. reflexivity.
  - now apply sub_tm_identity.
  - now apply sub_tm_identity.
Qed.

Lemma instantiate_eq_snd_at_first z a b : ty_at (eq_snd_over a b) z = eq_snd a b z.
Proof.
  unfold ty_at.
  change (sub_ty (at_ (z :: [])) (eq_snd_over a b) = eq_snd a b z).
  now rewrite StructurePairInstantiation.instantiate_eq_snd_over, !sub_pair_empty.
Qed.

Lemma full_star_chosen_arrow_context_shape es i v s G chosen :
  el_of es i = Some (Fam v s G) ->
  full_star_chosen_arrow es i = Some chosen ->
  let X := var i in let F := Fam v s G in
  let C := full_star_arrows X F in let H := gen C in
  let A := cell To (gap_at s) (mapT (H 0) X) (H 1) (H 2) in
  let P := transport 1 (wk_fam 1 F) (view (wk_ty 1 A)) (var 0) in
  let '(w,c) := full_star_classifier_value (wk_sg 1 C) (wk 1 X) (wk_fam 1 F) in
  let V := Pair (pT P) (pS P) w c in
  sg_ctx chosen = [eq_snd_over P V;eq_fst P V;A] ++ sg_ctx es.
Proof.
  intros lookup entries X F C H A P.
  set (r := shortest es (H 0)).
  set (first := field A [r]).
  pose proof (el_of_shifted_present [first] es i F lookup) as shifted.
  change (el_of (first :: es) (1+i) = Some (wk_fam 1 F)) in shifted.
  assert (transported : cell_transport (first :: es) = P).
  { unfold P, cell_transport.
    change (declared (first :: es)) with (wk_ty 1 A, [r], 0).
    cbv zeta. unfold target_fam.
    change (target_of (wk_ty 1 A)) with (1+i).
    now rewrite shifted. }
  unfold full_star_chosen_arrow in entries. rewrite lookup in entries.
  cbv beta iota zeta delta [family_sign] in entries. fold X F C H in entries.
  change (record es (field A [])) with first in entries.
  destruct (full_star_classifier_value (wk_sg 1 C) (wk 1 X) (wk_fam 1 F)) as [w c].
  injection entries as <-.
  cbn [sg_ctx map rev seq entry_size app part_ty cell_over].
  change (field (cell To (gap_at s) (maps [H 0] X) (H 1) (H 2)) [shortest es (H 0)]) with first.
  now rewrite transported.
Qed.

Local Lemma wk_wk_arguments G :
  map (wk 2) (map (wk 1) G) = map (wk 3) G.
Proof. rewrite map_map. apply map_ext. intro t. apply wk_add. Qed.

Local Lemma wk_wk_family v s G :
  wk_fam 2 (Fam v s (map (wk 1) G)) = Fam v s (map (wk 3) G).
Proof. cbn [wk_fam tr_fam]. now rewrite wk_wk_arguments. Qed.

Local Lemma wk_wk_comma_pair v s G W X a b d :
  length G = fib_size ->
  wk_pair 2 (comma_pair (Fam v s (map (wk 1) G)) (wk 1 W) (wk 1 X) To (wk 1 a) (wk 1 b) d) =
  comma_pair (Fam v s (map (wk 3) G)) (wk 3 W) (wk 3 X) To (wk 3 a) (wk 3 b) (wk 2 d).
Proof.
  intro width.
  assert (parts : length (map (wk 1) G) = fib_size) by now rewrite length_map.
  rewrite weaken_pair_as_sub, SignatureOverCellPartsSubstitution.comma_pair_substitution by exact parts.
  assert (args : sub_args (fun i => var (2+i)) (map (wk 1) G) = map (wk 2) (map (wk 1) G)).
  { apply map_ext. intro t. symmetry. apply wk_as_sub. }
  now rewrite args, wk_wk_arguments, <- !wk_as_sub, !wk_add.
Qed.

Theorem full_star_chosen_arrow_variables Σ Γ es i v s G chosen :
  el_of es i = Some (Fam v s G) -> length G = fib_size ->
  full_star_chosen_arrow es i = Some chosen ->
  let Δ := sg_ctx chosen ++ Γ in derivable Σ (j_ctx Δ) ->
  let X := var i in let X' := wk 3 X in let F := Fam v s (map (wk 3) G) in
  let C := wk_sg 3 (full_star_arrows X (Fam v s G)) in let H := gen C in
  derivable Σ (j_tm Δ (var 2) (cell To (gap_at s) (mapT (H 0) X') (H 1) (H 2))) /\
  (let '(a,b) := match v with Cart => (H 1,H 2) | Cocart => (H 2,H 1) end in
   let '(g,c) := full_star_classifier_value C X' F in
   let P := comma_pair F (H 0) X' To b a (var 2) in
   let V := Pair (pT P) (pS P) g c in
   derivable Σ (j_tm Δ (var 1) (eq_fst P V)) /\
   derivable Σ (j_tm Δ (var 0) (eq_snd P V (var 1)))).
Proof.
  intros lookup width entries Δ frame X X' F C H.
  set (F0 := Fam v s G).
  set (C0 := full_star_arrows X F0).
  set (H0 := gen C0).
  set (A := cell To (gap_at s) (mapT (H0 0) X) (H0 1) (H0 2)).
  set (F1 := Fam v s (map (wk 1) G)).
  set (C1 := wk_sg 1 C0).
  set (P1 := transport 1 F1 (view (wk_ty 1 A)) (var 0)).
  pose proof (full_star_chosen_arrow_context_shape es i v s G chosen lookup entries) as shape.
  cbv zeta in shape. fold X F0 C0 H0 A in shape.
  change (wk_fam 1 F0) with F1 in shape. fold C1 P1 in shape.
  assert (width1 : length (map (wk 1) G) = fib_size) by now rewrite length_map.
  pose proof (full_star_classifier_value_weaken 2 C1 (wk 1 X) v s (map (wk 1) G) width1) as weaken_value.
  cbv zeta in weaken_value. fold F1 in weaken_value.
  destruct (full_star_classifier_value C1 (wk 1 X) F1) as [w c] eqn:original.
  cbv beta iota zeta in shape, weaken_value.
  assert (shifted : full_star_classifier_value C X' F = (wk 2 w,wk 2 c)).
  { symmetry. unfold C1, F1 in weaken_value. rewrite MorphismContractionComputation.wk_sg_add,
      wk_add, wk_wk_family in weaken_value. exact weaken_value. }
  rewrite shifted.
  set (V1 := Pair (pT P1) (pS P1) w c) in *.
  assert (frame' : derivable Σ (j_ctx (eq_snd_over P1 V1 :: eq_fst P1 V1 :: A :: sg_ctx es ++ Γ))).
  { unfold Δ in frame. now rewrite shape in frame. }
  destruct (chosen_arrow_variables Σ (sg_ctx es ++ Γ) A P1 V1 frame') as [d_type [δ_type δc_type]].
  unfold Δ. rewrite shape. split; [exact d_type|].
  set (typed := fun P =>
    let V := Pair (pT P) (pS P) (wk 2 w) (wk 2 c) in
    derivable Σ (j_tm (eq_snd_over P1 V1 :: eq_fst P1 V1 :: A :: sg_ctx es ++ Γ) (var 1) (eq_fst P V)) /\
    derivable Σ (j_tm (eq_snd_over P1 V1 :: eq_fst P1 V1 :: A :: sg_ctx es ++ Γ) (var 0) (eq_snd P V (var 1)))).
  assert (input : typed (wk_pair 2 P1)) by exact (conj δ_type δc_type).
  destruct v; cbv beta iota zeta.
  - assert (P1_shape : P1 = comma_pair F1 (wk 1 (H0 0)) (wk 1 X) To (wk 1 (H0 1)) (wk 1 (H0 2)) (var 0))
      by reflexivity.
    assert (P3_shape : wk_pair 2 P1 = comma_pair F (H 0) X' To (H 1) (H 2) (var 2)).
    { rewrite P1_shape. apply wk_wk_comma_pair. exact width. }
    exact (eq_rect _ typed input _ P3_shape).
  - assert (P1_shape : P1 = comma_pair F1 (wk 1 (H0 0)) (wk 1 X) To (wk 1 (H0 2)) (wk 1 (H0 1)) (var 0))
      by reflexivity.
    assert (P3_shape : wk_pair 2 P1 = comma_pair F (H 0) X' To (H 2) (H 1) (var 2)).
    { rewrite P1_shape. apply wk_wk_comma_pair. exact width. }
    exact (eq_rect _ typed input _ P3_shape).
Qed.

Lemma full_star_chosen_arrow_context_extension es i v s G chosen :
  el_of es i = Some (Fam v s G) ->
  full_star_chosen_arrow es i = Some chosen ->
  exists D, length D = 3 /\ sg_ctx chosen = D ++ sg_ctx es.
Proof.
  intros lookup entries.
  pose proof (full_star_chosen_arrow_context_shape es i v s G chosen lookup entries) as shape.
  cbv zeta in shape.
  lazymatch type of shape with
  | context[full_star_classifier_value ?C ?X ?F] => destruct (full_star_classifier_value C X F)
  end.
  cbv beta iota zeta in shape.
  lazymatch type of shape with
  | _ = ?prefix ++ _ => exists prefix
  end.
  split; [reflexivity|exact shape].
Qed.
