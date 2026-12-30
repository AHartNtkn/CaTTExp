(* Shifting the names of a coherence diagram preserves its computed cells. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain ContractionChecks
  NullaryWhiskCoherence RenamingSyntax SimultaneousWhiskValueImages.
Import ListNotations.

Local Lemma rename_view rho A :
  view (ren_ty rho A) =
  let H := view A in
  Hom (option_map (fun '(Xs, Z) => (map (ren rho) Xs, ren rho Z)) (base_of H))
    (gap_of H) (map (fun '(k,t,u) => (k, ren rho t, ren rho u)) (faces H)).
Proof.
  induction A as [|Xs Z|k g A IH t u]; [reflexivity|reflexivity|].
  cbn [ren_ty tr_ty view]. rewrite IH. cbn [base_of gap_of faces]. now rewrite map_app.
Qed.

Local Lemma rename_levels rho A : levels (ren_ty rho A) = levels A.
Proof. induction A; cbn [ren_ty tr_ty levels]; congruence. Qed.

Local Lemma rename_all_to rho A : all_to (ren_ty rho A) <-> all_to A.
Proof. induction A; cbn [ren_ty tr_ty all_to]; intuition. Qed.

Local Lemma rename_var_list rho Xs : map (ren rho) (map var Xs) = map var (map rho Xs).
Proof. now rewrite !map_map. Qed.

Section Rename.
Context (D E : look) (names : list nat) (rho : nat -> nat).
Hypothesis agrees : forall x, In x names -> E (rho x) = ren_ty rho (D x).

Local Abbreviation label := (rename_generator rho).
Local Abbreviation ids := (map rho names).
Local Definition signed_label (p : bool * gcell) := let '(sign,G) := p in (sign,label G).

Local Lemma rename_piece_both :
  (forall G ins Z, piece D names G ins Z -> piece E ids (label G) (map rho ins) (rho Z)) /\
  (forall Gs ins roots, pieces D names Gs ins roots -> pieces E ids (map label Gs) (map rho ins) (map rho roots)).
Proof.
  apply CoherenceDomain.piece_pieces_ind.
  - intros X member object. constructor; [now apply in_map|].
    now rewrite agrees, object by exact member.
  - intros c Xs Z Gs ins member out base shape children IH.
    cbn [rename_generator]. eapply piece_vertex; [now apply in_map|now apply in_map| | |exact IH].
    + rewrite agrees by exact member. rewrite rename_view. cbn [base_of]. rewrite base. cbn [option_map].
      now rewrite rename_var_list.
    + rewrite agrees by exact member. now apply rename_all_to.
  - constructor.
  - intros G Gs ins tail X Xs _ head _ rest.
    cbn [map]. rewrite map_app. now constructor.
Qed.

Local Lemma rename_degree G : supported names G -> degree E (label G) = degree D G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intros shape; [reflexivity|].
  inversion shape as [|? ? member children]; subst. clear shape.
  cbn [degree rename_generator]. rewrite agrees, rename_levels by exact member. f_equal.
  induction IH as [|G Gs local _ rest]; [reflexivity|].
  inversion children as [|? ? child tail]; subst. cbn [map fold_right].
  now rewrite local, rest.
Qed.

Local Lemma rename_leaves G : leaves (label G) = leaves G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [leaves rename_generator].
  induction IH as [|G Gs local _ rest]; [reflexivity|].
  cbn [map fold_right]. now rewrite local, rest.
Qed.

Local Lemma rename_degree_sum Gs : Forall (supported names) Gs ->
  sum (degree E) (map label Gs) = sum (degree D) Gs.
Proof.
  unfold sum. induction 1; cbn [map fold_right]; [reflexivity|].
  now rewrite rename_degree, IHForall.
Qed.

Local Lemma rename_leaves_sum Gs :
  sum leaves (map label Gs) = sum leaves Gs.
Proof.
  unfold sum. induction Gs; cbn [map fold_right]; [reflexivity|].
  now rewrite rename_leaves, IHGs.
Qed.

Local Lemma rename_stands G g offset : supported names G ->
  stands E g offset (label G) <-> stands D g offset G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in offset |- *; intros shape; [reflexivity|].
  inversion shape as [|? ? member children]; subst. clear shape.
  cbn [stands rename_generator]. rewrite agrees, rename_levels by exact member.
  rewrite rename_view. cbn zeta. cbn [gap_of].
  rewrite firstn_map, rename_leaves_sum.
  lazymatch goal with
    | |- (?guard /\ ?left offset (map label Gs)) <-> (?guard /\ ?right offset Gs) =>
      set (go_E := left); set (go_D := right)
  end.
  assert (walk : forall p, go_E p (map label Gs) <-> go_D p Gs).
  { induction IH as [|G Gs local _ rest]; intro p; [reflexivity|].
    inversion children as [|? ? child tail]; subst.
    cbn beta iota zeta delta [go_E go_D map].
    now rewrite rename_leaves, local, rest. }
  now rewrite walk.
Qed.


Local Lemma rename_top_boundary (fs : list (kind * tm * tm)) Gs q :
  (match map (fun '(k,t,u) => (k, ren rho t, ren rho u)) fs with
  | (_, var a, var b) :: _ => [(q, GN b (map label Gs)); (negb q, GN a (map label Gs))]
  | _ => [] end) =
  map signed_label
    (match fs with
     | (_, var a, var b) :: _ => [(q, GN b Gs); (negb q, GN a Gs)]
     | _ => [] end).
Proof.
  destruct fs as [|[[k t] u] fs]; [reflexivity|].
  destruct t; try reflexivity. now destruct u.
Qed.

Local Lemma supported_firstn j Gs : Forall (supported names) Gs ->
  Forall (supported names) (firstn j Gs).
Proof.
  induction j as [|j IH] in Gs |- *; intro shape; [constructor|].
  destruct shape as [|G Gs element rest]; [constructor|].
  cbn [firstn]. constructor; [exact element|now apply IH].
Qed.

Local Lemma rename_boundary G : supported names G ->
  boundary E (label G) = map signed_label (boundary D G).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intro shape; [reflexivity|].
  inversion shape as [|? ? member children]; subst. clear shape.
  assert (width : dim (view (ren_ty rho (D c))) = dim (view (D c))).
  { rewrite rename_view. unfold dim. apply length_map. }
  rewrite rename_view in width. cbn zeta in width.
  cbn [boundary rename_generator].
  rewrite agrees by exact member. rewrite rename_view.
  cbn [base_of gap_of faces].
  rewrite firstn_map, rename_degree_sum by now apply supported_firstn.
  rewrite <- map_rev, map_app, rename_top_boundary. f_equal.
  lazymatch goal with
    | |- ?left 0 [] 0 (map label Gs) = map signed_label (?right 0 [] 0 Gs) =>
      set (go_E := left); set (go_D := right)
  end.
  assert (walk : forall i prefix prior,
    go_E i (map label prefix) prior (map label Gs) = map signed_label (go_D i prefix prior Gs)).
  { induction IH as [|G Gs local _ rest]; intros i prefix prior; [reflexivity|].
    inversion children as [|? ? child tail]; subst.
    cbn beta iota zeta delta [go_E go_D map].
    rewrite local, !rename_degree, map_app by exact child.
    assert (prefix_map : map label (prefix ++ [G]) = map label prefix ++ [label G]).
    { now rewrite map_app. }
    rewrite <- prefix_map, (rest tail). f_equal.
    rewrite !map_map. apply map_ext. intros [q K]. cbn [signed_label rename_generator].
    now rewrite map_app, width. }
  exact (walk 0 [] 0).
Qed.

Local Lemma rename_part sign z : Forall (supported names) z ->
  part E sign (map label z) = map label (part D sign z).
Proof.
  induction 1 as [|G z shape _ tail]; [reflexivity|].
  unfold part in *. cbn [flat_map map]. rewrite rename_boundary by exact shape.
  rewrite map_app, <- tail. f_equal.
  induction (boundary D G) as [|[q K] rest IH]; [reflexivity|].
  cbn [map signed_label filter fst snd].
  now destruct (eqb q sign); cbn [map snd]; rewrite IH.
Qed.

Local Lemma rename_is_map ins Z z : is_map D names ins Z z ->
  is_map E ids (map rho ins) (rho Z) (map label z).
Proof.
  intros (G & -> & construction & zero).
  exists (label G). split; [reflexivity|]. split.
  - now apply (Logic.proj1 rename_piece_both).
  - rewrite rename_degree; [exact zero|].
    exact (Logic.proj1 (pieces_supported D names) G ins Z construction).
Qed.

Local Lemma rename_is_cell g ins Z dimension a b z :
  is_cell D names g ins Z dimension a b z ->
  is_cell E ids g (map rho ins) (rho Z) dimension (map label a) (map label b) (map label z).
Proof.
  intros (ins_names & out_name & pieces & faces_ok).
  assert (shape : Forall (supported names) z).
  { eapply cell_supported. repeat split; eassumption. }
  split; [rewrite Forall_map; eapply Forall_impl; [|exact ins_names]; cbn; auto using in_map|].
  split; [now apply in_map|]. split.
  - apply Forall_map. eapply Forall_impl; [|exact pieces].
    intros G (construction & dim & gap).
    pose proof (Logic.proj1 (pieces_supported D names) G ins Z construction) as support.
    split; [now apply (Logic.proj1 rename_piece_both)|].
    split; [now rewrite rename_degree|now apply rename_stands].
  - rewrite !rename_part by exact shape.
    rewrite <- !map_app. now apply Permutation_map.
Qed.
End Rename.

Local Lemma renaming_roundtrip_names (rho undo : nat -> nat) names :
  (forall i, In i names -> undo (rho i) = i) ->
  map undo (map rho names) = names.
Proof.
  intro inverse. rewrite map_map.
  transitivity (map (fun i => i) names); [now apply map_ext_in|apply map_id].
Qed.

Local Lemma renaming_roundtrip_generators (rho undo : nat -> nat) names zs :
  (forall i, In i names -> undo (rho i) = i) ->
  Forall (supported names) zs ->
  map (rename_generator undo) (map (rename_generator rho) zs) = zs.
Proof.
  intros inverse supported_zs.
  assert (roundtrip : forall G, supported names G ->
      rename_generator undo (rename_generator rho G) = G).
  { induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; intro labels.
    - inversion labels; subst. cbn [rename_generator]. now rewrite inverse.
    - inversion labels as [|? ? inside children]; subst. clear labels.
      cbn [rename_generator]. rewrite inverse by exact inside. f_equal.
      induction IH as [|G Gs local _ entire]; [reflexivity|].
      inversion children as [|? ? shape rest]; subst. cbn [map].
      now rewrite local, entire. }
  induction supported_zs; cbn [map]; [reflexivity|now rewrite roundtrip, IHsupported_zs].
Qed.

Section Inverse.
Context (D E : look) (names : list nat) (rho undo : nat -> nat).
Hypotheses (agrees : forall x, In x names -> E (rho x) = ren_ty rho (D x))
  (left_inverse : forall x, undo (rho x) = x).

Local Abbreviation ids := (map rho names).
Local Abbreviation label := (rename_generator rho).
Local Abbreviation unlabel := (rename_generator undo).

Local Lemma reverse_agrees x : In x ids -> D (undo x) = ren_ty undo (E x).
Proof.
  intros member. apply in_map_iff in member as (i & <- & inside).
  rewrite agrees by exact inside. rewrite left_inverse.
  now rewrite (ren_ty_ren rho undo (fun i => i)), ren_ty_id.
Qed.

Local Lemma restore_names xs : map undo (map rho xs) = xs.
Proof. apply renaming_roundtrip_names. intros. apply left_inverse. Qed.

Local Lemma restore_unlabel zs : Forall (supported ids) zs ->
  map label (map unlabel zs) = zs.
Proof.
  apply (renaming_roundtrip_generators undo rho ids).
  intros i inside. apply in_map_iff in inside as (j & <- & _).
  now rewrite left_inverse.
Qed.

Local Lemma restore_label zs : Forall (supported names) zs ->
  map unlabel (map label zs) = zs.
Proof. apply (renaming_roundtrip_generators rho undo names). intros. apply left_inverse. Qed.

Local Lemma rename_one_map xs Z z : exactly_one (is_map D names xs Z) z ->
  exactly_one (is_map E ids (map rho xs) (rho Z)) (map label z).
Proof.
  intros [found unique]. split.
  - exact (rename_is_map D E names rho agrees xs Z z found).
  - intros candidate shape.
    pose proof (rename_is_map E D ids undo reverse_agrees _ _ _ shape) as preimage.
    rewrite !restore_names, left_inverse in preimage.
    pose proof (Permutation_map label (unique _ preimage)) as equivalent.
    rewrite restore_unlabel in equivalent by exact (map_supported E ids _ _ _ shape).
    exact equivalent.
Qed.

Local Lemma rename_one_cell g xs Z dimension a b z :
  Forall (supported names) a -> Forall (supported names) b ->
  exactly_one (is_cell D names g xs Z dimension a b) z ->
  exactly_one (is_cell E ids g (map rho xs) (rho Z) dimension (map label a) (map label b)) (map label z).
Proof.
  intros shape_a shape_b [found unique]. split.
  - exact (rename_is_cell D E names rho agrees g xs Z dimension a b z found).
  - intros candidate shape.
    pose proof (rename_is_cell E D ids undo reverse_agrees _ _ _ _ _ _ _ shape) as preimage.
    rewrite !restore_names, left_inverse, !restore_label in preimage by assumption.
    pose proof (Permutation_map label (unique _ preimage)) as equivalent.
    rewrite restore_unlabel in equivalent by exact (cell_supported E ids _ _ _ _ _ _ _ shape).
    exact equivalent.
Qed.
End Inverse.

Inductive value_args_complete : tm -> Prop :=
| complete_value_var x : value_args_complete (var x)
| complete_value_coh Θ A s : length s = length Θ ->
    Forall value_args_complete s -> value_args_complete (coh Θ A s).

Definition cell_value_args_complete A :=
  match A with
  | cell _ _ _ t u => value_args_complete t /\ value_args_complete u
  | _ => True
  end.

Local Lemma map_flat_map_cell {A B C : Type} (f : B -> C) (g : A -> list B) xs :
  map f (flat_map g xs) = flat_map (fun x => map f (g x)) xs.
Proof. induction xs; cbn [flat_map]; [reflexivity|now rewrite map_app, IHxs]. Qed.

Local Lemma flat_map_map_cell {A B C : Type} (f : A -> B) (g : B -> list C) xs :
  flat_map g (map f xs) = flat_map (fun x => g (f x)) xs.
Proof. induction xs; cbn [flat_map map]; [reflexivity|now rewrite IHxs]. Qed.

Section Values.
Context (rho : nat -> nat).
Local Abbreviation label := (rename_generator rho).

Local Lemma rename_graft G Ks :
  graft (label G) (map label Ks) =
  let '(G', rest) := graft G Ks in (label G', map label rest).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in Ks |- *.
  - now destruct Ks.
  - assert (children : forall Ks,
      NullaryWhiskCoherence.graft_children (map label Gs) (map label Ks) =
      let '(Gs', rest) := NullaryWhiskCoherence.graft_children Gs Ks in (map label Gs', map label rest)).
    { induction IH as [|G Gs local _ rest]; intro args; [reflexivity|].
      cbn [NullaryWhiskCoherence.graft_children map].
      rewrite local. destruct (graft G args) as [G' args'].
      rewrite rest. now destruct (NullaryWhiskCoherence.graft_children Gs args'). }
    cbn [graft rename_generator]. fold NullaryWhiskCoherence.graft_children.
    rewrite children. now destruct (NullaryWhiskCoherence.graft_children Gs Ks).
Qed.

Local Lemma rename_choices Ks Kss :
  map (map label) (flat_map (fun K => map (cons K) Kss) Ks) =
  flat_map (fun K => map (cons K) (map (map label) Kss)) (map label Ks).
Proof.
  induction Ks as [|K Ks IH]; cbn [flat_map map]; [reflexivity|].
  now rewrite map_app, IH, !map_map.
Qed.

Local Lemma rename_image v G :
  image (fun x => map label (v x)) G = map label (image v G).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  assert (args : NullaryWhiskCoherence.image_args (fun x => map label (v x)) Gs =
    map (map label) (NullaryWhiskCoherence.image_args v Gs)).
  { unfold NullaryWhiskCoherence.image_args.
    induction IH as [|G Gs local _ tail]; [reflexivity|].
    cbn [map fold_right]. rewrite local, tail. symmetry. apply rename_choices. }
  change (flat_map (fun H => map (fun Ks => fst (graft H Ks))
      (NullaryWhiskCoherence.image_args (fun x => map label (v x)) Gs)) (map label (v c)) =
    map label (flat_map (fun H => map (fun Ks => fst (graft H Ks))
      (NullaryWhiskCoherence.image_args v Gs)) (v c))).
  rewrite args, flat_map_map_cell, map_flat_map_cell. apply flat_map_ext. intro H.
  rewrite !map_map. apply map_ext. intro Ks.
  rewrite rename_graft. now destruct (graft H Ks).
Qed.

Local Lemma rename_values :
  (forall D names t z, value_of D names t z ->
    value_args_complete t ->
    forall E, (forall x, In x names -> E (rho x) = ren_ty rho (D x)) ->
      value_of E (map rho names) (ren rho t) (map label z)) /\
  (forall D names A z, the_cell D names A z -> True).
Proof.
  apply CoherenceDomain.value_the_cell_ind.
  - intros D names X inside object _ E agrees.
    apply value_ob; [now apply in_map|now rewrite agrees, object by exact inside].
  - intros D names c Xs Z inside inputs output base directed _ E agrees.
    change (value_of E (map rho names) (var (rho c)) [GN (rho c) (map label (map GE Xs))]).
    replace (map label (map GE Xs)) with (map GE (map rho Xs)) by now rewrite !map_map.
    apply value_var with (Y := rho Z); [now apply in_map| |now apply in_map| |].
    + apply Forall_map. eapply Forall_impl; [|exact inputs]. cbn. auto using in_map.
    + rewrite agrees by exact inside. rewrite rename_view. cbn [base_of]. rewrite base. cbn [option_map].
      now rewrite rename_var_list.
    + rewrite agrees by exact inside. now apply rename_all_to.
  - intros D names Θ A s st z v contraction cell _ args IH complete E agrees.
    inversion complete as [|? ? ? width all]; subst.
    change (value_of E (map rho names) (coh Θ A (map (ren rho) s)) (map label (flat_map (image v) z))).
    rewrite map_flat_map_cell.
    replace (flat_map (fun G => map label (image v G)) z) with
      (flat_map (image (fun x => map label (v x))) z).
    2:{ apply flat_map_ext. apply rename_image. }
    eapply value_coh; [exact contraction|exact cell|].
    intros x available.
    assert (bound : x < length s).
    { rewrite width. eapply contracts_rest_in_range; [exact (Logic.proj1 contraction)|exact available]. }
    rewrite (nth_indep _ (var 0) (ren rho (var 0))) by now rewrite length_map.
    rewrite map_nth. eapply IH; [exact available| |exact agrees].
    rewrite Forall_forall in all. apply all. now apply nth_In.
  - intros; exact I.
  - intros; exact I.
  - intros; exact I.
Qed.

Theorem the_cell_rename undo D E names A z :
  (forall x, undo (rho x) = x) ->
  (forall x, In x names -> E (rho x) = ren_ty rho (D x)) ->
  cell_value_args_complete A ->
  the_cell D names A z ->
  the_cell E (map rho names) (ren_ty rho A) (map label z).
Proof.
  intros inverse agrees complete claim.
  destruct claim as [D' names' Xs Z z found|D' names' g B t u Xs Z a b z base left right found
                     |D' names' g B t u a b left right same].
  - change (the_cell E (map rho names') (maps (map (ren rho) (map var Xs)) (var (rho Z))) (map label z)).
    rewrite rename_var_list. apply Coherence.one_map.
    exact (rename_one_map D' E names' rho undo agrees inverse Xs Z z found).
  - change (the_cell E (map rho names') (cell To g (ren_ty rho B) (ren rho t) (ren rho u)) (map label z)).
    cbn [cell_value_args_complete] in complete. destruct complete as [left_args right_args].
    eapply Coherence.one_cell with (Xs := map rho Xs) (Z := rho Z) (a := map label a) (b := map label b).
    + rewrite rename_view. cbn [base_of]. rewrite base. cbn [option_map]. now rewrite rename_var_list.
    + exact (Logic.proj1 rename_values D' names' t a left left_args E agrees).
    + exact (Logic.proj1 rename_values D' names' u b right right_args E agrees).
    + rewrite rename_levels.
      exact (rename_one_cell D' E names' rho undo agrees inverse g Xs Z (S (levels B)) a b z
        (Logic.proj1 CoherenceDomain.values_supported D' names' t a left)
        (Logic.proj1 CoherenceDomain.values_supported D' names' u b right) found).
  - change (the_cell E (map rho names') (cell Eq g (ren_ty rho B) (ren rho t) (ren rho u)) []).
    cbn [cell_value_args_complete] in complete. destruct complete as [left_args right_args].
    eapply Coherence.one_eq with (a := map label a) (b := map label b).
    + exact (Logic.proj1 rename_values D' names' t a left left_args E agrees).
    + exact (Logic.proj1 rename_values D' names' u b right right_args E agrees).
    + now apply Permutation_map.
Qed.
End Values.

Corollary the_cell_wk n D E names A z :
  (forall x, In x names -> E (n + x) = wk_ty n (D x)) ->
  cell_value_args_complete A ->
  the_cell D names A z ->
  the_cell E (map (Nat.add n) names) (wk_ty n A) (map (rename_generator (Nat.add n)) z).
Proof.
  apply (the_cell_rename (Nat.add n) (fun x => x - n)).
  intro x. lia.
Qed.
