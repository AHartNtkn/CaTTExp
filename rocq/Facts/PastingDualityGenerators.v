(* Defs 23–24 on the kernel's generators. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces BoundarySlots ChainCorrespondence CoherenceDomain
  GraftBoundary PastingDuality.
Import ListNotations.

Definition orient_lookup sym (D : look) := fun x => orient_declaration sym (D x).

Fixpoint orient_generator sym G :=
  match G with
  | GE X => GE X
  | GN c Gs => GN c (orient_inputs sym (map (orient_generator sym) Gs))
  end.

Local Lemma orient_declaration_base sym A :
  base_of (view (orient_declaration sym A)) =
  option_map (fun '(xs, y) => (orient_inputs sym xs, y)) (base_of (view A)).
Proof.
  induction A as [|xs y|k g A IH x y]; [reflexivity|reflexivity|].
  cbn [orient_declaration view base_of]. rewrite <- IH.
  destruct A as [|Xs Z|q h B t u]; cbn [levels]; [reflexivity| |].
  - destruct (exchange_faces sym 0); reflexivity.
  - destruct (exchange_faces sym (S (levels B))); reflexivity.
Qed.

Local Lemma orient_declaration_levels sym A :
  levels (orient_declaration sym A) = levels A.
Proof.
  induction A as [|xs y|k g A IH x y]; [reflexivity|reflexivity|].
  cbn [orient_declaration].
  destruct A; cbn [orient_declaration levels] in *.
  - reflexivity.
  - destruct (exchange_faces sym 0); reflexivity.
  - cbn [orient_declaration levels] in *. destruct (exchange_faces sym (S (levels A))); cbn [levels]; now rewrite IH.
Qed.

Local Lemma orient_all_to sym A :
  all_to (orient_declaration sym A) <-> all_to A.
Proof.
  induction A as [|xs y|k g A IH x y]; [reflexivity|reflexivity|].
  cbn [orient_declaration all_to].
  destruct A; cbn [orient_declaration all_to levels] in *.
  - reflexivity.
  - destruct (exchange_faces sym 0); reflexivity.
  - destruct (exchange_faces sym (S (levels A))); cbn [all_to]; now rewrite IH.
Qed.

Local Lemma pieces_snoc D names Gs ins Zs G ins' Z :
  pieces D names Gs ins Zs -> piece D names G ins' Z ->
  pieces D names (Gs ++ [G]) (ins ++ ins') (Zs ++ [Z]).
Proof.
  intros prefix last. induction prefix; cbn [app].
  - rewrite <- (app_nil_r ins').
    constructor; [exact last|constructor].
  - rewrite <- app_assoc. now constructor.
Qed.

Local Lemma orient_inputs_maps sym xs :
  orient_inputs sym (map var xs) = map var (orient_inputs sym xs).
Proof. destruct sym; cbn [orient_inputs]; [reflexivity|now rewrite map_rev]. Qed.

Local Lemma orient_pieces sym D names :
  let E := orient_lookup sym D in
  (forall G ins Z, piece D names G ins Z ->
    piece E names (orient_generator sym G) (orient_inputs sym ins) Z) /\
  (forall Gs ins Zs, pieces D names Gs ins Zs ->
    pieces E names (orient_inputs sym (map (orient_generator sym) Gs))
      (orient_inputs sym ins) (orient_inputs sym Zs)).
Proof.
  cbv zeta. apply piece_pieces_ind.
  - intros X named object. destruct sym; constructor; try exact named;
      unfold orient_lookup; now rewrite object.
  - intros c Xs Y Gs ins named output base directed children IH.
    cbn [orient_generator]. eapply piece_vertex; [exact named|exact output| | |exact IH].
    + unfold orient_lookup. rewrite orient_declaration_base, base.
      cbn [option_map]. now rewrite orient_inputs_maps.
    + unfold orient_lookup. now apply orient_all_to.
  - destruct sym; constructor.
  - intros G Gs ins tail X Xs _ front _ rest.
    destruct sym; cbn [orient_inputs map rev] in *.
    + now constructor.
    + rewrite rev_app_distr. now apply pieces_snoc.
Qed.

Theorem orient_piece sym D names G ins Z :
  piece D names G ins Z ->
  piece (orient_lookup sym D) names (orient_generator sym G) (orient_inputs sym ins) Z.
Proof. apply (Logic.proj1 (orient_pieces sym D names)). Qed.

Local Lemma orient_sum f sym Gs :
  sum f (orient_inputs sym Gs) = sum f Gs.
Proof.
  destruct sym; [reflexivity|]. cbn [orient_inputs].
  induction Gs as [|G Gs IH]; [reflexivity|].
  cbn [rev]. rewrite sum_app, IH. unfold sum. cbn [fold_right]. lia.
Qed.

Theorem orient_degree sym D G :
  degree (orient_lookup sym D) (orient_generator sym G) = degree D G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [orient_generator degree]. unfold orient_lookup.
  rewrite orient_declaration_levels.
  change (levels (D c) + sum (degree (orient_lookup sym D))
    (orient_inputs sym (map (orient_generator sym) Gs)) =
    levels (D c) + sum (degree D) Gs).
  rewrite orient_sum. f_equal. unfold sum.
  induction IH as [|G Gs local _ IH]; cbn [map fold_right]; [reflexivity|].
  now rewrite local, IH.
Qed.

Theorem orient_map sym D names ins Z z :
  is_map D names ins Z z ->
  is_map (orient_lookup sym D) names (orient_inputs sym ins) Z (map (orient_generator sym) z).
Proof.
  intros (G & -> & typed & zero). exists (orient_generator sym G). repeat split.
  - now apply orient_piece.
  - now rewrite orient_degree.
Qed.

Local Lemma total_dual_generator G : orient_generator TotalDual G = G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [orient_generator orient_inputs]. f_equal.
  induction IH as [|G Gs head _ IH]; cbn [map]; [reflexivity|].
  now rewrite head, IH.
Qed.

Local Lemma dual_degree D G : degree (orient_lookup TotalDual D) G = degree D G.
Proof. rewrite <- (total_dual_generator G) at 1. apply orient_degree. Qed.

Local Lemma dual_degree_sum D Gs :
  sum (degree (orient_lookup TotalDual D)) Gs = sum (degree D) Gs.
Proof. unfold sum. induction Gs; cbn [fold_right]; now rewrite ?dual_degree, ?IHGs. Qed.

Local Lemma dual_declaration_gap A :
  gap_of (view (orient_declaration TotalDual A)) = gap_of (view A).
Proof. destruct A as [|xs y|k g A x y]; [reflexivity|reflexivity|now destruct A]. Qed.

Local Lemma pieces_members D names Gs ins Zs :
  pieces D names Gs ins Zs ->
  Forall (fun G => exists ins Z, piece D names G ins Z) Gs.
Proof. induction 1; constructor; eauto. Qed.

Local Definition shift_name_sign b (p : bool * nat) := (xorb (fst p) b, snd p).

Local Lemma orient_name_boundary sym D c :
  all_to (D c) ->
  Permutation (name_boundary (orient_lookup sym D) c)
    (map (shift_name_sign
      (match sym with TotalDual => true | Mirror => Nat.even (levels (D c)) end))
      (name_boundary D c)).
Proof.
  unfold name_boundary, orient_lookup. destruct (D c) as [|Xs Z|k g A x y];
    intros directed; [contradiction|reflexivity|].
  assert (based : A <> star) by (intros ->; destruct directed; contradiction).
  rewrite PastingDuality.orient_declaration_cell by exact based.
  destruct sym; cbn [levels exchange_faces].
  - destruct x, y; try reflexivity; apply perm_swap.
  - rewrite Nat.even_succ.
    destruct (Nat.odd (levels A)); destruct x, y;
      try reflexivity; apply perm_swap.
Qed.

Local Lemma dual_local_boundary D c Gs :
  all_to (D c) ->
  Permutation (local_boundary (orient_lookup TotalDual D) c Gs)
    (shift_faces true id (local_boundary D c Gs)).
Proof.
  intros directed. unfold local_boundary.
  rewrite dual_degree_sum.
  change (orient_lookup TotalDual D c) with (orient_declaration TotalDual (D c)).
  rewrite dual_declaration_gap.
  etransitivity; [apply Permutation_map, orient_name_boundary; exact directed|].
  unfold shift_faces. rewrite !map_map.
  apply Permutation_refl', map_ext. intros [s name].
  now destruct (Nat.odd _), s.
Qed.

Local Lemma dual_embedded_boundary D c pre G post :
  Permutation (boundary (orient_lookup TotalDual D) G)
    (shift_faces true id (boundary D G)) ->
  Permutation (embedded_boundary (orient_lookup TotalDual D) c (pre,G,post))
    (shift_faces true id (embedded_boundary D c (pre,G,post))).
Proof.
  intros child. rewrite !child_faces_shift.
  assert (prefix : child_prefix_degree (orient_lookup TotalDual D) c pre =
    child_prefix_degree D c pre).
  { unfold child_prefix_degree. rewrite dual_degree_sum.
    change (orient_lookup TotalDual D c) with (orient_declaration TotalDual (D c)).
    now rewrite dual_declaration_gap, orient_declaration_levels. }
  rewrite prefix.
  transitivity (shift_faces (Nat.odd (child_prefix_degree D c pre))
    (fun H => GN c (pre ++ H :: post)) (shift_faces true id (boundary D G))).
  { apply Permutation_map. exact child. }
  rewrite !shift_faces_compose.
  apply Permutation_refl'. now destruct (Nat.odd _).
Qed.

Definition reverse_boundary_sign (p : bool * gcell) := (negb (fst p), snd p).

Local Lemma shift_faces_reverse_sign faces :
  shift_faces true id faces = map reverse_boundary_sign faces.
Proof. unfold shift_faces. apply map_ext. now intros [[] G]. Qed.

Theorem dual_boundary D names G ins Z :
  piece D names G ins Z ->
  Permutation (boundary (orient_lookup TotalDual D) G)
    (map reverse_boundary_sign (boundary D G)).
Proof.
  rewrite <- shift_faces_reverse_sign.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in ins, Z |- *;
    intros typed; [reflexivity|].
  inversion typed as [|? Xs ? ? ? _ _ _ directed children]; subst.
  pose proof (pieces_members _ _ _ _ _ children) as members.
  rewrite !boundary_node_slots. unfold shift_faces at 1. rewrite map_app.
  apply Permutation_app; [now apply dual_local_boundary|].
  rewrite (flat_map_concat_map (embedded_boundary D c)), concat_map, map_map, <- flat_map_concat_map.
  apply CoherenceDomain.flat_map_permutation_on. intros [[pre G] post] slot.
  apply list_slot_shape in slot. subst Gs.
  apply dual_embedded_boundary.
  assert (inside : In G (pre ++ G :: post)) by (apply in_or_app; right; now left).
  rewrite Forall_forall in members, IH.
  destruct (members G inside) as [source [target child]].
  exact (IH G inside _ _ child).
Qed.

Theorem dual_stands D G g offset :
  stands (orient_lookup TotalDual D) g offset G <-> stands D g offset G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in offset |- *;
    [reflexivity|].
  cbn [stands]. change (orient_lookup TotalDual D c) with (orient_declaration TotalDual (D c)).
  rewrite orient_declaration_levels, dual_declaration_gap.
  lazymatch goal with
  | |- (_ /\ ?left offset Gs) <-> (_ /\ ?right offset Gs) =>
      set (walk_dual := left); set (walk := right)
  end.
  assert (walk_agrees : forall p, walk_dual p Gs <-> walk p Gs).
  { induction IH as [|G Gs head _ tail]; intros p; [reflexivity|].
    cbn beta iota zeta delta [walk_dual walk]. now rewrite head, tail. }
  now rewrite walk_agrees.
Qed.

Local Lemma filter_shifted_boundary orient b flip faces :
  map snd (filter (fun p => eqb (fst p) b) (shift_faces flip orient faces)) =
  map orient (map snd (filter (fun p => eqb (fst p) (xorb b flip)) faces)).
Proof.
  induction faces as [|[sign G] faces IH]; [reflexivity|].
  unfold shift_faces in IH.
  destruct b, flip, sign; cbn [shift_faces map filter fst snd eqb xorb] in *;
    now rewrite IH.
Qed.

Local Lemma filter_reverse_boundary_sign b faces :
  map snd (filter (fun p => eqb (fst p) b) (map reverse_boundary_sign faces)) =
  map snd (filter (fun p => eqb (fst p) (negb b)) faces).
Proof.
  rewrite <- shift_faces_reverse_sign, filter_shifted_boundary, map_id.
  now destruct b.
Qed.

Local Lemma dual_part D names ins Z z b :
  Forall (fun G => piece D names G ins Z) z ->
  Permutation (part (orient_lookup TotalDual D) b z) (part D (negb b) z).
Proof.
  intros pieces. induction pieces as [|G Gs shape _ IH]; [reflexivity|].
  unfold part in *. cbn [flat_map]. apply Permutation_app; [|exact IH].
  rewrite <- filter_reverse_boundary_sign. apply Permutation_map, permutation_filter.
  exact (dual_boundary _ _ _ _ _ shape).
Qed.

Theorem dual_cell D names g ins Z n a b z :
  is_cell D names g ins Z n a b z ->
  is_cell (orient_lookup TotalDual D) names g ins Z n b a z.
Proof.
  intros (inputs & output & pieces & boundary_equation).
  repeat split; try assumption.
  - apply Forall_forall. rewrite Forall_forall in pieces. intros G present.
    destruct (pieces G present) as [shape [dim gap]].
    pose proof (orient_piece TotalDual _ _ _ _ _ shape) as oriented.
    cbn [orient_inputs] in oriented.
    rewrite total_dual_generator in oriented. split; [exact oriented|].
    split; [|now apply dual_stands].
    now rewrite dual_degree.
  - assert (shapes : Forall (fun G => piece D names G ins Z) z).
    { eapply Forall_impl; [|exact pieces]. now intros G [shape _]. }
    etransitivity.
    + apply Permutation_app_tail. exact (dual_part D names ins Z z false shapes).
    + symmetry. etransitivity.
      * apply Permutation_app_tail. exact (dual_part D names ins Z z true shapes).
      * exact boundary_equation.
Qed.
