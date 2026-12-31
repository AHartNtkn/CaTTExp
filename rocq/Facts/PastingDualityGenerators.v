(* Defs 23–24 on the kernel's generators. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces ChainCorrespondence CoherenceDomain GraftBoundary PastingDuality.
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

Local Definition exchange_face (face : kind * tm * tm) :=
  let '(k, t, u) := face in (k, u, t).

Local Lemma dual_view A :
  all_to A ->
  view (orient_declaration TotalDual A) =
  let H := view A in Hom (base_of H) (gap_of H) (map exchange_face (faces H)).
Proof.
  induction A as [|xs y|k g A IH x y]; intros directed.
  - contradiction.
  - reflexivity.
  - destruct directed as [_ directed].
    assert (based : A <> star) by (intros ->; contradiction).
    rewrite PastingDuality.orient_declaration_cell by exact based.
    cbn [exchange_faces orient_gap view]. rewrite IH by exact directed.
    cbn [base_of gap_of faces]. now rewrite map_app.
Qed.

Local Lemma total_dual_generator G : orient_generator TotalDual G = G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [orient_generator orient_inputs]. f_equal.
  induction IH as [|G Gs head _ IH]; cbn [map]; [reflexivity|].
  now rewrite head, IH.
Qed.

Definition reverse_boundary_sign (p : bool * gcell) := (negb (fst p), snd p).

Local Definition face_summands (fs : list (kind * tm * tm)) (f : nat -> gcell) (sign : bool) :=
  match fs with
  | (_, var x, var y) :: _ => [(sign, f y); (negb sign, f x)]
  | _ => []
  end.

Local Lemma dual_face_summands fs f sign :
  Permutation (face_summands (map exchange_face fs) f sign)
    (map reverse_boundary_sign (face_summands fs f sign)).
Proof.
  destruct fs as [|[[k t] u] fs]; [reflexivity|].
  destruct t, u; try reflexivity.
  cbn [map exchange_face face_summands reverse_boundary_sign fst snd].
  unfold reverse_boundary_sign. cbn [fst snd]. rewrite Bool.negb_involutive. apply perm_swap.
Qed.

Local Lemma pieces_members D names Gs ins Zs :
  pieces D names Gs ins Zs ->
  Forall (fun G => exists ins Z, piece D names G ins Z) Gs.
Proof. induction 1; constructor; eauto. Qed.

Theorem dual_boundary D names G ins Z :
  piece D names G ins Z ->
  Permutation (boundary (orient_lookup TotalDual D) G)
    (map reverse_boundary_sign (boundary D G)).
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested in ins, Z |- *;
    intros typed; [reflexivity|].
  inversion typed as [|? Xs ? ? ? _ _ _ directed children]; subst.
  pose proof (pieces_members _ _ _ _ _ children) as members.
  assert (degree_eq : forall H, degree (orient_lookup TotalDual D) H = degree D H).
  { intro H. rewrite <- (total_dual_generator H) at 1. apply orient_degree. }
  assert (partial_sum : forall Hs, sum (degree (orient_lookup TotalDual D)) Hs = sum (degree D) Hs).
  { intro Hs. unfold sum. induction Hs; cbn [fold_right]; congruence. }
  cbn [boundary]. change (orient_lookup TotalDual D c) with (orient_declaration TotalDual (D c)).
  rewrite dual_view by exact directed. cbn [gap_of faces].
  rewrite <- (map_rev exchange_face), partial_sum, map_app.
  fold (face_summands (rev (faces (view (D c)))) (fun x => GN x Gs)
    (Nat.odd (sum (degree D) (firstn (gap_of (view (D c))) Gs)))).
  fold (face_summands (map exchange_face (rev (faces (view (D c))))) (fun x => GN x Gs)
    (Nat.odd (sum (degree D) (firstn (gap_of (view (D c))) Gs)))).
  apply Permutation_app; [apply dual_face_summands|].
  lazymatch goal with
  | |- Permutation (?go_dual 0 [] 0 Gs) (map _ (?go 0 [] 0 Gs)) =>
      set (walk_dual := go_dual); set (walk := go)
  end.
  assert (walk_agrees : forall i before p,
    Permutation (walk_dual i before p Gs) (map reverse_boundary_sign (walk i before p Gs))).
  { clear typed children. induction IH as [|G Gs descend _ tail]; intros i before p; [reflexivity|].
    inversion members as [|? ? [inputs [out present]] remaining]; subst.
    cbn beta iota zeta delta [walk_dual walk map]. rewrite map_app.
    rewrite degree_eq. apply Permutation_app; [|now apply tail].
    match goal with |- Permutation (map ?f _) _ => etransitivity;
      [apply (Permutation_map f), (descend inputs out present)|] end.
    rewrite !map_map. apply Permutation_refl'. apply map_ext.
    intros [s H]. cbn [reverse_boundary_sign fst snd].
    assert (dimensional : dim
      {| base_of := base_of (view (D c)); gap_of := gap_of (view (D c));
         faces := map exchange_face (faces (view (D c))) |} = dim (view (D c))).
    { unfold dim. cbn [faces]. apply length_map. }
    rewrite dimensional. now destruct (Nat.odd _), s. }
  apply walk_agrees.
Qed.

Local Lemma dual_declaration_gap A :
  gap_of (view (orient_declaration TotalDual A)) = gap_of (view A).
Proof. destruct A as [|xs y|k g A x y]; [reflexivity|reflexivity|now destruct A]. Qed.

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

Local Lemma filter_reverse_boundary_sign b faces :
  map snd (filter (fun p => eqb (fst p) b) (map reverse_boundary_sign faces)) =
  map snd (filter (fun p => eqb (fst p) (negb b)) faces).
Proof.
  induction faces as [|[sign G] faces IH]; [reflexivity|].
  destruct b, sign; cbn [map filter fst snd reverse_boundary_sign eqb negb]; now rewrite IH.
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
    rewrite <- (total_dual_generator G) at 1. now rewrite orient_degree.
  - assert (shapes : Forall (fun G => piece D names G ins Z) z).
    { eapply Forall_impl; [|exact pieces]. now intros G [shape _]. }
    etransitivity.
    + apply Permutation_app_tail. exact (dual_part D names ins Z z false shapes).
    + symmetry. etransitivity.
      * apply Permutation_app_tail. exact (dual_part D names ins Z z true shapes).
      * exact boundary_equation.
Qed.
