(* Relate a kernel multiset boundary to the boundary equation of ν. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.BinInt
  setoid_ring.ZArithRing Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import GeneratorEquality.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu ChainFillers.
From CaTTExp.Facts Require Import BoundaryFaces CellChecks ChainCorrespondence GeneratorChecks.
Import ListNotations.
Open Scope Z_scope.

Section BoundaryBridge.
Context (D : look) (K : directed_complex) (related : dc_basis K -> gcell -> Prop).

(* A singleton boundary may be presented in any order. Its two signed
   lists include every occurrence, including opposite signs at one name. *)
Definition generator_boundary_matches b G : Prop :=
  exists positive negative,
    Forall2 related positive (part D false [G]) /\
    Forall2 related negative (part D true [G]) /\
    forall test, evaluate (dc_boundary b) test =
      evaluate (positive_chain positive) test - evaluate (positive_chain negative) test.

Context (generator_boundary : forall b G, related b G -> generator_boundary_matches b G).

Lemma related_chain_boundary bs z : Forall2 related bs z ->
  exists positive negative,
    Forall2 related positive (part D false z) /\
    Forall2 related negative (part D true z) /\
    forall test, evaluate (positive_chain bs) (boundary_test K test) =
      evaluate (positive_chain positive) test - evaluate (positive_chain negative) test.
Proof.
  induction 1 as [|b G bs z head tail IH].
  - exists [], []. repeat split; constructor.
  - destruct (generator_boundary b G head) as (bp & bn & positive_head & negative_head & delta_head).
    destruct IH as (tp & tn & positive_tail & negative_tail & delta_tail).
    exists (bp ++ tp), (bn ++ tn). split.
    + rewrite part_cons. now apply Forall2_app.
    + split.
      * rewrite part_cons. now apply Forall2_app.
      * intro test. rewrite evaluate_positive_cons, !evaluate_positive_app, delta_tail.
        unfold boundary_test. rewrite delta_head. ring.
Qed.

Context (basis_dec : forall a b : dc_basis K, {a = b} + {a <> b}).
Context (basis_unique : forall b b' G, related b G -> related b' G -> b = b').
Context (generator_unique : forall b G G', related b G -> related b G' -> G = G').

Lemma related_boundary_equation bs z src dst a b :
  Forall2 related bs z -> Forall2 related src a -> Forall2 related dst b ->
  ((forall test, evaluate (positive_chain bs) (boundary_test K test) =
     evaluate (positive_chain dst) test - evaluate (positive_chain src) test) <->
   Permutation (part D false z ++ a) (part D true z ++ b)).
Proof.
  intros solution source target.
  destruct (related_chain_boundary bs z solution) as (positive & negative & pos_ok & neg_ok & delta).
  assert (left : Forall2 related (positive ++ src) (part D false z ++ a)) by now apply Forall2_app.
  assert (right : Forall2 related (negative ++ dst) (part D true z ++ b)) by now apply Forall2_app.
  rewrite <- (related_chain_permutation_iff related basis_unique generator_unique _ _ _ _ left right).
  rewrite <- (positive_chain_equiv basis_dec). unfold chain_eq.
  split; intros same test; specialize (same test);
    rewrite delta, !evaluate_positive_app in *; lia.
Qed.

End BoundaryBridge.

Section FixedComponent.
Context (D : look) (xs : list nat) (g : nat) (Xs : list nat) (Z : nat).
Context (K : directed_complex) (related : dc_basis K -> gcell -> Prop).
Context (basis_dec : forall a b : dc_basis K, {a = b} + {a <> b}).
Context (basis_unique : forall b b' G, related b G -> related b' G -> b = b').
Context (generator_unique : forall b G G', related b G -> related b G' -> G = G').
Context (generator_boundary : forall b G, related b G -> generator_boundary_matches D K related b G).
Context (generator_shape : forall b G, related b G -> piece D xs G Xs Z /\ stands D g 0 G).
Context (generator_grade : forall b G, related b G -> dc_degree b = degree D G).
Context (inputs_declared : Forall (fun X => In X xs) Xs) (output_declared : In Z xs).

Local Lemma related_chain_grade n bs z :
  Forall2 related bs z ->
  (Forall (fun b => dc_degree b = n) bs <->
   Forall (fun G => piece D xs G Xs Z /\ degree D G = n /\ stands D g 0 G) z).
Proof.
  induction 1 as [|b G bs z head tail IH].
  - split; constructor.
  - destruct (generator_shape b G head) as [shape gap].
    rewrite !Forall_cons_iff, (generator_grade b G head), IH. tauto.
Qed.

Lemma related_admissible_top_iff k (x y : nu K k) a b c z :
  Forall2 related (proj1_sig x k false) a ->
  Forall2 related (proj1_sig y k false) b ->
  Forall2 related c z ->
  (admissible_top K k (proj1_sig x) (proj1_sig y) c <->
   is_cell D xs g Xs Z (S k) a b z).
Proof.
  intros source target solution.
  assert (balanced :
    (forall test, evaluate (positive_chain c) (boundary_test K test) =
       row K (proj1_sig y) k true test - row K (proj1_sig x) k false test) <->
    Permutation (part D false z ++ a) (part D true z ++ b)).
  { transitivity (forall test, evaluate (positive_chain c) (boundary_test K test) =
       row K (proj1_sig y) k false test - row K (proj1_sig x) k false test).
    - split; intros H test.
      + rewrite (nu_top _ _ _ (proj2_sig y)). apply H.
      + rewrite <- (nu_top _ _ _ (proj2_sig y)). apply H.
    - exact (related_boundary_equation D K related generator_boundary basis_dec basis_unique generator_unique
        c z (proj1_sig x k false) (proj1_sig y k false) a b solution source target). }
  unfold admissible_top, is_cell.
  rewrite (related_chain_grade (S k) c z solution), balanced. tauto.
Qed.

(* Parallelism includes the lower rows that top kernel lists do not encode.
   In particular, the empty top list of an identity cannot specify its base. *)
Theorem related_kernel_filler_iff k (x y : nu K k) a b c z :
  Forall2 related (proj1_sig x k false) a ->
  Forall2 related (proj1_sig y k false) b ->
  Forall2 related c z ->
  ((exists w : nu K (S k), nu_filler K k x y w /\ proj1_sig w (S k) false = c) <->
   parallel_below K k (proj1_sig x) (proj1_sig y) /\ is_cell D xs g Xs Z (S k) a b z).
Proof.
  intros source target solution.
  now rewrite nu_filler_top_iff, (related_admissible_top_iff k x y a b c z).
Qed.

End FixedComponent.

Section ComponentProjection.
Context (D : look) (xs : list nat) (g : nat) (Xs : list nat) (Z n : nat).
Context {C : Type} (K : directed_complex).
Context (realizes : C -> dc_basis K -> gcell -> Prop)
  (decide_component : forall c d : C, {c = d} + {c <> d}).

Local Abbreviation admissible :=
  (fun G => piece D xs G Xs Z /\ degree D G = S n /\ stands D g 0 G).

Context (component_complete : forall G, admissible G -> exists c b, realizes c b G).
Context (component_unique : forall c c' b b' G, realizes c b G -> realizes c' b' G -> c = c').
Context (faces_stay_in_component : forall c b G, realizes c b G ->
  generator_boundary_matches D K (realizes c) b G).

Local Definition located (P : C -> Prop) G := exists c b, P c /\ realizes c b G.

Local Lemma located_chain P c bs z :
  P c -> Forall2 (realizes c) bs z -> Forall (located P) z.
Proof.
  intros value. induction 1 as [|b G bs z head tail IH]; constructor; [now exists c, b|exact IH].
Qed.

Local Lemma located_boundary P z side : Forall (located P) z -> Forall (located P) (part D side z).
Proof.
  induction 1 as [|G z (c & b & in_component & represented) tail IH]; [constructor|].
  rewrite part_cons. apply Forall_app. split; [|exact IH].
  destruct (faces_stay_in_component c b G represented) as (positive & negative & plus & minus & _).
  destruct side.
  - exact (located_chain P c negative _ in_component minus).
  - exact (located_chain P c positive _ in_component plus).
Qed.

Local Lemma rearrange_projected_boundary side z kept other endpoints :
  Permutation z (kept ++ other) ->
  Permutation (part D side z ++ endpoints) ((part D side kept ++ endpoints) ++ part D side other).
Proof.
  intro partition.
  transitivity (part D side (kept ++ other) ++ endpoints).
  - apply Permutation_app_tail. unfold part. now apply Permutation_flat_map.
  - rewrite part_app, <- !app_assoc.
    apply Permutation_app_head, Permutation_app_comm.
Qed.

Theorem kernel_solution_stays_in_component fixed src dst a b z :
  NoDup xs -> pasting D xs ->
  Forall2 (realizes fixed) src a -> Forall2 (realizes fixed) dst b ->
  is_cell D xs g Xs Z (S n) a b z ->
  exists bs, Forall2 (realizes fixed) bs z.
Proof.
  intros distinct pasted source target (_ & _ & formed & balance).
  assert (complete : Forall (fun G => exists c basis, realizes c basis G) z).
  { eapply Forall_impl; [exact component_complete|exact formed]. }
  destruct (partition_related_chain realizes decide_component fixed z complete)
    as (bs & kept & other & selected & discarded & partition).
  assert (formed_other : Forall admissible other).
  { apply (Permutation_Forall partition) in formed.
    now apply Forall_app in formed as [_ formed_other]. }
  assert (projectable : Permutation ((part D false kept ++ a) ++ part D false other)
                                   ((part D true kept ++ b) ++ part D true other)).
  { transitivity (part D false z ++ a).
    - symmetry. now apply rearrange_projected_boundary.
    - transitivity (part D true z ++ b); [exact balance|now apply rearrange_projected_boundary]. }
  assert (inside_kept : Forall (located (eq fixed)) kept) by (eapply located_chain; [reflexivity|exact selected]).
  assert (inside_l : Forall (located (eq fixed)) (part D false kept ++ a)).
  { apply Forall_app. split; [now apply located_boundary|].
    eapply located_chain; [reflexivity|exact source]. }
  assert (inside_r : Forall (located (eq fixed)) (part D true kept ++ b)).
  { apply Forall_app. split; [now apply located_boundary|].
    eapply located_chain; [reflexivity|exact target]. }
  assert (different : forall H, In H ((part D false kept ++ a) ++ (part D true kept ++ b)) ->
      ~ In H (part D false other ++ part D true other)).
  { pose proof (located_boundary (fun c => c <> fixed) other false discarded) as outside_l.
    pose proof (located_boundary (fun c => c <> fixed) other true discarded) as outside_r.
    intros H present absent.
    assert (chosen : Forall (located (eq fixed)) ((part D false kept ++ a) ++ (part D true kept ++ b)))
      by now apply Forall_app.
    assert (unchosen : Forall (located (fun c => c <> fixed)) (part D false other ++ part D true other))
      by now apply Forall_app.
    rewrite Forall_forall in chosen, unchosen.
    destruct (chosen H present) as (c & p & <- & rep_in).
    destruct (unchosen H absent) as (c' & p' & not_fixed & rep_out).
    exact (not_fixed (component_unique c' _ p' p H rep_out rep_in)). }
  destruct (permutation_disjoint_parts gcell_eq_dec _ _ _ _ different projectable) as [_ zero].
  assert (empty : other = []) by (eapply positive_chain_zero_boundary; eassumption).
  subst other. rewrite app_nil_r in partition.
  apply related_chain_preimage. apply Forall_forall. intros G inside.
  apply (Permutation_in G partition) in inside.
  destruct (related_chain_member_right (realizes fixed) bs kept G selected inside)
    as (basis & occurs & related).
  now exists basis.
Qed.

End ComponentProjection.

Local Definition signed_part side (faces : list (bool * gcell)) :=
  map snd (filter (fun p => eqb (fst p) side) faces).

Local Definition signed_occurrence K (related : dc_basis K -> gcell -> Prop)
    (face : bool * gcell) (term : dc_basis K * Z) : Prop :=
  snd term = (if fst face then -1 else 1) /\ related (fst term) (snd face).

Local Lemma aligned_boundary_parts K (related : dc_basis K -> gcell -> Prop) (faces : list (bool * gcell)) (terms : chain (dc_basis K)) :
  Forall2 (signed_occurrence K related) faces terms ->
  exists positive negative,
    Forall2 related positive (signed_part false faces) /\
    Forall2 related negative (signed_part true faces) /\
    forall test, evaluate terms test =
      evaluate (positive_chain positive) test - evaluate (positive_chain negative) test.
Proof.
  induction 1 as [|[side H] [b coeff] faces terms [coefficient represented] tail
    (positive & negative & plus & minus & equation)].
  - exists [], []. repeat split; constructor.
  - cbn [fst snd] in coefficient, represented. subst coeff. destruct side.
    + exists positive, (b :: negative). split; [exact plus|].
      split; [now constructor|]. intro test.
      cbn [evaluate]. rewrite evaluate_positive_cons, equation. ring.
    + exists (b :: positive), negative. split; [now constructor|].
      split; [exact minus|]. intro test.
      cbn [evaluate]. rewrite evaluate_positive_cons, equation. ring.
Qed.

Theorem occurrence_matching_boundary D K (related : dc_basis K -> gcell -> Prop)
    (basis_dec : forall a b : dc_basis K, {a = b} + {a <> b}) b G faces :
  Permutation (boundary D G) faces ->
  Forall2 (signed_occurrence K related) faces (dc_boundary b) ->
  generator_boundary_matches D K related b G.
Proof.
  intros reordered pairs.
  destruct (aligned_boundary_parts K related faces (dc_boundary b) pairs)
    as (positive & negative & plus & minus & equation).
  assert (by_sign : forall side, Permutation (signed_part side faces) (part D side [G])).
  { intros side. unfold signed_part, part. cbn [flat_map]. rewrite app_nil_r.
    apply Permutation_map, permutation_filter. now symmetry. }
  destruct (related_chain_permute_right related _ _ _ plus (by_sign false))
    as (positive' & same_pos & plus').
  destruct (related_chain_permute_right related _ _ _ minus (by_sign true))
    as (negative' & same_neg & minus').
  exists positive', negative'. split; [exact plus'|]. split; [exact minus'|].
  intro test. apply (positive_chain_equiv basis_dec) in same_pos, same_neg.
  rewrite equation, (same_pos test), (same_neg test). reflexivity.
Qed.
