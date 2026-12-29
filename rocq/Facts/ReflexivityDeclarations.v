(* Declaration degrees, bases, and gaps in a generic directed ladder. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ArrowMoveScope ContractionReflexivityTyping ReflexivityTemplate RenamingSyntax.
Import ListNotations.

Lemma lookup_wk_shape m A :
  (all_to (wk_ty m A) <-> all_to A) /\ levels (wk_ty m A) = levels A.
Proof.
  induction A as [|Xs Z|k g A [directed degree] t u]; [now split|now split|].
  change ((k = To /\ all_to (wk_ty m A) <-> k = To /\ all_to A) /\
    S (levels (wk_ty m A)) = S (levels A)).
  now rewrite directed, degree.
Qed.

Local Lemma lookup_wk_gap m A : gap_of (view (wk_ty m A)) = gap_of (view A).
Proof. now destruct A. Qed.

Local Lemma lookup_wk_base m A n o :
  base_of (view A) = base_of (view (reflexivity_map_indices n o)) ->
  base_of (view (wk_ty m A)) = base_of (view (reflexivity_map_indices n (m+o))).
Proof.
  intro base. rewrite <- reflexivity_map_indices_weaken. unfold wk_ty.
  now rewrite !view_ren_base, base.
Qed.

Lemma reflexivity_ladder_lookup_snoc k g A Γ :
  let D := tyat (A :: Γ) in
  let E := tyat (cell k g (wk_ty 2 A) (var 1) (var 0) :: wk_ty 1 A :: A :: Γ) in
  (forall c, E (S (S c)) = wk_ty 2 (D c)) /\
  E 1 = E 2 /\ E 0 = cell k g (E 2) (var 2) (var 1).
Proof.
  cbn zeta. split.
  - intro c. exact (reflexivity_prefix_lookup [_;_] _ c).
  - cbn [tyat nth_error]. rewrite !wk_ty_plus.
    change (wk_ty 3 A = wk_ty 3 A /\
      cell k g (wk_ty 1 (wk_ty 2 A)) (var 2) (var 1) = cell k g (wk_ty 3 A) (var 2) (var 1)).
    now rewrite wk_ty_plus.
Qed.

Lemma reflexivity_ladder_declarations
    (A : list (kind * tm * tm) -> ty) (Γ : list (kind * tm * tm) -> list ty) g n root :
  wk_ty 1 (A []) = reflexivity_map_indices n root ->
  (forall fs k t u, A (fs ++ [(k,t,u)]) :: Γ (fs ++ [(k,t,u)]) =
    cell k g (wk_ty 2 (A fs)) (var 1) (var 0) :: wk_ty 1 (A fs) :: A fs :: Γ fs) ->
  forall fs,
  let D := tyat (A fs :: Γ fs) in let d := length fs in
  (forall c, c < S (2*d) ->
    base_of (view (D c)) = base_of (view (reflexivity_map_indices n (2*d+root))) /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (D c)) /\
    levels (D c) <= d /\ (levels (D c) = d <-> c = 0) /\
    (0 < levels (D c) -> gap_of (view (D c)) = g)) /\
  (forall c, S (2*d) <= c -> D c = wk_ty (2*d) (tyat (A [] :: Γ []) (c-2*d))).
Proof.
  intros initial snoc. induction fs as [|[[k t] u] fs IH] using rev_ind.
  - cbn zeta. split.
    + intros c below. change (c < 1) in below. replace c with 0 by lia.
      change (tyat (A [] :: Γ []) 0) with (wk_ty 1 (A [])).
      rewrite initial. cbn [reflexivity_map_indices view base_of levels all_to length Nat.mul Nat.add].
      repeat split; try lia; auto.
    + intros c _. replace (2 * length []) with 0 by reflexivity. rewrite Nat.sub_0_r.
      unfold wk_ty. now rewrite ren_ty_id.
  - cbn zeta in *. destruct IH as [globe rest].
    rewrite snoc. set (E := tyat (cell k g (wk_ty 2 (A fs)) (var 1) (var 0) ::
      wk_ty 1 (A fs) :: A fs :: Γ fs)).
    set (D := tyat (A fs :: Γ fs)). set (d := length fs).
    fold D d in globe, rest. rewrite length_app. fold d.
    replace (d + length [(k,t,u)]) with (S d) by (cbn [length]; lia).
    destruct (reflexivity_ladder_lookup_snoc k g (A fs) (Γ fs)) as (shift & parallel & tip).
    fold D E in shift, parallel, tip.
    assert (former : forall c, c < S (2*d) ->
      base_of (view (E (S (S c)))) = base_of (view (reflexivity_map_indices n (2*S d+root))) /\
      (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (E (S (S c)))) /\
      levels (E (S (S c))) <= d /\ (levels (E (S (S c))) = d <-> c = 0) /\
      (0 < levels (E (S (S c))) -> gap_of (view (E (S (S c)))) = g)).
    { intros c below. destruct (globe c below) as (base & directed & level & highest & gap).
      rewrite shift, lookup_wk_gap. destruct (lookup_wk_shape 2 (D c)) as [kinds degree].
      rewrite kinds, degree. split; [|exact (conj directed (conj level (conj highest gap)))].
      replace (2*S d+root) with (2+(2*d+root)) by lia. now apply lookup_wk_base. }
    split.
    + intros [|[|c]] below.
      * destruct (former 0 ltac:(lia)) as (base & directed & level & highest & gap).
        rewrite tip. cbn [view base_of all_to levels gap_of]. split; [exact base|].
        split.
        -- rewrite Forall_app. intros [all last]. pose proof (Forall_inv last) as kind.
           cbn in kind. split; [exact kind|now apply directed].
        -- pose proof (Logic.proj2 highest eq_refl). repeat split; lia.
      * rewrite parallel.
        destruct (former 0 ltac:(lia)) as (base & directed & level & highest & gap).
        split; [exact base|]. split.
        -- rewrite Forall_app. now intros [all _]; apply directed.
        -- repeat split; lia.
      * destruct (former c ltac:(lia)) as (base & directed & level & highest & gap).
        split; [exact base|]. split.
        -- rewrite Forall_app. now intros [all _]; apply directed.
        -- repeat split; lia.
    + intros [|[|c]] above; try lia.
      rewrite shift, rest by lia. rewrite wk_ty_plus.
      now replace (2+2*d) with (2*S d) by lia; replace (S (S c) - 2*S d) with (c - 2*d) by lia.
Qed.

Theorem reflexivity_lookup_declarations prefix Xs Z g fs :
  let H := Hom (Some (Xs,Z)) g fs in let D := tyat (prefix ++ reflexivity_context H) in
  let p := length prefix in let o := p + S (2*dim H) in
  (forall c, p <= c < o ->
    base_of (view (D c)) = Some (map var (rev (seq (S o) (length Xs))), var o) /\
    (Forall (fun f : kind * tm * tm => fst (fst f) = To) fs -> all_to (D c)) /\
    levels (D c) <= dim H /\ (levels (D c) = dim H <-> c = p) /\
    (0 < levels (D c) -> gap_of (view (D c)) = g)) /\
  (forall c, o <= c -> D c = star).
Proof.
  cbn zeta. set (F := fun faces => Hom (Some (Xs,Z)) g faces).
  set (A := fun faces => reflexivity_shape_type (F faces)).
  set (Γ := fun faces => reflexivity_shape_context (F faces)).
  set (p := length prefix). set (d := length fs).
  assert (base : wk_ty 1 (A []) = reflexivity_map_indices (length Xs) 1).
  { unfold A, F. rewrite (Logic.proj1 (Logic.proj2 (reflexivity_shape_map_base Xs Z g))).
    now rewrite reflexivity_map_indices_weaken. }
  assert (snoc : forall fs k t u, A (fs ++ [(k,t,u)]) :: Γ (fs ++ [(k,t,u)]) =
    cell k g (wk_ty 2 (A fs)) (var 1) (var 0) :: wk_ty 1 (A fs) :: A fs :: Γ fs).
  { intros faces k t u. exact (reflexivity_context_add_face (F faces) k t u). }
  destruct (reflexivity_ladder_declarations A Γ g (length Xs) 1 base snoc fs) as (globe & rest).
  change (reflexivity_context (F fs)) with (A fs :: Γ fs).
  change (dim (F fs)) with d.
  split.
  - intros c [lower upper]. replace c with (length prefix + (c-p)) by (fold p; lia).
    rewrite !reflexivity_prefix_lookup. fold p.
    destruct (globe (c-p) ltac:(lia)) as (same & directed & degree & highest & gap).
    fold d in same, degree, highest.
    destruct (lookup_wk_shape p (tyat (A fs :: Γ fs) (c-p))) as [kinds graded].
    rewrite kinds, graded, lookup_wk_gap. split.
    + replace (p+S (2*d)) with (p+(2*d+1)) by lia.
      exact (lookup_wk_base p _ (length Xs) (2*d+1) same).
    + split; [exact directed|]. split; [exact degree|]. split; [rewrite highest; lia|exact gap].
  - intros c lower. replace c with (p+(c-p)) by lia.
    change (tyat (prefix ++ (A fs :: Γ fs)) (length prefix + (c-p)) = star).
    pose proof (rest (c-p) ltac:(lia)) as after. fold d in after.
    rewrite reflexivity_prefix_lookup, after.
    assert (outside : tyat (A [] :: Γ []) (c-p-2*d) = star).
    { unfold A, Γ, F. rewrite (Logic.proj1 (reflexivity_shape_map_base Xs Z g)).
      destruct (c-p-2*d) as [|i] eqn:index; [lia|].
      unfold tyat. cbn [nth_error].
      destruct (nth_error (repeat star (S (length Xs))) i) eqn:found; [|reflexivity].
      apply nth_error_In, repeat_spec in found. now subst. }
    now rewrite outside.
Qed.
