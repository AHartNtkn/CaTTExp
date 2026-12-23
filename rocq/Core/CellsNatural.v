(* A map of tables that keeps directions and coherences commutes with the shapes
   of Core/Cells.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Pure Core.Maps.
Import ListNotations.

Section Natural.
Context {K : Type}.
Context (m : @table_map K K).
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.

(* One step of the map *)
Let e1 : map_data m d_nil = d_nil := eq_refl.
Let e2 G ms d : map_data m (d_ctx G ms d) = d_ctx (map_ctx m G) ms (map_data m d) := eq_refl.
Let e3 A d : map_data m (d_ty A d) = d_ty (map_ty m A) (map_data m d) := eq_refl.
Let e4 t d : map_data m (d_tm t d) = d_tm (map_tm m t) (map_data m d) := eq_refl.
Let e5 G A : map_ctx m (extend G A) = extend (map_ctx m G) (map_ty m A) := eq_refl.
Let e6 : map_ctx m empty = empty := eq_refl.
Let e7 : map_ty m star = star := eq_refl.
Let e8 A t u : map_ty m (arr A t u) = arr (map_ty m A) (map_tm m t) (map_tm m u).
Proof. cbn [map_ty]. now rewrite kept. Qed.
Let e8g A t u g : map_ty m (arrg A t u (S g)) = arrg (map_ty m A) (map_tm m t) (map_tm m u) (S g).
Proof. cbn [map_ty]. now rewrite kept. Qed.
Let e9 A t u : map_ty m (eqv A t u) = eqv (map_ty m A) (map_tm m t) (map_tm m u).
Proof. cbn [map_ty]. now rewrite kept. Qed.
Let e10 i : map_tm m (var i) = var i := eq_refl.
Let e11 D A s : map_tm m (coh D A s) = coh (map_ctx m D) (map_ty m A) (map_sub m s).
Proof. apply to_coherence. Qed.
Let e12 s t : map_sub m (sub_extend s t) = sub_extend (map_sub m s) (map_tm m t) := eq_refl.
Let e13 : map_sub m sub_empty = sub_empty := eq_refl.
Let e14 D A : map_premise m (is_ty D A) = is_ty (map_ctx m D) (map_ty m A) := eq_refl.
Let e15 D t A : map_premise m (is_tm D t A) = is_tm (map_ctx m D) (map_tm m t) (map_ty m A) := eq_refl.
Ltac step_map := repeat progress rewrite ?e1, ?e2, ?e3, ?e4, ?e5, ?e6, ?e7, ?e8, ?e8g, ?e9, ?e10, ?e11, ?e12, ?e13, ?e14, ?e15.
Lemma e8a A t u g : map_ty m (arrg A t u g) = arrg (map_ty m A) (map_tm m t) (map_tm m u) g.
Proof. destruct g; [apply e8|apply e8g]. Qed.
Lemma map_stars n G : map_ctx m (fold_left extend (repeat star n) G) = fold_left extend (repeat star n) (map_ctx m G).
Proof. revert G. induction n as [|n IH]; intros G; [reflexivity|]. cbn [repeat fold_left]. now rewrite IH. Qed.
(* The map takes a source that sphere_at reads as a list to a list over the same
   inputs (variables and coherences are kept by any map) *)
Definition plain_src (t : Tm K) : Prop := match t with
  | former k ix l => exists k' ix', forall l', sub_len l' = sub_len l -> map_tm m (former k ix l') = former k' ix' (map_sub m l')
  | _ => True end.
Lemma map_star_iff B : map_ty m B = star <-> B = star.
Proof. destruct B as [|B t u g|B t u]; [tauto|rewrite e8a|rewrite e9]; split; discriminate. Qed.
Lemma map_sphere_at mid A : Forall plain_src (mid_srcs_at mid A) ->
  sphere_at mid (map_ty m A) = (map_ctx m (fst (fst (sphere_at mid A))), map_ty m (snd (fst (sphere_at mid A))), map_sub m (snd (sphere_at mid A))).
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid hs; [reflexivity|..].
  - rewrite e8a. destruct (sumbool_of_bool (mid && is_star B)) as [ms|ms].
    + apply andb_true_iff in ms as [-> sB]. destruct B; try discriminate. cbn [mid_srcs_at] in hs. inversion hs as [|? ? pt _]; subst.
      assert (nf : forall (t0 u0 : Tm K), is_former t0 = false -> sphere_at true (arrg star t0 u0 g) = (extend (extend empty star) star, arrg star (var 0) (var 1) g, sub_extend (sub_extend sub_empty t0) u0))
        by (intros t0 u0 f; rewrite sphere_step by (intros (_ & _ & e); congruence); reflexivity).
      destruct t as [i|D A0 r|k ix l]; [rewrite e10|rewrite e11|].
      1,2: rewrite !nf by reflexivity; cbn [fst snd]; step_map; rewrite ?e8a; step_map; reflexivity.
      destruct pt as (k' & ix' & e). rewrite (e l eq_refl). cbn [sphere_at fst snd]. rewrite map_stars, map_sub_len, e8a, e, map_ids by apply sub_len_ids. step_map. reflexivity.
    + assert (nm : ~ (mid = true /\ B = star)) by (intros [-> ->]; discriminate).
      rewrite (sphere_step mid (map_ty m B)), (sphere_step mid B) by (intros (f1 & f2 & _); apply nm; split; [exact f1|]; try exact f2; now apply map_star_iff).
      rewrite (mid_srcs_step mid B t u g nm) in hs. specialize (IH _ hs). rewrite IH.
      destruct (sphere_at _ B) as [[P H] r]. cbn [fst snd]. step_map. rewrite e8a. step_map. now rewrite map_len.
  - cbn [mid_srcs_at] in hs. rewrite e9. cbn [sphere_at]. rewrite (IH _ hs). destruct (sphere_at mid B) as [[P H] r]. cbn [fst snd]. step_map. now rewrite map_len.
Qed.
Lemma map_sphere A : Forall plain_src (mid_srcs_at false A) -> sphere (map_ty m A) = (map_ctx m (poles A), map_ty m (generic A), map_sub m (boundary A)).
Proof. apply map_sphere_at. Qed.
(* A former that the map keeps over its own variables, it keeps over any arguments *)
Lemma former_fixed k ix n l : map_tm m (former k ix (ids n)) = former k ix (ids n) -> sub_len l = n ->
  map_tm m (former k ix l) = former k ix (map_sub m l).
Proof.
  change (map_tm m (former k ix ?s)) with (put_tm (tm_image m k ix (map_data m ix)) (map_sub m s)). rewrite map_ids. unfold put_tm.
  destruct (tm_image m k ix (map_data m ix)) as [[n' t]|]; [|discriminate]. rewrite ids_len.
  destruct (Nat.eqb n n' && tm_in n' t) eqn:e; [|discriminate]. apply andb_true_iff in e as [f1 f2]. apply Nat.eqb_eq in f1. subst n'.
  rewrite (proj1 (proj2 (subst_ids n))). intros -> L. subst n. rewrite f2. rewrite map_sub_len, Nat.eqb_refl. cbn [andb subst_tm].
  rewrite <- (map_sub_len m l), compose_ids. reflexivity.
Qed.
(* A map that fixes the generic type fixes the poles, and keeps each list *)
Lemma fixed_generic_at mid A : map_ty m (snd (fst (sphere_at mid A))) = snd (fst (sphere_at mid A)) ->
  Forall plain_src (mid_srcs_at mid A) /\ map_ctx m (fst (fst (sphere_at mid A))) = fst (fst (sphere_at mid A)).
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [intros _; split; [constructor|reflexivity]|..].
  - destruct (sumbool_of_bool (mid && is_star B)) as [ms|ms].
    + apply andb_true_iff in ms as [-> sB]. destruct B; try discriminate. cbn [mid_srcs_at].
      destruct t as [i|D A0 r|k ix l].
      1,2: rewrite sphere_step by (intros (_ & _ & e); discriminate); cbn [sphere_at fst snd]; intros _; split; [constructor; [exact I|constructor]|reflexivity].
      cbn [sphere_at fst snd]. rewrite e8a. intros e. injection e as e. split; [|now rewrite map_stars].
      constructor; [|constructor]. exists k, ix. intros l' L. apply (former_fixed k ix (sub_len l)); [exact e|exact L].
    + assert (nm : ~ (mid = true /\ B = star)) by (intros [-> ->]; discriminate).
      rewrite (sphere_step mid B t u g) by (intros (f1 & f2 & _); tauto). rewrite (mid_srcs_step mid B t u g nm).
      specialize (IH (match g with S (S _) => true | _ => mid end)). destruct (sphere_at _ B) as [[P G] r]. cbn [fst snd] in *.
      rewrite e8a. intros e. injection e as eG. destruct (IH eG) as [h1 h2]. split; [exact h1|]. step_map. now rewrite h2, eG.
  - cbn [mid_srcs_at sphere_at]. specialize (IH mid). destruct (sphere_at mid B) as [[P G] r]. cbn [fst snd] in *.
    rewrite e9. intros e. injection e as eG. destruct (IH eG) as [h1 h2]. split; [exact h1|]. step_map. now rewrite h2, eG.
Qed.
Definition plain_lists A := Forall plain_src (mid_srcs_at false A).
Lemma low_plain A : low_gaps A = true -> plain_lists A. Proof. intros h. unfold plain_lists. rewrite (low_mid_srcs A h). constructor. Qed.
Lemma fixed_plain A : map_ty m (generic A) = generic A -> plain_lists A. Proof. intros e. exact (proj1 (fixed_generic_at false A e)). Qed.
Lemma fixed_poles A : map_ty m (generic A) = generic A -> map_ctx m (poles A) = poles A. Proof. intros e. exact (proj2 (fixed_generic_at false A e)). Qed.
(* With every gap the first or the last, the generic type is built of variables, so every map fixes it *)
Lemma low_fixed A : low_gaps A = true -> map_ctx m (poles A) = poles A /\ map_ty m (generic A) = generic A.
Proof.
  unfold poles, generic. induction A as [|B IH t u [|[|g]]|B IH t u]; cbn [low_gaps]; intros h; [now split|..]; try (apply andb_true_iff in h as [h0 h]; try discriminate h0); cbn [sphere_at];
    destruct (IH h) as [p g']; destruct (sphere B) as [[P G] r]; cbn [fst snd] in *; rewrite ?e8a, ?e9; step_map; rewrite ?p, ?g'; split; reflexivity.
Qed.
Lemma map_poles A : plain_lists A -> poles (map_ty m A) = map_ctx m (poles A). Proof. intros h. unfold poles at 1. now rewrite map_sphere. Qed.
Lemma map_generic A : plain_lists A -> generic (map_ty m A) = map_ty m (generic A). Proof. intros h. unfold generic at 1. now rewrite map_sphere. Qed.
Lemma map_boundary A : plain_lists A -> boundary (map_ty m A) = map_sub m (boundary A). Proof. intros h. unfold boundary at 1. now rewrite map_sphere. Qed.
Lemma boundary_len A : sub_len (@boundary K A) = len (poles A). Proof. apply boundary_len_at. Qed.
Lemma generic_twice A : generic (generic A) = @generic K A /\ poles (generic A) = @poles K A.
Proof. unfold generic, poles. pose proof (sphere_idem_at false A) as e. destruct (sphere A) as [[P G] r]. cbn [fst snd]. now rewrite e. Qed.

Lemma map_then A x y z p q : plain_lists A -> map_tm m (then_ A x y z p q) =
  then_ (map_ty m A) (map_tm m x) (map_tm m y) (map_tm m z) (map_tm m p) (map_tm m q).
Proof. intros h. unfold then_, then_ctx. step_map. now rewrite map_poles, map_generic, map_boundary, map_len. Qed.
Lemma map_unit A x : plain_lists A -> map_tm m (unit_ A x) = unit_ (map_ty m A) (map_tm m x).
Proof. intros h. unfold unit_. step_map. now rewrite map_poles, map_generic, map_boundary, map_len. Qed.

#[local] Opaque then_ unit_.
Lemma map_data_ctx G : plain_lists G -> map_ctx m (data_ctx G) = data_ctx (map_ty m G).
Proof. intros h. unfold data_ctx. step_map. rewrite !map_then, !map_unit, map_poles, map_len by exact h. step_map. reflexivity. Qed.

End Natural.
