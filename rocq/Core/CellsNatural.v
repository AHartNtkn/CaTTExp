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
(* The source of a map whose cells are in a middle gap is a list ⟪S₁ … S_m⟫ (Cells.v's
   middle_source). The map reads such sources as lists, with the same head, and keeps
   the head at the generic arguments *)
Hypothesis mid_map : forall B t g, middle_source (map_ty m B) (map_tm m t) g =
  option_map (fun kl => (fst kl, map_sub m (snd kl))) (middle_source B t g).
Hypothesis mid_ids : forall B t g k l, middle_source B t g = Some (k, l) ->
  map_tm m (former k d_nil (ids (sub_len l))) = former k d_nil (ids (sub_len l)).
Lemma map_stars n : map_ctx m (fold_left extend (repeat star n) empty) = fold_left extend (repeat star n) empty.
Proof.
  enough (e : forall G, map_ctx m (fold_left extend (repeat star n) G) = fold_left extend (repeat star n) (map_ctx m G)) by apply e.
  induction n as [|n IH]; intros G; [reflexivity|]. cbn [repeat fold_left]. rewrite IH. reflexivity.
Qed.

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
Lemma map_sphere A : sphere (map_ty m A) = (map_ctx m (poles A), map_ty m (generic A), map_sub m (boundary A)).
Proof.
  unfold poles, generic, boundary. induction A as [|B IH t u [|[|g]]|B IH t u]; [reflexivity|..].
  1: rewrite e8. 2,3: rewrite e8g. 4: rewrite e9.
  3: { cbn [map_ty sphere]. pose proof (mid_map B t (S (S g))) as mm. destruct (middle_pair B t) as [[k l]|] eqn:ms; cbn [option_map fst snd] in mm |- *.
       - rewrite mm. assert (ids_kept := mid_ids B t (S (S g)) k l ms). rewrite map_sub_len, map_stars; step_map. now rewrite ids_kept.
       - rewrite mm. rewrite IH; destruct (sphere B) as [[P H] s]; cbn [fst snd]; step_map; now rewrite map_len. }
  all: cbn [map_ty sphere]; rewrite IH; destruct (sphere B) as [[P H] s]; cbn [fst snd]; step_map; now rewrite map_len.
Qed.
Lemma map_poles A : poles (map_ty m A) = map_ctx m (poles A). Proof. unfold poles at 1. now rewrite map_sphere. Qed.
Lemma map_generic A : generic (map_ty m A) = map_ty m (generic A). Proof. unfold generic at 1. now rewrite map_sphere. Qed.
Lemma map_boundary A : boundary (map_ty m A) = map_sub m (boundary A). Proof. unfold boundary at 1. now rewrite map_sphere. Qed.
Lemma boundary_len A : sub_len (@boundary K A) = len (poles A).
Proof.
  unfold boundary, poles. induction A as [|B IH t u g|B IH t u]; cbn [sphere]; auto.
  - destruct (middle_source B t g) as [[k l]|]; [cbn [fst snd sub_len]; now rewrite len_fold_stars|].
    destruct (sphere B) as [[P H] s]; cbn in *; congruence.
  - destruct (sphere B) as [[P H] s]; cbn in *; congruence.
Qed.
Lemma generic_twice A : generic (generic A) = @generic K A /\ poles (generic A) = @poles K A.
Proof.
  unfold generic, poles. induction A as [|B IH t u g|B IH t u]; cbn [sphere]; [now split|..].
  - destruct (middle_source B t g) as [[k l]|] eqn:ms.
    + apply middle_some in ms as (-> & -> & lg). cbn [fst snd sphere]. rewrite (middle_at k (ids (sub_len l)) u g lg). cbn [fst snd]. rewrite sub_len_ids. now split.
    + destruct (sphere B) as [[P G] s]; cbn [fst snd] in *.
      assert (mG : middle_source G (var (len P)) g = None) by apply middle_var. cbn [sphere]. rewrite mG.
      destruct (sphere G) as [[P' G'] s']; cbn [fst snd] in *; destruct IH as [-> ->]; now split.
  - destruct (sphere B) as [[P G] s]; cbn [fst snd] in *; cbn [sphere]; destruct (sphere G) as [[P' G'] s']; cbn [fst snd] in *;
    destruct IH as [-> ->]; now split.
Qed.

Lemma map_then A x y z p q : map_tm m (then_ A x y z p q) =
  then_ (map_ty m A) (map_tm m x) (map_tm m y) (map_tm m z) (map_tm m p) (map_tm m q).
Proof. unfold then_, then_ctx. step_map. now rewrite map_poles, map_generic, map_boundary, map_len. Qed.
Lemma map_unit A x : map_tm m (unit_ A x) = unit_ (map_ty m A) (map_tm m x).
Proof. unfold unit_. step_map. now rewrite map_poles, map_generic, map_boundary, map_len. Qed.

#[local] Opaque then_ unit_.
Lemma map_data_ctx G : map_ctx m (data_ctx G) = data_ctx (map_ty m G).
Proof. unfold data_ctx. step_map. rewrite !map_then, !map_unit, map_poles, map_len. step_map. reflexivity. Qed.

End Natural.
