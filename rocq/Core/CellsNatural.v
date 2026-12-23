(* The rules for ≡ do not see definitions: a row computed from mapped data is
   the mapped row (Core/Definitions.v, [natural]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Pure Core.Maps.
Import ListNotations.
#[local] Arguments refl : simpl never. #[local] Arguments ind : simpl never. #[local] Arguments bar : simpl never.
#[local] Arguments at_base : simpl never. #[local] Arguments coh_path : simpl never.

Section Natural.
Context {K : Type} (cell : cell_name -> K) (eq_name : K -> K -> bool) (case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Hypothesis name_refl : forall k, eq_name k k = true.
Hypothesis name_sound : forall k l, eq_name k l = true -> k = l.
Local Notation rows := (cell_rows cell eq_name case).
Context (m : @table_map K K).
Hypothesis kept : forall n, reverse m n = false.
Hypothesis to_coherence : forall D0 A0 D A s, coh_image m D0 A0 D A s = coh D A s.
Hypothesis cell_image : forall c ix r, rows c ix = Some r ->
  tm_image m (cell c) ix = Some (len (arity r), former (cell c) ix (ids (len (arity r)))).
(* A declared type goes to a declared type. *)
Hypothesis type_image : forall k ix n A, ty_image m k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
Hypothesis same_case : forall D A t u, deep_ctx D = true -> deep_ty (arr A t u) = true ->
  case (map_ctx m D) (map_ty m A) (map_tm m t) (map_tm m u) = case D A t u.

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
Let e9 A t u : map_ty m (eqv A t u) = eqv (map_ty m A) (map_tm m t) (map_tm m u) := eq_refl.
Let e10 i : map_tm m (var i) = var i := eq_refl.
Let e11 D A s : map_tm m (coh D A s) = coh (map_ctx m D) (map_ty m A) (map_sub m s).
Proof. apply to_coherence. Qed.
Let e12 s t : map_sub m (sub_extend s t) = sub_extend (map_sub m s) (map_tm m t) := eq_refl.
Let e13 : map_sub m sub_empty = sub_empty := eq_refl.
Let e14 D A : map_premise m (is_ty D A) = is_ty (map_ctx m D) (map_ty m A) := eq_refl.
Let e15 D t A : map_premise m (is_tm D t A) = is_tm (map_ctx m D) (map_tm m t) (map_ty m A) := eq_refl.
Ltac step_map := repeat progress rewrite ?e1, ?e2, ?e3, ?e4, ?e5, ?e6, ?e7, ?e8, ?e9, ?e10, ?e11, ?e12, ?e13, ?e14, ?e15.
Lemma declared k ix s : map_ty m (tformer k ix s) = star \/ exists l iy r, map_ty m (tformer k ix s) = tformer l iy r.
Proof.
  change (map_ty m (tformer k ix s)) with (put_ty (ty_image m k (map_data m ix)) (map_sub m s)).
  destruct (ty_image m k (map_data m ix)) as [[n A]|] eqn:e; [|now left]. cbn [put_ty].
  destruct (Nat.eqb (sub_len (map_sub m s)) n && ty_in n A); [|now left]. right.
  destruct (type_image _ _ _ _ e) as [l [iy [r ->]]]. cbn. eauto.
Qed.
Lemma map_sphere A : sphere (map_ty m A) = (map_ctx m (poles A), map_ty m (generic A), map_sub m (boundary A)).
Proof.
  unfold poles, generic, boundary. induction A as [|B IH t u|B IH t u|k ix s]; [reflexivity|..].
  1: rewrite e8.
  1,2: cbn [map_ty sphere]; rewrite IH; destruct (sphere B) as [[P H] s]; cbn [fst snd]; step_map; now rewrite map_len.
  destruct (declared k ix s) as [->|[l [iy [r ->]]]]; reflexivity.
Qed.
Lemma map_poles A : poles (map_ty m A) = map_ctx m (poles A). Proof. unfold poles at 1. now rewrite map_sphere. Qed.
Lemma map_generic A : generic (map_ty m A) = map_ty m (generic A). Proof. unfold generic at 1. now rewrite map_sphere. Qed.
Lemma map_boundary A : boundary (map_ty m A) = map_sub m (boundary A). Proof. unfold boundary at 1. now rewrite map_sphere. Qed.
Lemma boundary_len A : sub_len (@boundary K A) = len (poles A).
Proof. unfold boundary, poles. induction A as [|B IH t u|B IH t u|]; cbn; auto; destruct (sphere B) as [[P H] s]; cbn in *; congruence. Qed.
Lemma generic_twice A : generic (generic A) = @generic K A /\ poles (generic A) = @poles K A.
Proof.
  unfold generic, poles. induction A as [|B IH t u|B IH t u|k ix s]; cbn [sphere]; [now split| | |now split].
  1,2: destruct (sphere B) as [[P G] s]; cbn [fst snd] in *; cbn [sphere]; destruct (sphere G) as [[P' G'] s']; cbn [fst snd] in *;
    destruct IH as [-> ->]; now split.
Qed.
Lemma generic_cells A : of_cells (@generic K A) = true.
Proof. unfold generic. destruct A as [|B t u|B t u|]; cbn; try reflexivity; now destruct (sphere B) as [[? ?] ?]. Qed.

Lemma map_then A x y z p q : map_tm m (then_ A x y z p q) =
  then_ (map_ty m A) (map_tm m x) (map_tm m y) (map_tm m z) (map_tm m p) (map_tm m q).
Proof. unfold then_, then_ctx. step_map. now rewrite map_poles, map_generic, map_boundary, map_len. Qed.
Lemma map_unit A x : map_tm m (unit_ A x) = unit_ (map_ty m A) (map_tm m x).
Proof. unfold unit_. step_map. now rewrite map_poles, map_generic, map_boundary, map_len. Qed.

(* A former whose row exists goes to itself. *)
Lemma map_former c ix s r : rows c (map_data m ix) = Some r -> sub_len s = len (arity r) ->
  map_tm m (former (cell c) ix s) = former (cell c) (map_data m ix) (map_sub m s).
Proof.
  intros found length. change (map_tm m (former (cell c) ix s)) with (put_tm (tm_image m (cell c) (map_data m ix)) (map_sub m s)). rewrite (cell_image _ _ _ found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.
Lemma eq_ty_refl A : eqb_ty K eq_name A A = true. Proof. apply (eqb_refl K eq_name name_refl). Qed.
Lemma map_refl A a : of_cells A = true -> map_tm m (refl cell A a) = refl cell (map_ty m A) (map_tm m a).
Proof.
  intros cells. unfold refl. erewrite map_former.
  - cbn. now rewrite map_generic, map_boundary.
  - step_map. cbn [cell_rows]. rewrite <- map_generic, (proj1 (generic_twice _)), eq_ty_refl. reflexivity.
  - cbn. now rewrite boundary_len, (proj2 (generic_twice _)), map_poles, map_len.
Qed.
Lemma map_motive P B a : map_ctx m (motive_ctx P B a) = motive_ctx (map_ctx m P) (map_ty m B) (map_tm m a).
Proof. unfold motive_ctx. cbn. now rewrite map_len. Qed.
Lemma map_at_base P B a A : of_cells B = true ->
  map_ty m (at_base cell P B a A) = at_base cell (map_ctx m P) (map_ty m B) (map_tm m a) (map_ty m A).
Proof. intros cells. unfold at_base. rewrite map_subst. cbn. now rewrite map_ids, map_len, map_refl. Qed.
Lemma map_ind P B a A s d b c : is_star (map_ty m A) = false -> of_cells B = true -> sub_len s = len P ->
  map_tm m (ind cell P B a A s d b c) =
  ind cell (map_ctx m P) (map_ty m B) (map_tm m a) (map_ty m A) (map_sub m s) (map_tm m d) (map_tm m b) (map_tm m c).
Proof.
  intros proper cells length. unfold ind. erewrite map_former; [reflexivity|..].
  - unfold ind_ix. step_map. cbn [cell_rows]. rewrite proper, map_cells by exact cells. reflexivity.
  - cbn. now rewrite map_len, length.
Qed.
Lemma map_bar A a b c : map_tm m (bar cell A a b c) = bar cell (map_ty m A) (map_tm m a) (map_tm m b) (map_tm m c).
Proof.
  unfold bar. rewrite map_ind; [|now rewrite e8|apply generic_cells|cbn; now rewrite boundary_len].
  rewrite map_unit. step_map. now rewrite map_generic, map_poles, map_boundary, map_len.
Qed.
#[local] Opaque then_ unit_.
Lemma map_data_ctx G : map_ctx m (data_ctx G) = data_ctx (map_ty m G).
Proof. unfold data_ctx. step_map. rewrite !map_then, !map_unit, map_poles, map_len. step_map. reflexivity. Qed.

#[local] Opaque refl ind bar at_base.
Theorem cells_natural c ix r : rows c ix = Some r ->
  (* what is typed among the premises: a motive does not become ⋆, and a coherence is pure *)
  (forall P A, In (is_ty P A) (premises r) -> is_star A = false -> is_star (map_ty m A) = false) ->
  (forall D E B t u s, In (is_tm E (coh D (arr B t u) s) (arr B t u)) (premises r) -> deep_ctx D = true /\ deep_ty (arr B t u) = true) ->
  rows c (map_data m ix) = Some (map_row m r).
Proof.
  intros found proper pure. destruct c as [|co|co|co]; cbn [cell_rows] in found.
  - destruct ix as [| |H []| |]; try discriminate. destruct (eqb_ty K eq_name (generic H) H) eqn:e; [|discriminate]. injection found as <-.
    apply (eqb_sound K eq_name name_sound) in e. step_map. cbn [cell_rows]. rewrite map_generic, e, eq_ty_refl. unfold map_row. cbn. now rewrite map_poles, map_len.
  - destruct ix as [|P [] [| |B [| | |a [| |A []| |]|]| |]| | |]; try discriminate.
    destruct (is_star A || negb (of_cells B)) eqn:e; [discriminate|]. apply orb_false_iff in e as [star_ cells]. apply negb_false_iff in cells.
    assert (star' : is_star (map_ty m A) = false).
    { apply (proper (motive_ctx P B a) A); [|exact star_]. destruct co; [destruct (of_cells A); [|discriminate]|]; injection found as <-; cbn; auto. }
    step_map. cbn [cell_rows]. rewrite star', (map_cells m B cells). cbn [negb orb]. destruct co.
    + destruct (of_cells A) eqn:cellsA; [|discriminate]. injection found as <-. rewrite (map_cells m A cellsA). unfold map_row. cbn [premises arity result map].
      step_map. rewrite map_motive, map_at_base, map_ind, map_refl, map_ids, map_len by (auto; now rewrite ids_len). reflexivity.
    + injection found as <-. unfold map_row. cbn [premises arity result map]. step_map.
      rewrite map_motive, map_at_base, map_subst, map_len by exact cells. step_map. now rewrite map_ids.
  - destruct ix as [| |H []| |]; try discriminate. destruct (eqb_ty K eq_name (generic H) H) eqn:e; [|discriminate]. cbn [andb] in found.
    destruct (has_arrows H) eqn:shape; [|discriminate]. injection found as <-.
    apply (eqb_sound K eq_name name_sound) in e. step_map. cbn [cell_rows]. rewrite map_generic, e, eq_ty_refl, (map_arrows m H shape). cbn [andb].
    unfold map_row. cbn [premises arity result map]. step_map. rewrite map_data_ctx, map_poles, map_len.
    destruct co; step_map; [|reflexivity]. rewrite map_bar. step_map. erewrite map_former.
    + rewrite map_ids. step_map. reflexivity.
    + step_map. cbn [cell_rows]. rewrite map_generic, e, eq_ty_refl, (map_arrows m H shape). reflexivity.
    + cbn. rewrite ids_len, map_poles, map_len. lia.
  - destruct ix as [|D [] [| |[|B t u| |] []| |]| | |]; try discriminate.
    destruct (case D B t u) eqn:e; [|discriminate]. injection found as <-.
    destruct (pure D D B t u (ids (len D))) as [pc pt]; [cbn; auto|]. step_map. cbn [cell_rows]. rewrite (same_case D B t u pc pt), e.
    unfold map_row. cbn [premises arity result map]. step_map. rewrite map_ids, map_len.
    destruct co; step_map; [|reflexivity]. rewrite map_bar. unfold coh_path. erewrite map_former.
    + rewrite map_ids. step_map. reflexivity.
    + step_map. cbn [cell_rows]. rewrite (same_case D B t u pc pt), e. reflexivity.
    + cbn. now rewrite ids_len, map_len.
Qed.
End Natural.
