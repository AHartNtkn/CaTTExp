From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos NArith FSets.FMapPositive.
From CaTTExp Require GrayDual.
From CaTTExp Require Import Syntax DagTable DagIndexed DagSchedule DagQueryEq
  Pure GraySupport GraySupportFacts OneCellTest.
Import ListNotations.

Definition same_support (X Y : support) := forall w, In w X <-> In w Y.

Lemma same_support_union X Y U V :
  same_support X U -> same_support Y V -> same_support (X ++ Y) (U ++ V).
Proof. intros l r w. now rewrite !in_app_iff, (l w), (r w). Qed.

Lemma support_slot X Y i :
  Forall2 same_support X Y -> same_support (nth i X []) (nth i Y []).
Proof.
  intros related. revert i. induction related; intros [|i]; cbn [nth];
    auto; intros u; reflexivity.
Qed.

Lemma image_tuple_congr X Y w :
  Forall2 same_support X Y -> same_support (image_tuple X w) (image_tuple Y w).
Proof.
  intros related. induction w as [|i w IH]; intros v; [reflexivity|].
  pose proof (support_slot _ _ i related) as slot.
  cbn [image_tuple]. rewrite !GrayDual.product_support_in.
  split; intros (x & y & -> & hx & hy); exists x, y;
    (split; [reflexivity|split; [now apply slot|now apply IH]]).
Qed.

Lemma image_support_congr X Y support :
  Forall2 same_support X Y -> same_support (image_support X support) (image_support Y support).
Proof.
  intros related w. unfold image_support. rewrite !in_flat_map.
  split; intros (u & member & found); exists u; split; try assumption;
    now apply (image_tuple_congr X Y u related w).
Qed.

(* The side condition from the values of the two ends, which are read as sets *)
Lemma only_cell_congr {K} (G : Ctx K) A t u X Y U V : same_support X U -> same_support Y V -> only_cell G A t u X Y = only_cell G A t u U V.
Proof.
  intros l r. destruct A as [|B a b]; [reflexivity|]. unfold only_cell. destruct (endpoints (arr B a b)) as [[[x| | |] [y| | |]]|]; try reflexivity. now apply one_chain_congr.
Qed.
Definition gray_from_support {K} (G : Ctx K) (A : Ty K) (t u : Tm K) X Y := match only_cell G A t u X Y with Some _ => true | None => false end.
Lemma gray_from_support_correct {K} (G : Ctx K) A t u X Y :
  same_support X (top_support t) -> same_support Y (top_support u) ->
  gray_from_support G A t u X Y = gray_side G A t u.
Proof. intros l r. unfold gray_from_support, gray_side, gray_operation. now rewrite (only_cell_congr G A t u _ _ _ _ l r). Qed.

Definition support_cache := PositiveMap.t support.

Section Cache.
Context {K : Type} (index : @indexed K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).

Definition supports_valid (cache : support_cache) :=
  forall id t X, term_at entries id = Some t -> PositiveMap.find id cache = Some X ->
    same_support X (top_support t).

Fixpoint cached_arg_supports (cache : support_cache) args :=
  match args with
  | [] => Some []
  | id :: rest =>
      match cached_arg_supports cache rest, PositiveMap.find id cache with
      | Some tails, Some top => Some (tails ++ [top])
      | _, _ => None
      end
  end.

Lemma cached_arg_supports_valid cache :
  supports_valid cache ->
  forall args s tops, eval_args entries args = Some s ->
    cached_arg_supports cache args = Some tops -> Forall2 same_support tops (sub_tops s).
Proof.
  intros valid args. induction args as [|id args IH]; intros s tops sub lookup;
    cbn [eval_args cached_arg_supports] in *.
  - injection sub as <-. injection lookup as <-. constructor.
  - destruct (term_at entries id) as [t|] eqn:term; try discriminate.
    destruct (eval_args entries args) as [r|] eqn:args_found; try discriminate.
    destruct (cached_arg_supports cache args) as [tails|] eqn:tails_found; try discriminate.
    destruct (PositiveMap.find id cache) as [top|] eqn:top_found; try discriminate.
    injection sub as <-. injection lookup as <-. cbn [sub_tops].
    apply Forall2_app; [exact (IH r tails eq_refl eq_refl)|].
    constructor; [exact (valid _ _ _ term top_found)|constructor].
Qed.

Definition cached_head_top cache D raw_ty :=
  match raw_ty with
  | rstar => Some []
  | rarr B x y =>
      match PositiveMap.find x cache, PositiveMap.find y cache, eval_rty entries B, term_at entries x, term_at entries y with
      | Some xs, Some ys, Some A, Some t, Some u => Some (match only_cell D A t u xs ys with Some c => c | None => [] end)
      | _, _, _, _, _ => None
      end
  end.
Definition head_top {J} (D : Ctx J) (A : Ty J) := match A with star => [] | arr B t u => value_between D B t u end.

Lemma cached_head_top_valid cache D A B X :
  supports_valid cache -> eval_rty entries A = Some B -> cached_head_top cache D A = Some X ->
  X = head_top D B.
Proof.
  intros valid decoded supported.
  destruct A as [|A x y]; [now injection decoded as <-; injection supported as <-|].
  cbn [eval_rty cached_head_top] in *.
  destruct (eval_rty entries A) as [C|] eqn:base; try discriminate.
  destruct (term_at entries x) as [t|] eqn:source; try discriminate.
  destruct (term_at entries y) as [u|] eqn:target; try discriminate.
  injection decoded as <-.
  destruct (PositiveMap.find x cache) as [xs|] eqn:xs_found; try discriminate.
  destruct (PositiveMap.find y cache) as [ys|] eqn:ys_found; try discriminate.
  injection supported as <-. cbn [head_top]. unfold value_between.
  now rewrite (only_cell_congr D C t u _ _ _ _ (valid _ _ _ source xs_found) (valid _ _ _ target ys_found)).
Qed.

Definition compute_support cache id :=
  match PositiveMap.find id raw with
  | Some (item_var i) => Some [[i]]
  | Some (item_coh h args) =>
      match PositiveMap.find h raw with
      | Some (item_head c A) =>
          match ctx_at entries c, cached_arg_supports cache args with
          | Some D, Some tops =>
              match cached_head_top cache D A with
              | Some shape => Some (dedup (image_support tops shape))
              | None => None
              end
          | _, _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Hypothesis consistent : indexed_sound index.

Lemma compute_support_valid cache id t X :
  supports_valid cache -> term_at entries id = Some t -> compute_support cache id = Some X ->
  same_support X (top_support t).
Proof.
  intros valid tm. unfold compute_support.
  destruct (PositiveMap.find id raw) as [[i|h args| |c A|c A]|] eqn:found; try discriminate.
  - intros result. injection result as <-.
    destruct (consistent id (item_var i) found) as (value & entry & computed).
    cbn [eval_item] in computed. injection computed as <-.
    unfold term_at in tm. rewrite entry in tm. now injection tm as <-.
  - destruct (PositiveMap.find h raw) as [[i|h' args'| |c A|c A]|] eqn:head; try discriminate.
    destruct (ctx_at entries c) as [D|] eqn:ctx; try discriminate.
    destruct (cached_arg_supports cache args) as [tops|] eqn:cached_args; try discriminate.
    destruct (cached_head_top cache D A) as [shape|] eqn:cached_top; try discriminate.
    intros result. injection result as <-.
    destruct (consistent h (item_head c A) head) as (hv & lookup_h & computed_head).
    cbn [eval_item] in computed_head. rewrite ctx in computed_head.
    destruct (eval_rty entries A) as [B|] eqn:ty; try discriminate.
    injection computed_head as <-.
    destruct (consistent id (item_coh h args) found) as (value & entry & computed).
    cbn [eval_item] in computed. rewrite lookup_h in computed.
    destruct (eval_args entries args) as [s|] eqn:sub; try discriminate.
    injection computed as <-. unfold term_at in tm. rewrite entry in tm. injection tm as <-.
    pose proof (cached_head_top_valid cache D A B shape valid ty cached_top) as shape_eq.
    subst shape.
    pose proof (cached_arg_supports_valid cache valid args s tops sub cached_args) as related.
    intros w. rewrite dedup_in, (image_support_congr tops (sub_tops s) _ related w).
    destruct B as [|B x y].
    + reflexivity.
    + reflexivity.
Qed.

Fixpoint build_support_cache cache id count :=
  match count with
  | O => cache
  | S rest =>
      let next := match compute_support cache id with
                  | Some X => PositiveMap.add id X cache
                  | None => cache
                  end in
      build_support_cache next (Pos.succ id) rest
  end.

Lemma build_support_cache_valid count id cache :
  supports_valid cache -> supports_valid (build_support_cache cache id count).
Proof.
  revert id cache. induction count as [|rest IH]; intros id cache valid; [exact valid|].
  cbn [build_support_cache].
  destruct (compute_support cache id) as [xs|] eqn:computed; [|now apply IH].
  apply IH. intros n t ys term found. destruct (Pos.eq_dec n id) as [<-|different].
  - rewrite PositiveMap.gss in found. injection found as <-.
    exact (compute_support_valid cache n t xs valid term computed).
  - rewrite PositiveMap.gso in found by congruence. exact (valid n t ys term found).
Qed.

Definition support_index count := build_support_cache (PositiveMap.empty _) 1%positive count.

Lemma support_index_valid count : supports_valid (support_index count).
Proof.
  apply build_support_cache_valid. intros id t X _ absent.
  rewrite PositiveMap.gempty in absent. discriminate.
Qed.

Definition cached_gray_side cache c A :=
  match ctx_at entries c, A with
  | Some D, rarr B x y =>
      match PositiveMap.find x cache, PositiveMap.find y cache, eval_rty entries B, term_at entries x, term_at entries y with
      | Some xs, Some ys, Some T, Some t, Some u => gray_from_support D T t u xs ys
      | _, _, _, _, _ => false
      end
  | _, _ => false
  end.

Lemma cached_gray_side_sound count c A D B t u :
  ctx_at entries c = Some D -> eval_rty entries A = Some (arr B t u) ->
  cached_gray_side (support_index count) c A = true -> gray_side D B t u = true.
Proof.
  intros ctx ty. unfold cached_gray_side. rewrite ctx.
  destruct A as [|A x y]; try discriminate. cbn [eval_rty] in ty.
  destruct (eval_rty entries A) as [T|] eqn:base; try discriminate.
  destruct (term_at entries x) as [p|] eqn:source; try discriminate.
  destruct (term_at entries y) as [q|] eqn:target; try discriminate.
  injection ty as <- <- <-.
  destruct (PositiveMap.find x (support_index count)) as [xs|] eqn:src_cache; try discriminate.
  destruct (PositiveMap.find y (support_index count)) as [ys|] eqn:tgt_cache; try discriminate.
  pose proof (support_index_valid count) as valid.
  now rewrite gray_from_support_correct; [|exact (valid _ _ _ source src_cache)|exact (valid _ _ _ target tgt_cache)].
Qed.
End Cache.

Definition gray_hint count (index : @indexed Empty_set) :=
  let cache := support_index index count in
  cached_gray_side index cache.

Definition gray_hint_sound count (index : @indexed Empty_set) c A D B t u ok :=
  cached_gray_side_sound index ok count c A D B t u.

Definition check_scheduled_gray := check_scheduled_with pure gray_side gray_hint.
Definition check_scheduled_gray_sound :=
  check_scheduled_with_sound pure gray_side gray_hint gray_hint_sound.
Definition check_external_gray := check_external_with pure gray_side gray_hint.
Definition check_external_gray_sound :=
  check_external_with_sound pure gray_side gray_hint gray_hint_sound.
