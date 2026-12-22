From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos NArith FSets.FMapPositive.
From CaTTExp Require Import Syntax DagTable DagIndexed DagSchedule DagQueryEq
  Pure GraySupport GraySupportFacts GraySymbolicRule.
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
  cbn [image_tuple]. rewrite !in_product.
  split; intros (x & y & hx & hy & ->); exists x, y;
    (split; [now apply slot|split; [now apply IH|reflexivity]]).
Qed.

Lemma image_support_congr X Y support :
  Forall2 same_support X Y -> same_support (image_support X support) (image_support Y support).
Proof.
  intros related w. unfold image_support. rewrite !in_flat_map.
  split; intros (u & member & found); exists u; split; try assumption;
    now apply (image_tuple_congr X Y u related w).
Qed.

Lemma support_eqb_congr X Y U V :
  same_support X U -> same_support Y V -> support_eqb X Y = support_eqb U V.
Proof.
  intros l r. apply eq_true_iff_eq. rewrite !support_eqb_spec.
  split; intros eq w; [rewrite <- (l w), <- (r w)|rewrite (l w), (r w)]; apply eq.
Qed.

Lemma coherence_support_congr {K} (G : Ctx K) A X Y U V :
  same_support X U -> same_support Y V ->
  coherence_case G A X Y = coherence_case G A U V.
Proof.
  intros l r. unfold coherence_case.
  pose proof (down_congr G _ _ l) as dl. pose proof (down_congr G _ _ r) as dr.
  assert (full : forall X Y, same_support X Y -> variable_full G X = variable_full G Y).
  { intros X' Y' same. apply eq_true_iff_eq. split; apply variable_full_transport;
      apply support_eqb_spec; [exact same|intros w; symmetry; apply same]. }
  now rewrite (support_eqb_congr _ _ _ _ dl dr), (full _ _ dl), (full _ _ dr).
Qed.

Definition gray_from_support {K} (G : Ctx K) (A : Ty K) (t u : Tm K) X Y :=
  match A with
  | star => gray_operation G A t u
  | arr _ _ _ =>
      let hs := homs G in
      coherence_case G A X Y ||
      (ends_ok G A && (Nat.eqb (dim K A) (tensor_dim hs) &&
        (support_eqb (down G X) (down G (boundary false hs)) &&
         support_eqb (down G Y) (down G (boundary true hs)))))
  end.

Lemma gray_from_support_correct {K} (G : Ctx K) A t u X Y :
  same_support X (term_support t A) -> same_support Y (term_support u A) ->
  gray_from_support G A t u X Y = gray_side G A t u.
Proof.
  intros l r. destruct A as [|A s v]; [reflexivity|].
  cbn [gray_from_support gray_side gray_coherence gray_operation].
  rewrite (coherence_support_congr _ _ _ _ _ _ l r).
  pose proof (support_eqb_congr _ (down G (boundary false (homs G))) _
    (down G (boundary false (homs G))) (down_congr G _ _ l) (fun _ => iff_refl _)) as source.
  pose proof (support_eqb_congr _ (down G (boundary true (homs G))) _
    (down G (boundary true (homs G))) (down_congr G _ _ r) (fun _ => iff_refl _)) as target.
  now rewrite source, target.
Qed.

Definition support_cache := PositiveMap.t support.

(* The symbolic mode can use the direct cache on small supports without
   having to expand the products it was designed to keep factored. *)
Definition cached_image_small (tops : list support) (shape : support) :=
  let limit := 4097%N in
  let row_size := fold_right
    (fun level size => N.min limit (N.of_nat (length (nth level tops [])) * size)) 1%N in
  let total := fold_left (fun count row => N.min limit (count + row_size row)) shape 0%N in
  N.ltb total limit.

Section Cache.
Context {K : Type} (index : @indexed K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).

Definition supports_valid (cache : support_cache) :=
  forall id t X, term_at entries id = Some t -> PositiveMap.find id cache = Some X ->
    same_support X (top_support t).

Fixpoint cached_type_support (cache : support_cache) A :=
  match A with
  | rstar | rarr rstar _ _ => Some []
  | rarr (rarr _ _ _ as B) x y =>
      match cached_type_support cache B, PositiveMap.find x cache, PositiveMap.find y cache with
      | Some base, Some xs, Some ys => Some (dedup (base ++ xs ++ ys))
      | _, _, _ => None
      end
  end.

Lemma cached_type_support_valid cache :
  supports_valid cache ->
  forall A B X, eval_rty entries A = Some B -> cached_type_support cache A = Some X ->
    same_support X (type_support B).
Proof.
  intros valid A. induction A as [|A IH x y]; intros B X decoded supported.
  - cbn [eval_rty cached_type_support] in *. now injection decoded as <-; injection supported as <-.
  - cbn [eval_rty] in decoded.
    destruct (eval_rty entries A) as [C|] eqn:base; try discriminate.
    destruct (term_at entries x) as [t|] eqn:source; try discriminate.
    destruct (term_at entries y) as [u|] eqn:target; try discriminate.
    injection decoded as <-.
    destruct A as [|A s v].
    + cbn [eval_rty] in base. injection base as <-.
      cbn [cached_type_support] in supported. now injection supported as <-.
    + assert (arrow : exists D p q, C = arr D p q).
      { cbn [eval_rty] in base. destruct (eval_rty entries A), (term_at entries s),
          (term_at entries v); try discriminate. injection base as <-. eauto. }
      destruct arrow as (D & p & q & ->).
      change (match cached_type_support cache (rarr A s v), PositiveMap.find x cache,
                    PositiveMap.find y cache with
              | Some bs, Some xs, Some ys => Some (dedup (bs ++ xs ++ ys))
              | _, _, _ => None
              end = Some X) in supported.
      destruct (cached_type_support cache (rarr A s v)) as [bs|] eqn:bs_found; try discriminate.
      destruct (PositiveMap.find x cache) as [xs|] eqn:xs_found; try discriminate.
      destruct (PositiveMap.find y cache) as [ys|] eqn:ys_found; try discriminate.
      injection supported as <-. intros w. rewrite dedup_in.
      apply same_support_union; [exact (IH _ _ eq_refl eq_refl)|].
      exact (same_support_union _ _ _ _ (valid _ _ _ source xs_found) (valid _ _ _ target ys_found)).
Qed.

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
  | rarr rstar _ _ => Some (top_chain (homs D))
  | rarr (rarr _ _ _ as B) x y =>
      match cached_type_support cache B, PositiveMap.find x cache, PositiveMap.find y cache,
            eval_rty entries B with
      | Some bs, Some xs, Some ys, Some A =>
          Some (if coherence_case D A (xs ++ bs) (ys ++ bs) then [] else top_chain (homs D))
      | _, _, _, _ => None
      end
  end.

Definition head_top {J} (D : Ctx J) (A : Ty J) :=
  match A with
  | star => []
  | arr star _ _ => top_chain (homs D)
  | arr (arr _ _ _ as B) t u =>
      if coherence_case D B (term_support t B) (term_support u B)
      then [] else top_chain (homs D)
  end.

Lemma cached_head_top_valid cache D A B X :
  supports_valid cache -> eval_rty entries A = Some B -> cached_head_top cache D A = Some X ->
  X = head_top D B.
Proof.
  intros valid decoded supported.
  destruct A as [|A x y]; [now injection decoded as <-; injection supported as <-|].
  cbn [eval_rty] in decoded.
  destruct (eval_rty entries A) as [C|] eqn:base; try discriminate.
  destruct (term_at entries x) as [t|] eqn:source; try discriminate.
  destruct (term_at entries y) as [u|] eqn:target; try discriminate.
  injection decoded as <-. destruct A as [|A s v].
  - injection base as <-. now injection supported as <-.
  - assert (arrow : exists D p q, C = arr D p q).
    { cbn [eval_rty] in base. destruct (eval_rty entries A), (term_at entries s),
        (term_at entries v); try discriminate. injection base as <-. eauto. }
    change (match cached_type_support cache (rarr A s v), PositiveMap.find x cache,
                  PositiveMap.find y cache, eval_rty entries (rarr A s v) with
            | Some bs, Some xs, Some ys, Some B =>
                Some (if coherence_case D B (xs ++ bs) (ys ++ bs) then [] else top_chain (homs D))
            | _, _, _, _ => None
            end = Some X) in supported.
    rewrite base in supported.
    destruct (cached_type_support cache (rarr A s v)) as [bs|] eqn:bs_found; try discriminate.
    destruct (PositiveMap.find x cache) as [xs|] eqn:xs_found; try discriminate.
    destruct (PositiveMap.find y cache) as [ys|] eqn:ys_found; try discriminate.
    pose proof (cached_type_support_valid cache valid _ _ _ base bs_found) as types.
    injection supported as <-. destruct arrow as (B & p & q & ->).
    cbn [head_top].
    now rewrite (coherence_support_congr D _ _ _ _ _
      (same_support_union _ _ _ _ (valid _ _ _ source xs_found) types)
      (same_support_union _ _ _ _ (valid _ _ _ target ys_found) types)).
Qed.

Definition compute_support bounded cache id :=
  match PositiveMap.find id raw with
  | Some (item_var i) => Some [[i]]
  | Some (item_coh h args) =>
      match PositiveMap.find h raw with
      | Some (item_head c A) =>
          match ctx_at entries c, cached_arg_supports cache args with
          | Some D, Some tops =>
              if bounded && Nat.ltb 24 (len D) then None else
              match cached_head_top cache D A with
              | Some shape =>
                  if bounded && negb (cached_image_small tops shape) then None
                  else Some (dedup (image_support tops shape))
              | None => None
              end
          | _, _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Hypothesis consistent : indexed_sound index.

Lemma compute_support_valid bounded cache id t X :
  supports_valid cache -> term_at entries id = Some t -> compute_support bounded cache id = Some X ->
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
    destruct (bounded && Nat.ltb 24 (len D)); try discriminate.
    destruct (cached_head_top cache D A) as [shape|] eqn:cached_top; try discriminate.
    destruct (bounded && negb (cached_image_small tops shape)); try discriminate.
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
    + cbn [head_top top_support image_support flat_map]. reflexivity.
    + now destruct B.
Qed.

Fixpoint build_support_cache bounded cache id count :=
  match count with
  | O => cache
  | S rest =>
      let next := match compute_support bounded cache id with
                  | Some X => PositiveMap.add id X cache
                  | None => cache
                  end in
      build_support_cache bounded next (Pos.succ id) rest
  end.

Lemma build_support_cache_valid bounded count id cache :
  supports_valid cache -> supports_valid (build_support_cache bounded cache id count).
Proof.
  revert id cache. induction count as [|rest IH]; intros id cache valid; [exact valid|].
  cbn [build_support_cache].
  destruct (compute_support bounded cache id) as [xs|] eqn:computed; [|now apply IH].
  apply IH. intros n t ys term found. destruct (Pos.eq_dec n id) as [<-|different].
  - rewrite PositiveMap.gss in found. injection found as <-.
    exact (compute_support_valid bounded cache n t xs valid term computed).
  - rewrite PositiveMap.gso in found by congruence. exact (valid n t ys term found).
Qed.

Definition support_index bounded count := build_support_cache bounded (PositiveMap.empty _) 1%positive count.

Lemma support_index_valid bounded count : supports_valid (support_index bounded count).
Proof.
  apply build_support_cache_valid. intros id t X _ absent.
  rewrite PositiveMap.gempty in absent. discriminate.
Qed.

Definition cached_gray_side cache c A :=
  match ctx_at entries c, A with
  | Some D, rarr B x y =>
      match cached_type_support cache B, PositiveMap.find x cache, PositiveMap.find y cache,
            eval_rty entries B, term_at entries x, term_at entries y with
      | Some bs, Some xs, Some ys, Some T, Some t, Some u =>
          gray_from_support D T t u (xs ++ bs) (ys ++ bs)
      | _, _, _, _, _, _ => false
      end
  | _, _ => false
  end.

Lemma cached_gray_side_sound bounded count c A D B t u :
  ctx_at entries c = Some D -> eval_rty entries A = Some (arr B t u) ->
  cached_gray_side (support_index bounded count) c A = true -> gray_side D B t u = true.
Proof.
  intros ctx ty. unfold cached_gray_side. rewrite ctx.
  destruct A as [|A x y]; try discriminate. cbn [eval_rty] in ty.
  destruct (eval_rty entries A) as [T|] eqn:base; try discriminate.
  destruct (term_at entries x) as [p|] eqn:source; try discriminate.
  destruct (term_at entries y) as [q|] eqn:target; try discriminate.
  injection ty as <- <- <-.
  destruct (cached_type_support (support_index bounded count) A) as [bs|] eqn:base_cache; try discriminate.
  destruct (PositiveMap.find x (support_index bounded count)) as [xs|] eqn:src_cache; try discriminate.
  destruct (PositiveMap.find y (support_index bounded count)) as [ys|] eqn:tgt_cache; try discriminate.
  pose proof (support_index_valid bounded count) as valid.
  pose proof (cached_type_support_valid _ valid _ _ _ base base_cache) as ty_support.
  rewrite gray_from_support_correct; [trivial| |];
    apply same_support_union; try assumption;
    [exact (valid _ _ _ source src_cache)|exact (valid _ _ _ target tgt_cache)].
Qed.
End Cache.

Definition gray_hint count (index : @indexed Empty_set) :=
  let cache := support_index index false count in
  cached_gray_side index cache.

Definition gray_hint_sound count (index : @indexed Empty_set) c A D B t u ok :=
  cached_gray_side_sound index ok false count c A D B t u.

Definition check_scheduled_gray := check_scheduled_with pure gray_side gray_hint.
Definition check_scheduled_gray_sound :=
  check_scheduled_with_sound pure gray_side gray_hint gray_hint_sound.
Definition check_external_gray := check_external_with pure gray_side gray_hint.
Definition check_external_gray_sound :=
  check_external_with_sound pure gray_side gray_hint gray_hint_sound.

Definition symbolic_hint count (index : @indexed Empty_set) :=
  let cache := support_index index true count in
  cached_gray_side index cache.

Lemma symbolic_hint_sound count index c A D B t u :
  indexed_sound index -> ctx_at (decoded index) c = Some D ->
  eval_rty (decoded index) A = Some (arr B t u) ->
  symbolic_hint count index c A = true -> symbolic_side D B t u = true.
Proof.
  intros indexed. rewrite symbolic_side_correct.
  exact (cached_gray_side_sound index indexed true count c A D B t u).
Qed.

Definition check_scheduled_symbolic := check_scheduled_with pure symbolic_side symbolic_hint.
Definition check_external_symbolic := check_external_with pure symbolic_side symbolic_hint.
