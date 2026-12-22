From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax DagTable DagIndexed CattSide.
Import ListNotations.

Lemma level_member_spec a xs : level_member a xs = true <-> In a xs.
Proof.
  unfold level_member. rewrite existsb_exists. split.
  - intros (b & found & test). apply Nat.eqb_eq in test. now subst b.
  - intros found. exists a. split; [exact found|apply Nat.eqb_refl].
Qed.

Lemma level_eqb_spec xs ys : level_eqb xs ys = true <-> forall a, In a xs <-> In a ys.
Proof.
  unfold level_eqb, level_subset. rewrite andb_true_iff, !forallb_forall.
  split.
  - intros [lr rl] a. split; intros found;
      apply level_member_spec; [now apply lr|now apply rl].
  - intros same. split; intros a found; apply level_member_spec, same, found.
Qed.

Fixpoint merge_levels (xs ys : list nat) : list nat :=
  match xs with
  | [] => ys
  | x :: rest => if level_member x ys
                 then merge_levels rest ys else x :: merge_levels rest ys
  end.

Lemma merge_levels_spec xs ys a :
  In a (merge_levels xs ys) <-> In a xs \/ In a ys.
Proof.
  induction xs as [|x xs IH]; simpl; [tauto|].
  destruct (level_member x ys) eqn:member.
  - apply level_member_spec in member. rewrite IH.
    split; [tauto|intros [[->|left]|right]; tauto].
  - simpl. rewrite IH. tauto.
Qed.

Definition fv_cache := PositiveMap.t (list nat).

Section Cached.
Context {K : Type}.
Context (index : @indexed K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).

Definition fv_cache_sound cache :=
  forall id t xs, term_at entries id = Some t -> PositiveMap.find id cache = Some xs ->
    forall n, In n xs <-> In n (fv_tm K t).

Fixpoint arg_variables cache args :=
  match args with
  | [] => Some []
  | id :: rest =>
      match PositiveMap.find id cache, arg_variables cache rest with
      | Some xs, Some ys => Some (merge_levels xs ys)
      | _, _ => None
      end
  end.

Lemma arg_variables_sound cache args s xs :
  fv_cache_sound cache ->
  eval_args entries args = Some s -> arg_variables cache args = Some xs ->
  forall n, In n xs <-> In n (fv_sub K s).
Proof.
  intros sound. revert s xs.
  induction args as [|id args IH]; intros s xs parsed cached; cbn [eval_args arg_variables] in *.
  - injection parsed as <-. injection cached as <-. reflexivity.
  - destruct (term_at entries id) as [t|] eqn:term; try discriminate.
    destruct (eval_args entries args) as [r|] eqn:prefix; try discriminate.
    destruct (PositiveMap.find id cache) as [ts|] eqn:variables; try discriminate.
    destruct (arg_variables cache args) as [rs|] eqn:rest; try discriminate.
    injection parsed as <-. injection cached as <-. intros n.
    cbn [fv_sub].
    rewrite merge_levels_spec, in_app_iff, (sound id t ts term variables), (IH r rs eq_refl eq_refl).
    tauto.
Qed.

Definition computed_variables cache id :=
  match PositiveMap.find id raw with
  | Some (item_var i) => Some [i]
  | Some (item_coh _ args) => arg_variables cache args
  | _ => None
  end.

Hypothesis consistent : indexed_sound index.

Lemma computed_variables_sound cache id t xs :
  fv_cache_sound cache -> term_at entries id = Some t -> computed_variables cache id = Some xs ->
  forall n, In n xs <-> In n (fv_tm K t).
Proof.
  intros sound term. unfold computed_variables.
  destruct (PositiveMap.find id raw) as [[i|h args| |c A|c A]|] eqn:found; try discriminate.
  - intros vars. injection vars as <-.
    destruct (consistent id (item_var i) found) as (value & entry & computed).
    cbn [eval_item] in computed. injection computed as <-.
    unfold term_at in term. rewrite entry in term. now injection term as <-.
  - intros vars.
    destruct (consistent id (item_coh h args) found) as (value & entry & computed).
    cbn [eval_item] in computed.
    destruct (PositiveMap.find h entries) as [[]|] eqn:head; try discriminate.
    destruct (eval_args entries args) as [s|] eqn:parsed; try discriminate.
    injection computed as <-.
    unfold term_at in term. rewrite entry in term. injection term as <-.
    exact (arg_variables_sound cache args s xs sound parsed vars).
Qed.

Fixpoint build_fv_cache cache id count :=
  match count with
  | 0 => cache
  | S rest =>
      let next := match computed_variables cache id with
                  | Some xs => PositiveMap.add id xs cache
                  | None => cache
                  end in
      build_fv_cache next (Pos.succ id) rest
  end.

Lemma build_fv_cache_sound count id cache :
  fv_cache_sound cache -> fv_cache_sound (build_fv_cache cache id count).
Proof.
  revert id cache. induction count as [|rest IH]; intros id cache sound.
  - exact sound.
  - cbn [build_fv_cache].
    destruct (computed_variables cache id) as [xs|] eqn:computed; [|now apply IH].
    apply IH. intros n t ys term found.
    destruct (Pos.eq_dec n id) as [<-|different].
    + rewrite PositiveMap.gss in found. injection found as <-.
      exact (computed_variables_sound cache n t xs sound term computed).
    + rewrite PositiveMap.gso in found by exact different. exact (sound n t ys term found).
Qed.

Definition fv_index count := build_fv_cache (PositiveMap.empty (list nat)) 1%positive count.

Lemma fv_index_sound count : fv_cache_sound (fv_index count).
Proof.
  apply build_fv_cache_sound. intros id t xs _ absent.
  rewrite PositiveMap.gempty in absent. discriminate.
Qed.

Fixpoint rty_variables cache A :=
  match A with
  | rstar => Some []
  | rarr B x y =>
      match rty_variables cache B, PositiveMap.find x cache, PositiveMap.find y cache with
      | Some bs, Some xs, Some ys => Some (merge_levels bs (merge_levels xs ys))
      | _, _, _ => None
      end
  end.

Lemma rty_variables_sound cache A B xs :
  fv_cache_sound cache ->
  eval_rty entries A = Some B -> rty_variables cache A = Some xs ->
  forall n, In n xs <-> In n (fv_ty K B).
Proof.
  intros sound. revert B xs.
  induction A as [|A IH t u]; intros B xs typed computed; cbn [eval_rty rty_variables] in *.
  - now injection typed as <-; injection computed as <-.
  - destruct (eval_rty entries A) as [D|] eqn:base; try discriminate.
    destruct (term_at entries t) as [a|] eqn:src; try discriminate.
    destruct (term_at entries u) as [b|] eqn:tgt; try discriminate.
    destruct (rty_variables cache A) as [bs|] eqn:tail; try discriminate.
    destruct (PositiveMap.find t cache) as [ts|] eqn:ts_eq; try discriminate.
    destruct (PositiveMap.find u cache) as [us|] eqn:us_eq; try discriminate.
    injection typed as <-. injection computed as <-. intros n. cbn [fv_ty].
    now rewrite !merge_levels_spec, !in_app_iff, (IH D bs eq_refl eq_refl),
      (sound _ _ _ src ts_eq), (sound _ _ _ tgt us_eq).
Qed.

(* Side condition from the reference head in the table, using cached
   free-variable sets for its three components. *)
Definition catt_head_hint cache c A :=
  match ctx_at entries c, A with
  | Some D, rarr B t u =>
      match rty_variables cache B, PositiveMap.find t cache, PositiveMap.find u cache with
      | Some bs, Some ts, Some us =>
          let src := merge_levels ts bs in
          let tgt := merge_levels us bs in
          (level_eqb src (vars_ctx K D) && level_eqb tgt (vars_ctx K D)) ||
          (level_eqb src (src_boundary K D) && level_eqb tgt (tgt_boundary K D))
      | _, _, _ => false
      end
  | _, _ => false
  end.

Lemma catt_head_hint_sound cache c D A B t u :
  fv_cache_sound cache ->
  ctx_at entries c = Some D -> eval_rty entries A = Some (arr B t u) ->
  catt_head_hint cache c A = true -> catt_side D B t u = true.
Proof.
  intros sound ctx evaluated. unfold catt_head_hint. rewrite ctx.
  destruct A as [|A x y]; try discriminate.
  cbn [eval_rty] in evaluated.
  destruct (eval_rty entries A) as [B'|] eqn:base; try discriminate.
  destruct (term_at entries x) as [t'|] eqn:x_found; try discriminate.
  destruct (term_at entries y) as [u'|] eqn:y_found; try discriminate.
  injection evaluated as <- <- <-.
  destruct (rty_variables cache A) as [bs|] eqn:bs_found; try discriminate.
  destruct (PositiveMap.find x cache) as [ts|] eqn:ts_found; try discriminate.
  destruct (PositiveMap.find y cache) as [us|] eqn:us_found; try discriminate.
  assert (source : forall n, In n (merge_levels ts bs) <-> In n (fv_tm_ty K t' B')).
  { intros n. unfold fv_tm_ty. rewrite merge_levels_spec, in_app_iff,
      (sound _ _ _ x_found ts_found), (rty_variables_sound cache A B' bs sound base bs_found).
    reflexivity. }
  assert (target : forall n, In n (merge_levels us bs) <-> In n (fv_tm_ty K u' B')).
  { intros n. unfold fv_tm_ty. rewrite merge_levels_spec, in_app_iff,
      (sound _ _ _ y_found us_found), (rty_variables_sound cache A B' bs sound base bs_found).
    reflexivity. }
  unfold catt_side, catt_coherence, catt_operation.
  rewrite !orb_true_iff, !andb_true_iff, !level_eqb_spec.
  intros [[source_eq target_eq]|[source_eq target_eq]]; [left|right];
    split; intros n; [rewrite <- source|rewrite <- target|rewrite <- source|rewrite <- target];
    auto.
Qed.

End Cached.
