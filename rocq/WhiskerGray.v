(* The Gray side condition for the whiskering h ◃ c of a cell c of any dimension by a map h.

   The context [wd n] is  w x : ⋆, h : w → x, y : ⋆ (levels 0 to 3), then pairs u_j, v_j of parallel cells,
   lowest first, over maps x → y (levels 4+2j and 5+2j, j < n), and the cell c : [wd_ty n] on top (level 4+2n).
   So it is the context of Core/Structures.v, [wctx true], at directions that are all →.
     [wd_pasting]  it is a pasting scheme;
     [whisker_side]  a type t → u over maps w → y, where t and u have the support of h ◃ u_n and h ◃ v_n and the
       cells below have those of the lower whiskerings, satisfies the side condition (the operation case);
     [whisker_top]  a coherence at such a type has the support h ⊗ c, the support of its two arguments.
   Used in Core/WhiskerTyped.v to show that the whiskerings of Core/Structures.v are typed at every dimension. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation Lia.
From CaTTExp Require Import Syntax Pasting GrayBasis GraySupport GraySupportFacts DesArity DesIdentity DesUnits DesComposition StrictCell StrictComplex StrictReach
  StrictSubstitution StrictTensorRows StrictRowAttachment StrictHomAttachment StrictHomIndex StrictIntervals StrictCut StrictPieceUpdate Subst Weakening StrictInterpret StrictTypedMap StrictSoundness StrictModel DerivedWithBase OneCell OneCellTest OneCellCases.
Import ListNotations.

Section Whisker.
Context {K : Type}.
Fixpoint wd_ty n : Ty K := match n with 0 => arr star (var 1) (var 3) | S m => arr (wd_ty m) (var (4 + 2 * m)) (var (5 + 2 * m)) end.
Definition wd1 : Ctx K := add_pair (extend empty star) 0 star.
Fixpoint wd n : Ctx K := match n with 0 => add_pair wd1 1 star | S m => add_pair (wd m) (4 + 2 * m) (wd_ty m) end.
Lemma wd_len n : len (wd n) = 5 + 2 * n. Proof. induction n as [|n IH]; [reflexivity|]. cbn [wd]. unfold add_pair. cbn [len]. lia. Qed.
Lemma wd_dim n : dim K (wd_ty n) = S n. Proof. induction n as [|n IH]; [reflexivity|]. cbn [wd_ty dim]. now rewrite IH. Qed.
Lemma wd1_dangling : dangling wd1 1 star. Proof. exact (psd _ 2 star 0 1 (pse _ _ _ pss)). Qed.
Lemma wd_dangling n : dangling (wd n) (4 + 2 * n) (wd_ty n).
Proof.
  induction n as [|n IH]; [exact (pse _ _ _ wd1_dangling)|]. pose proof (pse _ _ _ IH) as d. rewrite wd_len in d. cbn [wd wd_ty]. unfold add_pair. rewrite wd_len.
  replace (4 + 2 * S n) with (S (5 + 2 * n)) by lia. exact d.
Qed.
Lemma wd_pasting n : pasting (wd n).
Proof.
  assert (down_ : forall k G i, dangling G i (wd_ty k) -> pasting G).
  { induction k as [|k IH]; intros G i d; [exact (ps _ _ (psd _ _ _ _ _ d))|]. exact (IH _ _ (psd _ _ _ _ _ d)). }
  exact (down_ n _ _ (wd_dangling n)).
Qed.
Lemma wd_shape n : match wd_ty n with star => False | _ => True end. Proof. now destruct n. Qed.
Lemma wd_objects n : objects (wd n) = [0; 1; 3].
Proof. induction n as [|n IH]; [reflexivity|]. cbn [wd]. rewrite add_pair_objects, IH. pose proof (wd_shape n). now destruct (wd_ty n). Qed.
Lemma wd_endpoints n : endpoints (wd_ty n) = Some (var 1, var 3).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [wd_ty endpoints]. pose proof (wd_shape n). now destruct (wd_ty n). Qed.

(* 1. The two homs: h alone, and the tower *)
Lemma wd_homs n : homs (wd n) = [hom_at (wd n) 1; hom_at (wd n) 2]. Proof. rewrite homs_by_index, wd_objects. reflexivity. Qed.
Lemma wd_hom1 n : hom_at (wd n) 1 = hom_at (wd 0) 1.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite <- IH. cbn [wd]. pose proof (wd_dangling n) as d. pose proof (wd_shape n). pose proof (wd_endpoints n) as e.
  destruct (wd_ty n) as [|A t u] eqn:E; [contradiction|]. apply (hom_at_arrow_other (wd n) _ A t u 1 3 2 1); [exact e|now rewrite wd_objects|lia].
Qed.
Lemma wd_arc n : valid_hom (wd n) 1 3 (hom_at (wd n) 2).
Proof.
  induction n as [|n IH]; [exact (new_object_hom wd1 1 wd1_dangling)|]. cbn [wd]. pose proof (wd_dangling n) as d. pose proof (wd_shape n). pose proof (wd_endpoints n) as e.
  destruct (wd_ty n) as [|A t u] eqn:E; [contradiction|]. apply (attached_hom_valid _ _ _ _ _ d 1 3 2); [exact e|now rewrite wd_objects|exact IH].
Qed.
Definition tower_levels n (sign : bool) k : support := if Nat.ltb k n then [[4 + 2 * k + if sign then 1 else 0]] else if Nat.eqb k n then [[4 + 2 * n]] else [].
Lemma wd_rows n sign k : hom_rows (hom_at (wd n) 2) sign k = tower_levels n sign k.
Proof.
  revert sign k. induction n as [|n IH]; intros sign k; [destruct k; reflexivity|].
  cbn [wd]. pose proof (wd_dangling n) as d. pose proof (wd_shape n). pose proof (wd_endpoints n) as e. pose proof (wd_dim n) as dm.
  destruct (wd_ty n) as [|A t u] eqn:E; [contradiction|].
  rewrite (proj2 (attached_hom_rows _ _ _ _ _ d 1 3 2 e ltac:(now rewrite wd_objects) (wd_arc n)) sign k).
  cbn [dim] in dm. injection dm as dm. rewrite wd_len. unfold attach_rows, tower_levels in *. rewrite ?dm, !IH.
  destruct (Nat.eq_dec k (S n)) as [->|not_upper].
  - rewrite Nat.eqb_refl, Nat.ltb_irrefl. destruct (Nat.ltb_spec (S n) n); [lia|]. destruct (Nat.eqb_spec (S n) n); [lia|]. cbn [app]. do 2 f_equal. lia.
  - destruct (Nat.eqb_spec k (S n)); [lia|]. destruct (Nat.lt_trichotomy k n) as [below|[->|above]].
    + destruct (Nat.ltb_spec k n); [|lia]. destruct (Nat.ltb_spec k (S n)); [|lia]. destruct (Nat.eqb_spec k n); [lia|]. now rewrite andb_false_r.
    + rewrite Nat.eqb_refl, Nat.ltb_irrefl, andb_true_r. destruct (Nat.ltb_spec n (S n)); [|lia]. destruct sign.
      * cbn [remove_first]. destruct (tuple_eq_dec [4 + 2 * n] [4 + 2 * n]); [|congruence]. cbn [app]. do 2 f_equal. lia.
      * now rewrite Nat.add_0_r.
    + destruct (Nat.ltb_spec k n); [lia|]. destruct (Nat.ltb_spec k (S n)); [lia|]. destruct (Nat.eqb_spec k n); [lia|]. now rewrite andb_false_r.
Qed.
Lemma wd_chain n sign k : chain sign k (homs (wd n)) = map (cons 2) (tower_levels n sign k).
Proof.
  rewrite wd_homs, chain_tensor_rows, wd_hom1. unfold tensor_rows. cbn [seq flat_map]. rewrite Nat.sub_0_r. change (flip 0 sign) with sign. rewrite chain_single_hom, wd_rows.
  replace (flat_map _ (seq 1 k)) with (@nil tuple).
  - rewrite app_nil_r. change (hom_rows (hom_at (wd 0) 1) sign 0) with [[2]]. unfold product_support. cbn [flat_map]. now rewrite app_nil_r.
  - symmetry. assert (none : forall l, (forall i, In i l -> 1 <= i) -> flat_map (fun i => product_support (hom_rows (hom_at (wd 0) 1) sign i) (chain (flip i sign) (k - i) [hom_at (wd n) 2])) l = []).
    { induction l as [|i l IH]; intros h; [reflexivity|]. cbn [flat_map]. rewrite IH by (intros; apply h; now right). specialize (h i (or_introl eq_refl)). destruct i as [|i]; [lia|]. now destruct i. }
    apply none. intros i ii. apply in_seq in ii. lia.
Qed.
Lemma top_level n sign : tower_levels n sign n = [[4 + 2 * n]]. Proof. unfold tower_levels. now rewrite Nat.ltb_irrefl, Nat.eqb_refl. Qed.
Lemma wd_height n : tensor_dim (homs (wd n)) = n.
Proof.
  rewrite wd_homs. cbn [tensor_dim fold_right]. rewrite wd_hom1, Nat.add_0_r. change (hom_height (hom_at (wd 0) 1)) with 0. cbn [Nat.add]. set (h := hom_at (wd n) 2).
  assert (greatest : hom_rows h true n <> []) by (unfold h; rewrite wd_rows, top_level; discriminate).
  assert (bound : n <= hom_height h).
  { destruct (Nat.lt_ge_cases (hom_height h) n) as [no|ok]; [|exact ok]. exfalso. apply greatest. unfold hom_rows. now rewrite piece_above. }
  assert (nonempty : hom_cells h <> []).
  { intros none. apply greatest. unfold hom_rows, piece. rewrite none. now destruct (Nat.eqb n (hom_height h)), (Nat.ltb n (hom_height h)). }
  destruct (max_height_present (hom_cells h) nonempty) as (c & present & grade). change (hom_dim c = hom_height h) in grade.
  assert (at_top : In [level c] (hom_rows h true (hom_height h))).
  { unfold hom_rows, piece. rewrite Nat.eqb_refl. apply in_map_iff. exists (level c). split; [reflexivity|].
    apply in_map_iff. exists c. split; [reflexivity|]. apply filter_In. split; [exact present|now apply Nat.eqb_eq]. }
  destruct (Nat.lt_ge_cases n (hom_height h)) as [above|ok]; [|lia]. unfold h at 1 in at_top. rewrite wd_rows in at_top. unfold tower_levels in at_top.
  destruct (Nat.ltb_spec (hom_height h) n); [lia|]. destruct (Nat.eqb_spec (hom_height h) n); [lia|]. contradiction.
Qed.
Fixpoint below n : support := match n with 0 => [] | S j => below j ++ [[2; 4 + 2 * j]] ++ [[2; 5 + 2 * j]] end.
Lemma wd_lower n k : k <= n -> lower_chains k (homs (wd n)) = below k.
Proof.
  induction k as [|k IH]; intros b; [reflexivity|]. cbn [lower_chains below]. rewrite IH by lia. rewrite !wd_chain. unfold tower_levels. destruct (Nat.ltb_spec k n); [|lia].
  cbn [map app]. rewrite Nat.add_0_r. replace (4 + 2 * k + 1) with (5 + 2 * k) by lia. reflexivity.
Qed.

(* 2. The whiskerings [ww n i] = h ◃ i over [wd n], and their types [wr n] *)
Fixpoint wr n : Ty K := match n with 0 => arr star (var 0) (var 3) | S m =>
  let w i := coh (wd m) (wr m) (sub_extend (id_sub_n K (4 + 2 * m)) (var i)) in arr (wr m) (w (4 + 2 * m)) (w (5 + 2 * m)) end.
Definition ww n i : Tm K := coh (wd n) (wr n) (sub_extend (id_sub_n K (4 + 2 * n)) (var i)).
Lemma wr_S n : wr (S n) = arr (wr n) (ww n (4 + 2 * n)) (ww n (5 + 2 * n)). Proof. reflexivity. Qed.
Lemma wr_dim n : dim K (wr n) = S n. Proof. induction n as [|n IH]; [reflexivity|]. rewrite wr_S. cbn [dim]. now rewrite IH. Qed.
Lemma wr_shape n : match wr n with star => False | _ => True end. Proof. now destruct n. Qed.
Lemma wr_ends n : endpoints (wr n) = Some (var 0, var 3).
Proof. induction n as [|n IH]; [reflexivity|]. rewrite wr_S. cbn [endpoints]. pose proof (wr_shape n). now destruct (wr n). Qed.
Lemma wd_ends n m : ends_ok (wd m) (wr n) = true. Proof. unfold ends_ok. rewrite wr_ends, wd_objects. reflexivity. Qed.

(* The first entries, and the two cells of an added pair *)
Lemma wd_pair n i A : lookup (wd n) i = Some A -> lookup (wd (S n)) i = Some A.
Proof. intros h. cbn [wd]. unfold add_pair. now do 2 apply lookup_extend. Qed.
Lemma wd_last n : lookup (wd n) (4 + 2 * n) = Some (wd_ty n).
Proof. exact (proj2 (pasting_dangling_invariant _ _ _ (wd_dangling n))). Qed.
Lemma wd_next n : lookup (wd (S n)) (5 + 2 * n) = Some (wd_ty n).
Proof. cbn [wd]. unfold add_pair. apply lookup_extend. rewrite <- (wd_len n). apply last_lookup. Qed.

(* 3. The whiskerings are cells, and their types satisfy the side condition *)
Record whiskers n : Prop := {
  w_type : is_type (wd n) (wr n);
  w_side : match wr n with arr B t u => gray_side (wd n) B t u = true | star => False end;
  w_top : forall i, top_support (ww n i) = [[2; i]];
  w_support : type_support (wr n) = below n }.
Lemma id_map G D (n := len D) : scoped_ctx D -> pasting G -> (forall i A, lookup D i = Some A -> lookup G i = Some A) -> n <= len G -> is_map G (id_sub_n K n) D.
Proof.
  intros sc p grow le. subst n. induction D as [|D IH A]; [apply model_nil|]. destruct sc as [sc sA]. cbn [len id_sub_n]. apply model_snoc.
  - apply IH; auto; [|cbn [len] in le; lia]. intros i B h. now apply grow, lookup_extend.
  - rewrite (proj1 (subst_identity (len D)) A). apply model_var; [exact p|]. apply grow, last_lookup.
Qed.
Definition we n : Ctx K := match n with 0 => extend wd1 star | S m => extend (wd m) (wd_ty m) end.
Lemma wd_extend n : wd n = extend (we n) (wd_ty n).
Proof. destruct n as [|m]; [reflexivity|]. cbn [wd we wd_ty]. unfold add_pair. rewrite wd_len. repeat f_equal. all: lia. Qed.
Lemma we_len n : len (we n) = 4 + 2 * n. Proof. pose proof (wd_len n) as h. rewrite wd_extend in h. cbn [len] in h. lia. Qed.
Lemma id_scoped n m : n <= m -> scoped_sub m (id_sub_n K n).
Proof. induction n as [|n IH]; intros le; [exact I|]. split; [apply IH; lia|cbn; lia]. Qed.
Lemma wr_scoped n : scoped_ty (4 + 2 * n) (wr n).
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite wr_S. split; [apply (proj1 (scoped_mono (4 + 2 * n) _)); [exact IH|lia]|].
  split; (split; [apply id_scoped; lia|cbn; lia]).
Qed.
Lemma wr_subst n t : subst_ty (wr n) (sub_extend (id_sub_n K (4 + 2 * n)) t) = wr n.
Proof. rewrite subst_ty_extend by (rewrite id_sub_len; apply wr_scoped). apply (proj1 (subst_identity (4 + 2 * n))). Qed.
Lemma ww_term n i : whiskers n -> lookup (wd (S n)) i = Some (wd_ty n) -> is_term (wd (S n)) (ww n i) (wr n).
Proof.
  intros [ty side _ _] found. unfold ww. rewrite <- (wr_subst n (var i)) at 2. destruct (wr n) as [|B t u] eqn:e; [contradiction|].
  apply model_coh; [apply wd_pasting|exact ty|exact side|]. pose proof (pasting_scoped _ (wd_pasting n)) as sc. rewrite (wd_extend n) in sc |- *. destruct sc as [sc sA].
  apply model_snoc.
  - rewrite <- we_len. apply id_map; [exact sc|apply wd_pasting| |rewrite we_len, wd_len; lia].
    intros j A h. apply wd_pair. rewrite (wd_extend n). now apply lookup_extend.
  - rewrite <- we_len, (proj1 (subst_identity (len (we n))) (wd_ty n)). apply model_var; [apply wd_pasting|exact found].
Qed.
Lemma wd_top_chain n : top_chain (homs (wd n)) = [[2; 4 + 2 * n]].
Proof. unfold top_chain. rewrite <- chain_at_top, wd_height, wd_chain, top_level. reflexivity. Qed.
Lemma image_top n i : image_support (sub_tops (sub_extend (id_sub_n K (4 + 2 * n)) (var i))) [[2; 4 + 2 * n]] = [[2; i]].
Proof.
  unfold image_support. cbn [flat_map image_tuple sub_tops]. rewrite app_nth1 by (rewrite DesUnits.tops_length; lia). rewrite DesUnits.tops_ids by lia.
  rewrite app_nth2 by (rewrite DesUnits.tops_length; lia). rewrite DesUnits.tops_length, Nat.sub_diag. reflexivity.
Qed.
Lemma whiskers_all n : whiskers n.
Proof.
  induction n as [|n IH].
  - split; [|reflexivity|reflexivity|reflexivity]. split; (apply model_var; [apply wd_pasting|reflexivity]).
  - pose proof (ww_term n _ IH (wd_pair n _ _ (wd_last n))) as tt. pose proof (ww_term n _ IH (wd_next n)) as tu. pose proof IH as [_ _ top_ lower].
    assert (total : total_case (wd (S n)) (wr n) (term_support (ww n (4 + 2 * n)) (wr n)) (term_support (ww n (5 + 2 * n)) (wr n)) = true).
    { unfold total_case. cbv zeta. rewrite wd_ends, wr_dim, wd_height, Nat.eqb_refl. cbn [andb].
      assert (formula : forall sign, GrayBasis.boundary sign (homs (wd (S n))) = below n ++ [[2; 4 + 2 * n + if sign then 1 else 0]]).
      { intros sign. unfold GrayBasis.boundary. rewrite wd_height, Nat.sub_1_r. cbn [Nat.pred]. rewrite wd_lower, wd_chain by lia. unfold tower_levels. now destruct (Nat.ltb_spec n (S n)); [|lia]. }
      rewrite !formula, Nat.add_0_r. replace (4 + 2 * n + 1) with (5 + 2 * n) by lia. unfold term_support. rewrite lower, !top_. apply andb_true_iff.
      split; apply support_eqb_spec; intros w; apply down_congr; intros x; rewrite !in_app_iff; tauto. }
    destruct (total_only (wd (S n)) (wd_pasting (S n)) (wr n) (ww n (4 + 2 * n)) (ww n (5 + 2 * n)) (proj2 (proj2 tt)) (proj2 (proj2 tu))) as (c & one & same).
    { pose proof (wr_shape n). destruct (wr n); [contradiction|exact total]. }
    rewrite wd_top_chain in same. apply Permutation_sym, Permutation_length_1_inv in same. subst c. split.
    + rewrite wr_S. now split.
    + rewrite wr_S. unfold gray_side, gray_operation. now rewrite one.
    + intros i. unfold ww. rewrite wr_S, (coh_value _ _ _ _ _ _ one). apply image_top.
    + rewrite wr_S. cbn [below]. rewrite <- lower, !app_assoc. pose proof (wr_shape n). cbn [type_support]. destruct (wr n); [contradiction|]. now rewrite !top_, !app_assoc.
Qed.
Theorem whisker_side n : gray_side (wd (S n)) (wr n) (ww n (4 + 2 * n)) (ww n (5 + 2 * n)) = true.
Proof. pose proof (w_side _ (whiskers_all (S n))) as h. now rewrite wr_S in h. Qed.
Theorem whisker_top n i : top_support (ww n i) = [[2; i]].
Proof. apply (w_top _ (whiskers_all n)). Qed.
End Whisker.
Print Assumptions whisker_side. Print Assumptions whisker_top. Print Assumptions wd_pasting.
