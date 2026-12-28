(* The Gray side condition for the whiskering h ◃ c of a cell c of any dimension by a map h.

   The context [wd n] is  w x : ⋆, h : w → x, y : ⋆ (levels 0 to 3), then pairs u_j, v_j of parallel cells,
   lowest first, over maps x → y (levels 4+2j and 5+2j, j < n), and the cell c : [wd_ty n] on top (level 4+2n).
   So it is the context of Core/Structures.v, [wctx true], at directions that are all →.
     [wd_pasting]  it is a pasting scheme;
     [whisker_side]  a type t → u over maps w → y, where t and u have the support of h ◃ u_n and h ◃ v_n and the
       cells below have those of the lower whiskerings, satisfies the side condition (the operation case);
     [whisker_top]  a coherence at such a type has the support h ⊗ c, the support of its two arguments.
   Used in Core/WhiskerTyped.v to show that the whiskerings of Core/Structures.v are typed at every dimension. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting GraySupport GraySupportFacts DesArity DesIdentity DesComposition StrictCell StrictComplex StrictReach
  StrictSubstitution StrictTensorRows StrictRowAttachment StrictHomAttachment StrictHomIndex StrictIntervals StrictCut StrictPieceUpdate.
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

(* 2. A face of a cell stands before it *)
Lemma wd_entries n v A : In (v, A) (entries (wd n)) -> dim K A <= 1 \/ exists j, A = wd_ty (S j) /\ 5 + 2 * j < v.
Proof.
  induction n as [|n IH].
  - unfold wd, wd1, add_pair. cbn [entries app In]. intuition (match goal with H : (_, _) = (_, _) |- _ => injection H as <- <- end; left; cbn; lia).
  - cbn [wd]. unfold add_pair. cbn [entries]. rewrite !in_app_iff. intros [[h|[[= <- <-]|[]]]|[[= <- <-]|[]]]; [now apply IH|..].
    + rewrite wd_len. destruct n as [|m]; [left; cbn; lia|right]. exists m. split; [reflexivity|lia].
    + cbn [len]. rewrite wd_len. right. exists n. split; [cbn [wd_ty]; repeat f_equal; lia|lia].
Qed.
Lemma wd_face n v i : In i (entry_faces (cells (wd n)) v) -> i < v.
Proof.
  unfold entry_faces. destruct (find _ _) as [c|] eqn:e; [|contradiction]. apply find_some in e as [present same]. apply Nat.eqb_eq in same.
  destruct (Nat.eqb_spec (hom_dim c) 0) as [z|z]; [contradiction|]. unfold cells in present. apply in_flat_map in present as ([v' A] & listed & made).
  apply wd_entries in listed. unfold entry_cell in made. destruct (endpoints A) as [[s [b| | |]]|]; try contradiction.
  destruct (position b _); [|contradiction]. destruct (cell_boundary A) as [p q] eqn:ends. destruct made as [<-|[]]. cbn [level hom_dim cell_src cell_tgt] in *. subst v'.
  destruct listed as [le|(j & -> & lt)]; [lia|]. cbn [wd_ty] in ends. pose proof (wd_shape j). destruct (wd_ty j); [contradiction|]. cbn [cell_boundary] in ends. injection ends as <- <-. cbn [In]. lia.
Qed.
Lemma wd_faces n b x : Forall (fun i => i < b) x -> forall w, In w (tuple_faces (cells (wd n)) x) -> Forall (fun i => i < b) w.
Proof.
  induction 1 as [|v x lt fx IH]; cbn [tuple_faces]; [contradiction|]. intros w. rewrite in_app_iff, !in_map_iff. intros [(i & <- & f)|(y & <- & f)]; constructor; auto.
  apply wd_face in f. lia.
Qed.
Lemma wd_down n b X w : (forall x, In x X -> Forall (fun i => i < b) x) -> In w (down (wd n) X) -> Forall (fun i => i < b) w.
Proof.
  intros h. rewrite down_paths. intros (x & steps & start & _ & path). apply h in start. revert start. induction path; [auto|]. intros start. apply IHpath. unfold face_step in *. eapply wd_faces; eassumption.
Qed.
Lemma below_in n x : In x (below n) -> Forall (fun i => i < 4 + 2 * n) x.
Proof.
  induction n as [|n IH]; [contradiction|]. cbn [below]. rewrite !in_app_iff. intros [h|[[<-|[]]|[<-|[]]]]; [|repeat (apply Forall_cons; [lia|]); apply Forall_nil..].
  eapply Forall_impl; [|exact (IH h)]. cbn. lia.
Qed.

(* 3. The side condition, at types with the supports of the whiskerings *)
Definition over_wy (B : Ty K) := endpoints B = Some (var 0, var 3).
Lemma wd_ends m B : over_wy B -> ends_ok (wd m) B = true. Proof. unfold ends_ok, over_wy. intros ->. rewrite wd_objects. reflexivity. Qed.
Lemma operation_arrow (G : Ctx K) B t u : endpoints B <> None -> gray_operation G B t u = ends_ok G B && (Nat.eqb (dim K B) (tensor_dim (homs G)) &&
  (support_eqb (down G (term_support t B)) (down G (GraySupport.boundary false (homs G))) && support_eqb (down G (term_support u B)) (down G (GraySupport.boundary true (homs G))))).
Proof. destruct B; [now intros []|reflexivity]. Qed.
Theorem whisker_side n B t u : over_wy B -> dim K B = S n -> type_support B = below n -> top_support t = [[2; 4 + 2 * n]] -> top_support u = [[2; 5 + 2 * n]] ->
  gray_side (wd (S n)) B t u = true.
Proof.
  intros ends height lower tt uu. apply orb_true_iff. right. rewrite operation_arrow by (rewrite ends; discriminate).
  rewrite !andb_true_iff. split; [now apply wd_ends|split].
  - apply Nat.eqb_eq. now rewrite wd_height, height.
  - assert (formula : forall sign, GraySupport.boundary sign (homs (wd (S n))) = below n ++ [[2; 4 + 2 * n + if sign then 1 else 0]]).
    { intros sign. unfold GraySupport.boundary. rewrite wd_height, Nat.sub_1_r. cbn [Nat.pred]. rewrite wd_lower, wd_chain by lia. unfold tower_levels. now destruct (Nat.ltb_spec n (S n)); [|lia]. }
    rewrite !formula, Nat.add_0_r. replace (4 + 2 * n + 1) with (5 + 2 * n) by lia. unfold term_support. rewrite lower, tt, uu.
    split; apply support_eqb_spec; intros w; apply down_congr; intros x; rewrite !in_app_iff; tauto.
Qed.
Lemma wd_top_chain n : top_chain (homs (wd n)) = [[2; 4 + 2 * n]].
Proof. unfold top_chain. rewrite <- chain_at_top, wd_height, wd_chain, top_level. reflexivity. Qed.
(* The support of a coherence at such a type is the image of the top cell h ⊗ c: the cell c itself is in no end *)
Theorem whisker_top n B t u s : type_support B = below n -> top_support t = [[2; 4 + 2 * n]] ->
  endpoints B <> None -> top_support (coh (wd (S n)) (arr B t u) s) = image_support (sub_tops s) [[2; 4 + 2 * S n]].
Proof.
  intros lower tt ns. destruct B as [|B a b]; [now destruct ns|]. cbn [top_support].
  replace (coherence_case (wd (S n)) (arr B a b) (top_support t ++ type_support (arr B a b)) (top_support u ++ type_support (arr B a b))) with false; [now rewrite wd_top_chain|].
  symmetry. destruct (coherence_case _ _ _ _) eqn:e; [|reflexivity]. exfalso. rewrite coherence_case_one_full, lower, tt in e.
  apply andb_true_iff in e as [_ e]. apply andb_true_iff in e as [_ full]. unfold variable_full in full. rewrite forallb_forall in full.
  specialize (full (4 + 2 * S n) ltac:(apply in_seq; rewrite wd_len; lia)). rewrite wd_objects in full. apply orb_true_iff in full as [h|h].
  - cbn [existsb] in h. repeat (apply orb_true_iff in h as [h|h]; [apply Nat.eqb_eq in h; lia|]). discriminate.
  - apply uses_variable_spec in h as (w & iw & v_in). apply (wd_down _ (4 + 2 * S n)) in iw.
    + rewrite Forall_forall in iw. specialize (iw _ v_in). lia.
    + intros x [<-|ix]; [repeat (apply Forall_cons; [lia|]); apply Forall_nil|]. eapply Forall_impl; [|exact (below_in _ _ ix)]. cbn. lia.
Qed.
End Whisker.
Print Assumptions whisker_side. Print Assumptions whisker_top. Print Assumptions wd_pasting.
