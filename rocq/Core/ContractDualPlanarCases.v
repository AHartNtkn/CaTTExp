(* The general proof that D (Core/ContractDualPlanar.v) keeps the planar
   coherence rule, first part: the cases of tree_side that read no order of
   Γ₀ (notes/open-issues.md S129).

   D reverses cells of dimension 2 and above, and keeps objects, maps and the
   multimap heads (each goes to itself at the mapped index, as the kernel's
   images do: [mm_self]). A tree context has only objects and nodes (X⃗ ▸ Y),
   so D keeps it, entry by entry, and keeps a node type. So:
   - the operation case: D keeps the pattern itself (dual_op, dual_op_side);
   - a plain coherence over a tree at a node type goes to a plain coherence
     over the same tree and type, at the mapped arguments (dual_plain_op), in
     each branch of plain_dual_planar; so D keeps the value of a typed map
     term (value_dual);
   - the coherence case: D swaps the two sides s, t of the type, and the check
     is symmetric (dual_coh_case, dual_coh_side);
   - the cell case: D reverses the cells c : a ⇒ b between nodes, so the chain
     n₀ ⇒ … ⇒ n_f is read backwards from n_f (Core/PlanarChain.v), its two
     trees are exchanged, and so are s and t (dual_cell_case, dual_cell_side).
     This needs that no node is the target of two cells, which cell_case now
     checks next to the same condition on sources.
   The theorems hold for any table whose multimap rows are mm_rows, whose
   multimap heads are no coherences and go to themselves at the index d_nil,
   and whose coherence rows are coh_rows_with with any extra heads and any
   condition; ContractDualPlanarExamples.v
   instantiates them at tree_table.

   Not yet here: the globular half of tree_accept at these rows, the input
   word (word_case: the reading of Δ* is the dual pasting context of the reading),
   and then the rows (Core/ContractDuality.v at coh_rows_with in_patterns
   accept). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteDual.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Multimap Core.PlanarTree Core.PlanarChain Core.PlanarCellCheck Core.ContractDual Core.FlatDual Core.ContractDualPlanar.
Import ListNotations.

Section Cases.
Context {K : Type} (rule_ : coh_name -> K) (T : table K) (view_ : K -> option mm_name).
Context (name_of : K -> option coh_name) (terms : K -> Data K -> Data K -> option (nat * Tm K)).
(* A multimap head is no coherence, and goes to itself at the mapped index. *)
Context (mm : mm_name -> K) (view_sound : forall k p, view_ k = Some p -> k = mm p).
Hypothesis has_mm : forall p ix, term_rows K T (mm p) ix = mm_rows mm p ix.
Hypothesis mm_unnamed : forall k m, view_ k = Some m -> name_of k = None.
Hypothesis mm_self : forall k m r, view_ k = Some m -> term_rows K T k d_nil = Some r ->
  terms k d_nil d_nil = Some (len (arity r), former k d_nil (ids (len (arity r)))).
Local Notation D := (planar_dual rule_ T view_ name_of terms).
Local Notation D_ty := (map_ty D). Local Notation D_tm := (map_tm D).
Local Notation D_ctx := (map_ctx D). Local Notation D_sub := (map_sub D).
Local Notation same := (same_name K T).

Lemma put_former k ix n (q : Sub K) : sub_len q = n -> put_tm (Some (n, former k ix (ids n))) q = former k ix q.
Proof. intros L. cbn [put_tm]. rewrite L, Nat.eqb_refl. cbn [tm_in andb]. rewrite ids_in by lia. cbn [subst_tm]. f_equal. rewrite <- L. apply compose_ids. Qed.
(* A typed multimap former is kept. *)
Lemma dual_mm G k m s A : view_ k = Some m -> ok_tm K T G (former k d_nil s) A -> D_tm (former k d_nil s) = former k d_nil (D_sub s).
Proof.
  intros vk d. inversion d as [| |? ? ? r ? row _ ds]; subst.
  change (D_tm (former k d_nil s)) with (put_tm (planar_image rule_ T view_ name_of terms k d_nil d_nil) (D_sub s)).
  unfold planar_image. rewrite (mm_unnamed k m vk). unfold dual_image. rewrite (mm_unnamed k m vk), (mm_self k m r vk row).
  cbn [put_tm]. rewrite map_sub_len, (sub_length T _ _ _ ds), Nat.eqb_refl. cbn [tm_in andb].
  rewrite ids_in by lia. cbn [subst_tm]. f_equal. rewrite <- (sub_length T _ _ _ ds), <- (map_sub_len D s). apply compose_ids.
Qed.

(* A substitution of variables is kept. *)
Lemma all_some_snoc {A} (l : list (option A)) x ys : Generic.all_some (l ++ [x]) = Some ys -> (exists ys', Generic.all_some l = Some ys') /\ exists y, x = Some y.
Proof.
  revert ys. induction l as [|a l IH]; cbn [app Generic.all_some]; intros ys h.
  - destruct x as [y|]; [|discriminate]. split; eexists; reflexivity.
  - destruct a as [a|]; [|discriminate]. destruct (Generic.all_some (l ++ [x])) as [zs|] eqn:e; [|discriminate]. destruct (IH zs eq_refl) as [[ys' e'] ex]. rewrite e'. split; [eexists; reflexivity|exact ex].
Qed.
Lemma dual_vars_only s xs : all_some (map (Generic.var_of (K := K)) (Generic.sub_terms s)) = Some xs -> D_sub s = s.
Proof.
  revert xs. induction s as [|s IH t]; intros xs h; [reflexivity|]. cbn [Generic.sub_terms] in h. rewrite map_app in h. cbn [map] in h.
  destruct (all_some_snoc _ _ _ h) as [[ys e] [y ey]]. cbn [map_sub]. rewrite (IH ys e). destruct t; try discriminate ey. reflexivity.
Qed.

(* The objects of a typed object term are kept. *)
Lemma dual_objects G x xs : ok_tm K T G x star -> Generic.objects view_ x = Some xs -> D_tm x = x.
Proof.
  intros d h. destruct x as [i|D0 A0 s|k ix s]; [reflexivity|discriminate|]. cbn [Generic.objects] in h.
  destruct ix; try discriminate. destruct (view_ k) as [m|] eqn:vk; [|discriminate]. rewrite (dual_mm G k m s star vk d). f_equal.
  destruct m; try discriminate.
  - exact (dual_vars_only s xs h).
  - inversion d as [| |? ? ? r ? row _ ds]; subst. rewrite (view_sound k _ vk), has_mm in row. injection row as <-. now inversion ds.
Qed.

(* A typed node type (X⃗ ▸ Y) is kept: it is a map between objects. *)
Lemma dual_node G B io : ok_ty K T G B -> Generic.node_io view_ B = Some io -> D_ty B = B.
Proof.
  intros d h. destruct B as [|C x y [|g]|C x y]; try discriminate; [|destruct C, y; discriminate h]. destruct C; try discriminate. destruct y as [j| |]; try discriminate.
  cbn [Generic.node_io] in h. destruct (Generic.objects view_ x) as [xs|] eqn:e; [|discriminate].
  inversion d as [|? ? ? ? _ _ dx _| |]; subst. change (D_ty (arr star x (var j))) with (arr star (D_tm x) (var j)). now rewrite (dual_objects G x xs dx e).
Qed.

(* Every entry of a tree context is an object or a node *)
Lemma count_le {A B} (p : A -> bool) (f : A -> list B) l : (forall a, (if p a then 1 else 0) + length (f a) <= 1) -> length (filter p l) + length (flat_map f l) <= length l.
Proof. intros one. induction l as [|c l IH]; [cbn; lia|]. cbn [filter flat_map length]. rewrite length_app. specialize (one c). destruct (p c); cbn [length] in *; lia. Qed.
Lemma count_all {A B} (p : A -> bool) (f : A -> list B) l : (forall a, (if p a then 1 else 0) + length (f a) <= 1) ->
  length (filter p l) + length (flat_map f l) = length l -> forall a, In a l -> p a = true \/ f a <> [].
Proof.
  intros one. induction l as [|a l IH]; [intros _ b []|]. pose proof (count_le p f l one) as le. cbn [filter flat_map length In]. rewrite length_app. intros e b [<-|i].
  - pose proof (one a) as oa. destruct (p a); [now left|right]. intros z. rewrite z in e. cbn [length] in e. lia.
  - apply IH; [|exact i]. pose proof (one a) as oa. destruct (p a); cbn [length] in *; lia.
Qed.
Lemma trees_entries G : Generic.only_trees view_ G = true -> forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.node_io view_ B <> None.
Proof.
  unfold Generic.only_trees, Generic.objs, Generic.all_nodes, Generic.es. rewrite length_map, Nat.eqb_eq. intros e i B inn.
  destruct (count_all (fun '(_, B) => match B with star => true | _ => false end)
    (fun '(i, B) => match Generic.node_io view_ B with Some io => [(i, io)] | None => [] end) _ ltac:(intros [j C]; destruct (Generic.node_io view_ C) as [io|] eqn:e0; destruct C; try discriminate e0; cbn [length]; lia) e (i, B) inn) as [h|h].
  - left. now destruct B.
  - right. destruct (Generic.node_io view_ B); [discriminate|contradiction].
Qed.
Lemma entries_dual G : Multimap.entries (D_ctx G) = map (fun '(i, B) => (i, D_ty B)) (Multimap.entries G).
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [Multimap.entries map_ctx]. now rewrite IH, map_app, map_len. Qed.
(* D keeps a typed context of objects and nodes. *)
Lemma dual_fixed G : ok_ctx K T G -> (forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.node_io view_ B <> None) -> D_ctx G = G.
Proof.
  intros d. induction d as [|G A dG IH dA]; intros h; [reflexivity|]. cbn [map_ctx]. cbn [Multimap.entries] in h.
  rewrite IH by (intros i B inn; apply (h i B), in_or_app; now left). f_equal.
  destruct (h (len G) A ltac:(apply in_or_app; right; now left)) as [->|n]; [reflexivity|]. destruct (Generic.node_io view_ A) as [io|] eqn:e; [|contradiction]. exact (dual_node G A io dA e).
Qed.
(* The operation case: D keeps the pattern itself. *)
Theorem dual_op G0 A0 : ok_ctx K T G0 -> ok_ty K T G0 A0 -> Generic.op_case view_ G0 A0 = true -> D_ctx G0 = G0 /\ D_ty A0 = A0.
Proof.
  intros w d h. unfold Generic.op_case in h. apply andb_true_iff in h as [tr h]. split; [exact (dual_fixed G0 w (trees_entries G0 tr))|].
  destruct (Generic.node_io view_ A0) as [io|] eqn:e; [exact (dual_node G0 A0 io d e)|discriminate].
Qed.
Corollary dual_op_case G0 A0 : ok_ctx K T G0 -> ok_ty K T G0 A0 -> Generic.op_case view_ G0 A0 = true -> Generic.op_case view_ (D_ctx G0) (D_ty A0) = true.
Proof. intros w d h. destruct (dual_op G0 A0 w d h) as [-> ->]. exact h. Qed.

(* ---- A plain coherence over a tree, at a node type: the image is a plain
   coherence over the same tree and type, at the mapped arguments ---- *)
Context (name_of_cell : forall c, name_of (rule_ c) = Some c).
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Hypothesis rows : forall c ix, term_rows K T (rule_ c) ix = coh_rows_with rule_ same extra accept c ix.

Lemma row_parts Dl A G0 A0 keep r : coh_rows_with rule_ same extra accept plain_name (index Dl A G0 A0 keep) = Some r ->
  exists k, full_contraction rule_ Dl = Some (G0, k, keep) /\ subst_ty A k = A0 /\ r = {| premises := [is_sub G0 k Dl]; arity := Dl; result := A |}.
Proof.
  unfold index. cbn [coh_rows_with]. destruct (full_contraction rule_ Dl) as [[[G1 k] l]|] eqn:f; [|discriminate]. destruct (_ && _) eqn:e; [|discriminate]. intros [= <-].
  rewrite !andb_true_iff in e. destruct e as (e1 & e2 & e3 & _). apply (eqb_sound K same (same_name_sound K T)) in e1, e2, e3. subst. now exists k.
Qed.
Lemma renaming_id n : renaming (K := K) (fun i => i) n = ids n.
Proof. unfold renaming, arguments. induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app, fold_left_app, IH. reflexivity. Qed.
Lemma renaming_ext f g n : (forall i, f i = g i) -> renaming (K := K) f n = renaming g n.
Proof. intros e. unfold renaming. f_equal. apply map_ext. intros i. now rewrite e. Qed.
Lemma find_in_spec keep x n : find_in (K := K) keep x n = None \/ exists e, find_in keep x n = Some e /\ var_at keep e = x.
Proof. induction n as [|n IH]; cbn [find_in]; [now left|]. destruct (Nat.eqb_spec (var_at keep n) x); [right; now exists n|exact IH]. Qed.
Lemma lift_id keep x : lift_perm (K := K) keep (fun e => e) x = x.
Proof. unfold lift_perm. destruct (find_in_spec keep x (sub_len keep)) as [->|[e [-> h]]]; [reflexivity|exact h]. Qed.
Lemma lookup_lt (G : Ctx K) i : i < len G -> exists B, lookup G i = Some B.
Proof. induction G as [|G IH A]; cbn [len lookup]; [lia|]. intros lt. destruct (Nat.eqb_spec i (len G)); [now eexists|]. apply IH. lia. Qed.
Lemma fold_ctx (f : nat -> Ty K) H : (forall e, e < len H -> lookup H e = Some (f e)) -> fold_left (fun G e => extend G (f e)) (seq 0 (len H)) empty = H.
Proof.
  induction H as [|H IH B]; intros h; [reflexivity|]. cbn [len]. rewrite seq_S, fold_left_app. cbn [fold_left]. rewrite IH.
  - f_equal. specialize (h (len H) ltac:(cbn [len]; lia)). cbn [lookup] in h. rewrite Nat.eqb_refl in h. now injection h.
  - intros e lt. rewrite <- (h e ltac:(cbn [len]; lia)). cbn [lookup]. now rewrite (proj2 (Nat.eqb_neq e (len H))) by lia.
Qed.
Lemma re_ctx_id (G' : Ctx K) sg tau : (forall e, sg e = e) -> (forall i, tau i = i) -> re_ctx G' sg tau = G'.
Proof.
  intros es et. unfold re_ctx. rewrite (renaming_ext tau (fun i => i)), renaming_id by exact et. apply fold_ctx.
  intros e lt. rewrite es. destruct (lookup_lt G' e lt) as [B ->]. now rewrite (proj1 (subst_ids _)).
Qed.
(* A type with no cells under it is read by no reading, so it is not permuted. *)
Lemma low_reading G0 A0 : Generic.wcell A0 = false -> reading rule_ T view_ G0 A0 = None.
Proof. intros h. unfold reading, Generic.word_reading. now rewrite h. Qed.
Lemma low_perms G0 A0 : Generic.wcell A0 = false -> perms rule_ T view_ G0 A0 = (fun e => e, fun i => i).
Proof. intros h. unfold perms. now rewrite low_reading. Qed.

Hypothesis name_refl : forall k, same k k = true.
Lemma plain_not_mm k : Generic.is_plain rule_ same k = true -> view_ k = None.
Proof.
  intros h. apply (same_name_sound K T) in h. subst k. destruct (view_ (rule_ plain_name)) as [m|] eqn:e; [|reflexivity].
  pose proof (mm_unnamed _ _ e) as n. rewrite name_of_cell in n. discriminate n.
Qed.
Lemma mixed_source x xs : mixed_tm rule_ same x = true -> Generic.objects view_ x = Some xs -> exists i, x = var i /\ xs = [i].
Proof.
  destruct x as [i|D0 A0 s|k ix s]; intros m h; cbn [Generic.objects] in h; [injection h as <-; now exists i|discriminate|].
  exfalso. destruct ix; try discriminate. cbn [mixed_tm] in m. apply andb_true_iff in m as [m _]. rewrite (plain_not_mm k m) in h. discriminate.
Qed.
Lemma mixed_node B io : mixed_ty rule_ same B = true -> Generic.node_io view_ B = Some io -> simple B = true /\ length (fst io) = 1.
Proof.
  intros m h. destruct B as [|C x y [|g]|C x y]; try discriminate; [|destruct C, y; discriminate h]. destruct C; try discriminate. destruct y as [j| |]; try discriminate.
  cbn [Generic.node_io] in h. destruct (Generic.objects view_ x) as [xs|] eqn:e; [|discriminate]. injection h as <-. cbn [mixed_ty] in m. rewrite !andb_true_iff in m.
  destruct (mixed_source x xs (proj1 (proj2 m)) e) as [i [-> ->]]. split; reflexivity.
Qed.
Lemma mixed_trees G0 : (forall i B, In (i, B) (Multimap.entries G0) -> B = star \/ Generic.node_io view_ B <> None) -> mixed_ctx rule_ same G0 = true -> simple_ctx G0 = true.
Proof.
  induction G0 as [|G IH B]; intros h m; [reflexivity|]. cbn [mixed_ctx] in m. apply andb_true_iff in m as [m1 m2]. cbn [Multimap.entries] in h. cbn [simple_ctx].
  rewrite IH; [|intros i C inn; apply (h i C), in_or_app; now left|exact m1].
  destruct (h (len G) B ltac:(apply in_or_app; right; now left)) as [->|n]; [reflexivity|]. destruct (Generic.node_io view_ B) as [io|] eqn:e; [|contradiction]. exact (proj1 (mixed_node B io m2 e)).
Qed.
(* keep is a list of variables of Δ *)
Lemma keep_fixed Dl G0 k keep : full_contraction rule_ Dl = Some (G0, k, keep) -> D_sub keep = keep.
Proof.
  intros f. destruct (ContractRun.full_ok rule_ Dl G0 k keep f) as (G & k1 & l & _ & _ & ys & xs & _ & _ & _ & -> & _).
  enough (all : forall s : Sub K, D_sub s = s -> D_sub (fold_left sub_extend (map var xs) s) = fold_left sub_extend (map var xs) s) by (now apply (all sub_empty)). clear f.
  induction xs as [|x xs IH]; intros s h; [exact h|]. cbn [map fold_left]. apply IH. change (sub_extend (D_sub s) (var x) = sub_extend s (var x)). now rewrite h.
Qed.
(* A coherence that is read at its contraction as an operation goes to one with the same contraction *)
Theorem dual_plain_op G Dl A G0 A0 keep a B : ok_tm K T G (former (rule_ plain_name) (index Dl A G0 A0 keep) a) B -> Generic.op_case view_ G0 A0 = true ->
  exists Dl' A', D_tm (former (rule_ plain_name) (index Dl A G0 A0 keep) a) = former (rule_ plain_name) (index Dl' A' G0 A0 keep) (D_sub a).
Proof.
  intros d op. inversion d as [| |? ? ? r ? row all da]; subst. rewrite rows in row. destruct (row_parts _ _ _ _ _ _ row) as [k [f [eA er]]]. subst r.
  inversion all as [|? ? one more]; subst. inversion one as [| ? ? wD dA | |]; subst. inversion more as [|? ? two _]; subst. inversion two as [| | |? ? ? w0 dk]; subst. cbn [arity result] in *.
  pose proof (sub_length T _ _ _ da) as La. cbn [arity] in La. pose proof (ty_subst K T _ _ _ dk (ctx_scope K T Dl wD) _ dA) as d0.
  destruct (dual_op G0 (subst_ty A k) w0 d0 op) as [e0 eA0]. pose proof (keep_fixed Dl G0 k keep f) as ek.
  set (ix := index Dl A G0 (subst_ty A k) keep).
  assert (eix : map_data D ix = index (D_ctx Dl) (D_ty A) G0 (subst_ty A k) keep) by (transitivity (index (D_ctx Dl) (D_ty A) (D_ctx G0) (D_ty (subst_ty A k)) (D_sub keep)); [reflexivity|now rewrite e0, eA0, ek]).
  change (D_tm (former (rule_ plain_name) ix a)) with (put_tm (planar_image rule_ T view_ name_of terms (rule_ plain_name) ix (map_data D ix)) (D_sub a)).
  unfold planar_image. rewrite name_of_cell, eix. change (arity_of (index (D_ctx Dl) (D_ty A) G0 (subst_ty A k) keep)) with (D_ctx Dl).
  assert (node : exists C x y io, subst_ty A k = arr C x y /\ C = star /\ Generic.node_io view_ (subst_ty A k) = Some io).
  { unfold Generic.op_case in op. apply andb_true_iff in op as [_ op]. destruct (Generic.node_io view_ (subst_ty A k)) as [io|] eqn:en; [|discriminate]. destruct (subst_ty A k) as [|C x y [|g]|C x y]; try discriminate en; [|destruct C, y; discriminate en]. destruct C; try discriminate en. now exists star, x, y, io. }
  assert (hA : Generic.wcell (subst_ty A k) = false) by (destruct node as (C & x & y & io & -> & -> & _); reflexivity).
  assert (tr : Generic.only_trees view_ G0 = true) by (unfold Generic.op_case in op; now apply andb_true_iff in op).
  unfold plain_dual_planar. unfold ix at 1. unfold index at 1 2. cbv beta iota. fold (index Dl A G0 (subst_ty A k) keep). fold ix. fold (index (D_ctx Dl) (D_ty A) G0 (subst_ty A k) keep). rewrite hA.
  destruct (mixed_ctx rule_ same G0 && is_pasting G0) eqn:mp.
  - apply andb_true_iff in mp as [mx ps]. unfold plain_dual. destruct (refl_shape rule_ T ix) eqn:e1.
    { exfalso. destruct (refl_shape_spec rule_ T ix e1) as [H [ls [rest [e _]]]]. unfold ix, index in e. injection e as _ _ eA2 _. destruct node as (C & x & y & io & en & _). rewrite eA2 in en. discriminate en. }
    destruct (arrow_shape rule_ T ix) eqn:e2.
    { destruct (arrow_shape_spec rule_ T ix e2) as [H [ls [rest [e [_ e3]]]]]. cbn zeta in e, e3. pose proof e as e'. unfold ix, index in e'. injection e' as eD2 _ eA2 _. destruct node as (C & x & y & io & en & -> & _). rewrite eA2 in en. cbn [subst_ty] in en. injection en as eH _ _.
      destruct H; try discriminate eH. change (arrow_of rule_ star (var 0) (var 1) (var 2) = former (rule_ plain_name) ix (ids 3)) in e3. exists Dl, A. match goal with |- _ = ?r => set (rhs := r) end. rewrite eD2.
      match goal with |- put_tm (Some (_, ?t)) _ = _ => change t with (arrow_of rule_ star (var 0) (var 1) (var 2)) end. rewrite e3. unfold rhs.
      apply put_former. rewrite map_sub_len, La, eD2. reflexivity. }
    destruct (flat_dual G0 ps (mixed_trees G0 (trees_entries G0 tr) mx)) as (f1 & f2 & f3).
    exists (D_ctx Dl), (D_ty A). unfold general_dual, ix, index. cbv beta iota. cbn [arity_of]. rewrite f1, f2, (proj1 (subst_ids _)), (reorder_id _ keep f3). apply put_former. now rewrite !map_sub_len, map_len.
  - exists (D_ctx Dl), (D_ty A). apply put_former. now rewrite map_sub_len, map_len.
Qed.
(* ---- D keeps the value of a typed map term ---- *)
Fixpoint tr_ind' (P : Generic.tr -> Prop) (lf : P Generic.Lf) (nd : forall n cs, Forall P cs -> P (Generic.Nd n cs)) (t : Generic.tr) {struct t} : P t :=
  match t with
  | Generic.Lf => lf
  | Generic.Nd n cs => nd n cs ((fix go (cs : list Generic.tr) : Forall P cs := match cs with [] => Forall_nil _ | c :: cs => Forall_cons _ (tr_ind' P lf nd c) (go cs) end) cs)
  end.
Lemma all_some_mono {A B} (F G : A -> option B) cs ys : (forall c y, In c cs -> F c = Some y -> G c = Some y) -> Generic.all_some (map F cs) = Some ys -> Generic.all_some (map G cs) = Some ys.
Proof.
  revert ys. induction cs as [|c cs IH]; intros ys h e; [exact e|]. cbn [map Generic.all_some] in *.
  destruct (F c) as [y|] eqn:ec; [|discriminate]. rewrite (h c y (or_introl eq_refl) ec).
  destruct (Generic.all_some (map F cs)) as [zs|] eqn:ez; [|discriminate]. rewrite (IH zs (fun c' y' i => h c' y' (or_intror i)) eq_refl). exact e.
Qed.
Lemma replace_mono (f g : nat -> option Generic.tr) t u : (forall n w, f n = Some w -> g n = Some w) -> Generic.replace f t = Some u -> Generic.replace g t = Some u.
Proof.
  intros h. revert u. induction t as [|n cs IH] using tr_ind'; intros u e; [exact e|]. cbn [Generic.replace] in *.
  destruct (f n) as [w|] eqn:en; [|discriminate]. rewrite (h n w en).
  destruct (Generic.all_some (map (Generic.replace f) cs)) as [cs'|] eqn:ec; [|discriminate].
  rewrite (all_some_mono (Generic.replace f) (Generic.replace g) cs cs'); [exact e| |exact ec].
  intros c y i ey. rewrite Forall_forall in IH. exact (IH c i y ey).
Qed.
Lemma sub_terms_dual s : Generic.sub_terms (D_sub s) = map D_tm (Generic.sub_terms s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [map_sub Generic.sub_terms]. now rewrite IH, map_app. Qed.
Lemma args_typed G s E : ok_sub K T G s E -> forall n a, nth_error (Generic.sub_terms s) n = Some a -> exists B, inhabited (ok_tm K T G a B).
Proof.
  intros d. induction d as [|G s E t A ds IH dt]; intros n a e; [destruct n; discriminate|]. cbn [Generic.sub_terms] in e.
  destruct (Nat.lt_ge_cases n (length (Generic.sub_terms s))) as [lt|ge].
  - rewrite nth_error_app1 in e by exact lt. exact (IH n a e).
  - rewrite nth_error_app2 in e by exact ge. destruct (n - length (Generic.sub_terms s)) as [|m]; cbn [nth_error] in e; [|destruct m; discriminate]. injection e as <-. exact (ex_intro _ _ (inhabits dt)).
Qed.
Lemma typed_args G k ix s B : ok_tm K T G (former k ix s) B -> forall n a, nth_error (Generic.sub_terms s) n = Some a -> exists B, inhabited (ok_tm K T G a B).
Proof. intros d. inversion d as [| |? ? ? r ? _ _ ds]; subst. exact (args_typed G s _ ds). Qed.
Theorem value_dual fuel : forall G t B v, ok_tm K T G t B -> Generic.value rule_ same view_ fuel G t = Some v -> Generic.value rule_ same view_ fuel G (D_tm t) = Some v.
Proof.
  induction fuel as [|f IH]; intros G t B v d e; [discriminate|].
  assert (pt : forall n w, match nth_error (Generic.sub_terms (match t with former _ _ s => s | _ => sub_empty end)) n with Some a => Generic.value rule_ same view_ f G a | None => None end = Some w ->
    match nth_error (Generic.sub_terms (D_sub (match t with former _ _ s => s | _ => sub_empty end))) n with Some a => Generic.value rule_ same view_ f G a | None => None end = Some w).
  { intros n w h. rewrite sub_terms_dual, nth_error_map. destruct (nth_error _ n) as [a|] eqn:en; [|discriminate]. cbn [option_map].
    destruct t as [| |k ix s]; [destruct n; discriminate..|]. destruct (typed_args G k ix s B d n a en) as [B' [da]]. exact (IH G a B' w da h). }
  destruct t as [i|D0 A0 s|k ix s]; [exact e|discriminate|]. cbn [Generic.value] in e.
  destruct ix as [|Dl ls rest| | |]; try discriminate e.
  - destruct (view_ k) as [[n| |a b c]|] eqn:vk; try discriminate e. rewrite (dual_mm G k _ s B vk d). cbn [Generic.value]. rewrite vk.
    rewrite sub_terms_dual, !nth_error_map. destruct (nth_error (Generic.sub_terms s) (a + c + b + 3)) as [ft|] eqn:e1; [|discriminate]. destruct (nth_error (Generic.sub_terms s) (a + c + b + 4)) as [gt|] eqn:e2; [|discriminate].
    cbn [option_map]. destruct (Generic.value rule_ same view_ f G ft) as [fv|] eqn:v1; [|discriminate]. destruct (Generic.value rule_ same view_ f G gt) as [gv|] eqn:v2; [|discriminate].
    destruct (typed_args G k d_nil s B d _ _ e1) as [B1 [d1]]. destruct (typed_args G k d_nil s B d _ _ e2) as [B2 [d2]].
    rewrite (IH G ft B1 fv d1 v1), (IH G gt B2 gv d2 v2). exact e.
  - destruct ls; [|discriminate e]. destruct rest as [| |A rest| |]; try discriminate e. destruct rest as [|G0 ms rest| | |]; try discriminate e. destruct ms; [|discriminate e].
    destruct rest as [| |A0 rest| |]; try discriminate e. destruct rest as [| | | |keep rest]; try discriminate e. destruct rest; try discriminate e.
    destruct (Generic.is_plain rule_ same k) eqn:pk; [|discriminate e]. destruct (Generic.op_case view_ G0 A0) eqn:op; [|discriminate e]. cbn [andb] in e.
    apply (same_name_sound K T) in pk. subst k. change (d_ctx Dl [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) with (index Dl A G0 A0 keep) in *.
    destruct (dual_plain_op G Dl A G0 A0 keep s B d op) as (Dl' & A' & ->). unfold index. cbn [Generic.value]. unfold Generic.is_plain. rewrite name_refl, op. cbn [andb].
    destruct (Generic.total view_ G0 []) as [[[tree ls] r]|]; [|discriminate e]. refine (replace_mono _ _ tree v _ e). intros n w. unfold Generic.kept. destruct (nth_error (Generic.sub_terms keep) n) as [[m| |]|]; try discriminate. exact (pt m w).
Qed.

(* ---- The coherence case: D swaps the two sides, and the check is symmetric ---- *)
Lemma tr_eqb_sound t u : Generic.tr_eqb t u = true -> t = u.
Proof.
  revert u. induction t as [|n cs IH] using tr_ind'; intros [|m ds] e; try discriminate; [reflexivity|]. cbn [Generic.tr_eqb] in e.
  apply andb_true_iff in e as [en e]. apply Nat.eqb_eq in en. subst m. f_equal. revert ds e. induction IH as [|c cs hc _ IHcs]; intros [|d ds] e; try discriminate; [reflexivity|].
  apply andb_true_iff in e as [e1 e2]. f_equal; [exact (hc d e1)|exact (IHcs ds e2)].
Qed.
Theorem dual_coh_case G0 B s t : ok_ctx K T G0 -> ok_ty K T G0 B -> ok_tm K T G0 s B -> ok_tm K T G0 t B ->
  Generic.coh_case rule_ same view_ G0 B s t = true -> Generic.coh_case rule_ same view_ (D_ctx G0) (D_ty B) (D_tm t) (D_tm s) = true.
Proof.
  intros w dB ds dt h. unfold Generic.coh_case in *. destruct B as [|C x y [|g]|C x y]; try discriminate h; destruct C; try discriminate h.
  destruct (Generic.vvalue rule_ same view_ G0 s) as [v|] eqn:ev; [|discriminate h]. destruct (Generic.vvalue rule_ same view_ G0 t) as [u|] eqn:eu; [|discriminate h].
  rewrite !andb_true_iff in h. destruct h as [[[tr eq] nodes] objs]. pose proof (tr_eqb_sound _ _ eq) as <-.
  rewrite (dual_fixed G0 w (trees_entries G0 tr)). change (D_ty (arr star x y)) with (arr star (D_tm x) (D_tm y)).
  rewrite (Generic.vvalue_of _ _ _ _ _ _ _ (value_dual _ G0 t _ v dt eu)), (Generic.vvalue_of _ _ _ _ _ _ _ (value_dual _ G0 s _ v ds ev)). rewrite tr, eq, nodes. cbn [andb].
  destruct (Generic.node_io view_ (arr star x y)) as [io|] eqn:en.
  - change (arr star (D_tm x) (D_tm y)) with (D_ty (arr star x y)). now rewrite (dual_node G0 _ io dB en), en.
  - rewrite forallb_forall in objs |- *. intros z i. specialize (objs z i). apply orb_true_iff in objs as [o|o]; [now rewrite o|discriminate].
Qed.
(* At the type of the pattern: D A₀ is again a type that the case reads. *)
Corollary dual_coh_side G0 A0 B s t : ok_ctx K T G0 -> ok_ty K T G0 A0 -> ({A0 = arr B s t} + {A0 = eqv B s t}) ->
  Generic.coh_case rule_ same view_ G0 B s t = true -> Generic.tree_side rule_ same view_ (D_ctx G0) (D_ty A0) = true.
Proof.
  intros w d form h. assert (parts : ok_ty K T G0 B * ok_tm K T G0 s B * ok_tm K T G0 t B).
  { destruct form as [->| ->]; inversion d; subst; repeat split; assumption. }
  destruct parts as [[dB ds] dt]. pose proof (dual_coh_case G0 B s t w dB ds dt h) as h'.
  unfold Generic.coh_case in h. destruct B as [|C x y [|g]|C x y]; try discriminate h; destruct C; try discriminate h.
  destruct form as [->| ->].
  - change (D_ty (arr (arr star x y) s t)) with (arr (arr star (D_tm x) (D_tm y)) (D_tm t) (D_tm s)). cbn [Generic.tree_side]. change (D_ty (arr star x y)) with (arr star (D_tm x) (D_tm y)) in h'. now rewrite h'.
  - change (D_ty (eqv (arr star x y) s t)) with (eqv (arr star (D_tm x) (D_tm y)) (D_tm t) (D_tm s)). cbn [Generic.tree_side]. change (D_ty (arr star x y)) with (arr star (D_tm x) (D_tm y)) in h'. now rewrite h'.
Qed.
Corollary dual_op_side G0 A0 : ok_ctx K T G0 -> ok_ty K T G0 A0 -> Generic.op_case view_ G0 A0 = true -> Generic.tree_side rule_ same view_ (D_ctx G0) (D_ty A0) = true.
Proof.
  intros w d h. destruct (dual_op G0 A0 w d h) as [-> ->]. unfold Generic.op_case in h. destruct A0 as [|C x y [|g]|C x y]; try (rewrite andb_false_r in h; discriminate).
  - destruct C; [|rewrite andb_false_r in h; discriminate..]. exact h.
  - destruct C, y; rewrite andb_false_r in h; discriminate.
Qed.

(* ---- The cell case: D reverses the chain of cells ---- *)
Definition is_cell (B : Ty K) : bool := match B with
  | arr C (var _) (var _) => match Generic.node_io view_ C with Some _ => true | None => false end | _ => false end.
Lemma count_le2 {A B C} (p : A -> bool) (f : A -> list B) (g : A -> list C) l : (forall a, (if p a then 1 else 0) + length (f a) + length (g a) <= 1) ->
  length (filter p l) + length (flat_map f l) + length (flat_map g l) <= length l.
Proof. intros one. induction l as [|c l IH]; [cbn; lia|]. cbn [filter flat_map length]. rewrite !length_app. specialize (one c). destruct (p c); cbn [length] in *; lia. Qed.
Lemma count_all2 {A B C} (p : A -> bool) (f : A -> list B) (g : A -> list C) l : (forall a, (if p a then 1 else 0) + length (f a) + length (g a) <= 1) ->
  length (filter p l) + length (flat_map f l) + length (flat_map g l) = length l -> forall a, In a l -> p a = true \/ f a <> [] \/ g a <> [].
Proof.
  intros one. induction l as [|a l IH]; [intros _ b []|]. pose proof (count_le2 p f g l one) as le. cbn [filter flat_map length In]. rewrite !length_app. intros e b [<-|i].
  - pose proof (one a) as oa. destruct (p a); [now left|right]. destruct (f a); [right|left; discriminate]. intros z. rewrite z in e. cbn [length] in e. lia.
  - apply IH; [|exact i]. pose proof (one a) as oa. destruct (p a); cbn [length] in *; lia.
Qed.
Lemma cell_entries G : Nat.eqb (length (Generic.objs G) + length (Generic.all_nodes view_ G) + length (Generic.cells view_ G)) (length (Generic.es G)) = true ->
  forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.node_io view_ B <> None \/ is_cell B = true.
Proof.
  unfold Generic.objs, Generic.all_nodes, Generic.cells, Generic.es. rewrite length_map, Nat.eqb_eq. intros e i B inn.
  set (p0 := fun '(_, B) => match B with star => true | _ => false end) in *.
  set (f0 := fun '(i, B) => match Generic.node_io view_ B with Some io => [(i, io)] | None => [] end) in *.
  set (g0 := fun '(i, B) => match B with arr C (var a) (var b) => match Generic.node_io view_ C with Some _ => [(i, (a, b))] | None => [] end | _ => [] end) in *.
  destruct (count_all2 p0 f0 g0 _
    ltac:(intros [j C]; unfold p0, f0, g0; destruct C as [|C0 x y [|gC]|C0 x y]; [cbn; lia| |destruct C0, x, y; cbn; lia|cbn; lia];
          destruct (Generic.node_io view_ (arr C0 x y)) as [io|] eqn:e0;
          [destruct C0; [|discriminate e0..]; destruct x, y; cbn; lia|destruct x as [|? ? ?|? ? ?], y as [|? ? ?|? ? ?]; cbn; try lia; destruct (Generic.node_io view_ C0); cbn; lia])
    e (i, B) inn) as [h|[h|h]].
  - left. unfold p0 in h. now destruct B.
  - right; left. unfold f0 in h. now destruct (Generic.node_io view_ B).
  - right; right. unfold g0 in h. unfold is_cell. destruct B as [|C x y [|gB]|C x y]; try contradiction; destruct x, y; try contradiction; destruct (Generic.node_io view_ C); first [reflexivity|contradiction].
Qed.
Lemma entry_typed G : ok_ctx K T G -> forall i B, In (i, B) (Multimap.entries G) -> exists G', inhabited (ok_ty K T G' B).
Proof.
  intros d. induction d as [|G A dG IH dA]; intros i B inn; [destruct inn|]. cbn [Multimap.entries] in inn. apply in_app_or in inn as [inn|[e|[]]].
  - exact (IH i B inn).
  - injection e as _ <-. exact (ex_intro _ G (inhabits dA)).
Qed.
Lemma dual_cell_entry G B : ok_ty K T G B -> is_cell B = true -> exists C a b, B = arr C (var a) (var b) /\ D_ty B = arr C (var b) (var a) /\ Generic.node_io view_ C <> None.
Proof.
  intros d h. unfold is_cell in h. destruct B as [|C x y [|gB]|C x y]; try discriminate; [|destruct x, y; discriminate h]. destruct x as [a| |]; try discriminate. destruct y as [b| |]; try discriminate.
  destruct (Generic.node_io view_ C) as [io|] eqn:e; [|discriminate]. exists C, a, b. split; [reflexivity|]. split; [|now rewrite e].
  inversion d as [|? ? ? ? _ dC _ _| |]; subst. pose proof (dual_node G C io dC e) as eC.
  destruct C as [|C0 x y [|gC]|C0 x y]; try discriminate e; [|destruct C0, y; discriminate e]. destruct C0; try discriminate e.
  change (D_ty (arr (arr star x y) (var a) (var b))) with (arr (D_ty (arr star x y)) (var b) (var a)). now rewrite eC.
Qed.
Lemma flat_map_map' {A B C} (f : B -> list C) (g : A -> B) l : flat_map f (map g l) = flat_map (fun x => f (g x)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [map flat_map]. now rewrite IH. Qed.
Lemma flat_map_ext_in' {A C} (f g : A -> list C) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn [flat_map]. rewrite (h a (or_introl eq_refl)), IH by (intros x i; apply h; now right). reflexivity. Qed.
Lemma map_flat_map' {A B C} (h : B -> C) (g : A -> list B) l : map h (flat_map g l) = flat_map (fun x => map h (g x)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [flat_map]. now rewrite map_app, IH. Qed.
Lemma objs_dual G : Generic.objs (D_ctx G) = Generic.objs G.
Proof.
  unfold Generic.objs, Generic.es. rewrite entries_dual. induction (Multimap.entries G) as [|[i B] l IH]; [reflexivity|]. cbn [map filter].
  destruct B as [|C x y [|g]|C x y]; cbn [map_ty]; [cbn [map]; now rewrite IH|..]; [unfold directed|unfold directed_gap|unfold directed_eqv]; destruct (reverse _ _); exact IH.
Qed.
Lemma es_len_dual G : length (Generic.es (D_ctx G)) = length (Generic.es G). Proof. unfold Generic.es. now rewrite entries_dual, length_map. Qed.
Section Kinds.
Variable G : Ctx K.
Hypothesis wG : ok_ctx K T G.
Hypothesis kinds : forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.node_io view_ B <> None \/ is_cell B = true.
Lemma nodes_dual : Generic.all_nodes view_ (D_ctx G) = Generic.all_nodes view_ G.
Proof.
  unfold Generic.all_nodes, Generic.es. rewrite entries_dual, flat_map_map'. apply flat_map_ext_in'. intros [i B] inn. cbn beta iota.
  destruct (entry_typed G wG i B inn) as [G' [dB]]. destruct (kinds i B inn) as [->|[n|c]]; [reflexivity|..].
  - destruct (Generic.node_io view_ B) as [io|] eqn:e; [|contradiction]. now rewrite (dual_node G' B io dB e), e.
  - destruct (dual_cell_entry G' B dB c) as (C & a & b & -> & -> & nC). destruct C as [|? ? ? ?|? ? ?]; [contradiction|reflexivity|reflexivity].
Qed.
Lemma cells_dual : Generic.cells view_ (D_ctx G) = map swap_cell (Generic.cells view_ G).
Proof.
  unfold Generic.cells, Generic.es. rewrite entries_dual, flat_map_map', map_flat_map'. apply flat_map_ext_in'. intros [i B] inn. cbn beta iota.
  destruct (entry_typed G wG i B inn) as [G' [dB]]. destruct (kinds i B inn) as [->|[n|c]]; [reflexivity|..].
  - destruct (Generic.node_io view_ B) as [io|] eqn:e; [|contradiction]. rewrite (dual_node G' B io dB e).
    destruct B as [|C x y [|g]|C x y]; try discriminate e; [|destruct C, y; discriminate e]. destruct C; try discriminate e. destruct x, y; reflexivity.
  - destruct (dual_cell_entry G' B dB c) as (C & a & b & -> & -> & nC). destruct (Generic.node_io view_ C); [reflexivity|contradiction].
Qed.
End Kinds.
Lemma total_same G1 G2 d : Generic.all_nodes view_ G1 = Generic.all_nodes view_ G2 -> Generic.objs G1 = Generic.objs G2 -> Generic.total view_ G1 d = Generic.total view_ G2 d.
Proof.
  intros eN eO. unfold Generic.total, Generic.linear, Generic.all_inputs, Generic.all_outputs, Generic.leaves_of, Generic.grow, Generic.producer, Generic.nodes. now rewrite eN, eO.
Qed.
Lemma total_mem G d1 d2 : (forall x, Generic.mem x d1 = Generic.mem x d2) -> Generic.total view_ G d1 = Generic.total view_ G d2.
Proof.
  intros h. assert (e : Generic.nodes view_ G d1 = Generic.nodes view_ G d2) by (unfold Generic.nodes; apply filter_ext; intros [i io]; now rewrite h).
  unfold Generic.total, Generic.linear, Generic.all_inputs, Generic.all_outputs, Generic.leaves_of, Generic.grow, Generic.producer. now rewrite e.
Qed.
Lemma mem_rev x l : Generic.mem x (rev l) = Generic.mem x l.
Proof.
  unfold Generic.mem. apply Bool.eq_iff_eq_true. rewrite !existsb_exists. split; intros [y [i q]]; exists y; (split; [|exact q]).
  - exact (proj2 (in_rev l y) i).
  - exact (proj1 (in_rev l y) i).
Qed.
Lemma tl_rev {A} (l : list A) : tl (rev l) = rev (removelast l).
Proof.
  induction l as [|x q IH]; [reflexivity|]. destruct q as [|y q]; [reflexivity|].
  change (removelast (x :: y :: q)) with (x :: removelast (y :: q)). cbn [rev]. cbn [rev] in IH.
  destruct (rev q ++ [y]) as [|z r] eqn:e; [destruct (rev q); discriminate|]. cbn [tl app]. cbn [tl] in IH. now rewrite IH.
Qed.
Lemma removelast_rev {A} (l : list A) : removelast (rev l) = rev (tl l).
Proof. rewrite <- (rev_involutive (removelast (rev l))), <- tl_rev, rev_involutive. reflexivity. Qed.
Definition node_at (G : Ctx K) (n : nat) := match lookup G n with Some B => Generic.node_io view_ B | None => None end.
Theorem value_ctx fuel : forall G1 G2 t v, (forall n, node_at G1 n = node_at G2 n) -> Generic.value rule_ same view_ fuel G1 t = Some v -> Generic.value rule_ same view_ fuel G2 t = Some v.
Proof.
  induction fuel as [|f IH]; intros G1 G2 t v h e; [discriminate|].
  destruct t as [i|D0 A0 s|k ix s]; cbn [Generic.value] in *.
  - specialize (h i). unfold node_at in h. destruct (lookup G1 i) as [B1|]; [|discriminate]. destruct (lookup G2 i) as [B2|]; [rewrite <- h; exact e|rewrite h in e; discriminate].
  - discriminate.
  - destruct ix as [|Dl ls rest| | |]; try discriminate e.
    + destruct (view_ k) as [[n| |a b c]|]; try discriminate e.
      destruct (nth_error (Generic.sub_terms s) (a + c + b + 3)) as [ft|]; [|discriminate]. destruct (nth_error (Generic.sub_terms s) (a + c + b + 4)) as [gt|]; [|discriminate].
      destruct (Generic.value rule_ same view_ f G1 ft) as [fv|] eqn:v1; [|discriminate]. destruct (Generic.value rule_ same view_ f G1 gt) as [gv|] eqn:v2; [|discriminate].
      rewrite (IH G1 G2 ft fv h v1), (IH G1 G2 gt gv h v2). exact e.
    + destruct ls; [|discriminate e]. destruct rest as [| |A rest| |]; try discriminate e. destruct rest as [|G0 ms rest| | |]; try discriminate e. destruct ms; [|discriminate e].
      destruct rest as [| |A0 rest| |]; try discriminate e. destruct rest as [| | | |keep rest]; try discriminate e. destruct rest; try discriminate e.
      destruct (Generic.is_plain rule_ same k && Generic.op_case view_ G0 A0); [|discriminate e].
      destruct (Generic.total view_ G0 []) as [[[tree ls] r]|]; [|discriminate e]. refine (replace_mono _ _ tree v _ e).
      intros n w hw. destruct (Generic.kept keep s n) as [a|]; [|discriminate]. exact (IH G1 G2 a w h hw).
Qed.
Lemma lookup_entries (G : Ctx K) n B : lookup G n = Some B -> In (n, B) (Multimap.entries G).
Proof.
  induction G as [|G IH A]; cbn [lookup Multimap.entries]; [discriminate|]. destruct (Nat.eqb_spec n (len G)) as [->|ne]; intros e.
  - injection e as ->. apply in_or_app. right. now left.
  - apply in_or_app. left. exact (IH e).
Qed.
Lemma lookup_dual G n : lookup (D_ctx G) n = option_map D_ty (lookup G n).
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [map_ctx lookup]. rewrite map_len. now destruct (Nat.eqb n (len G)). Qed.
Lemma node_at_dual G : ok_ctx K T G -> (forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.node_io view_ B <> None \/ is_cell B = true) ->
  forall n, node_at (D_ctx G) n = node_at G n.
Proof.
  intros w kinds n. unfold node_at. rewrite lookup_dual. destruct (lookup G n) as [B|] eqn:l; [|reflexivity]. cbn [option_map].
  pose proof (lookup_entries G n B l) as inn. destruct (entry_typed G w n B inn) as [G' [dB]]. destruct (kinds n B inn) as [->|[nd|c]]; [reflexivity|..].
  - destruct (Generic.node_io view_ B) as [io|] eqn:e; [|contradiction]. now rewrite (dual_node G' B io dB e), e.
  - destruct (dual_cell_entry G' B dB c) as (C & a & b & -> & -> & nC). destruct C as [|? ? ? ?|? ? ?]; [contradiction|reflexivity|reflexivity].
Qed.
Lemma forallb_map' {A B} (f : B -> bool) (g : A -> B) l : forallb f (map g l) = forallb (fun x => f (g x)) l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [map forallb]. now rewrite IH. Qed.
Lemma srcs_swap cs : map (fun '(_, (a', _)) => a') (map swap_cell cs) = map (fun '(_, (_, b')) => b') cs.
Proof. rewrite map_map. apply map_ext. now intros [i [a b]]. Qed.
Lemma tgts_swap cs : map (fun '(_, (_, b')) => b') (map swap_cell cs) = map (fun '(_, (a', _)) => a') cs.
Proof. rewrite map_map. apply map_ext. now intros [i [a b]]. Qed.
Lemma tgts_is cs : map (fun '(_, (_, b')) => b') cs = tgts cs. Proof. unfold tgts. apply map_ext. now intros [i [a b]]. Qed.

Lemma forallb_ext_in' {A} (f g : A -> bool) l : (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn [forallb]. rewrite (h a (or_introl eq_refl)), IH by (intros x i; apply h; now right). reflexivity. Qed.
Lemma U_swap1 cs : forallb (fun '(_, (a, _)) => Generic.count a (map (fun '(_, (a', _)) => a') (map swap_cell cs)) <=? 1) (map swap_cell cs) =
  forallb (fun '(_, (_, b)) => Generic.count b (map (fun '(_, (_, b')) => b') cs) <=? 1) cs.
Proof. rewrite srcs_swap, forallb_map'. apply forallb_ext_in'. now intros [i [a b]] _. Qed.
Lemma U_swap2 cs : forallb (fun '(_, (_, b)) => Generic.count b (map (fun '(_, (_, b')) => b') (map swap_cell cs)) <=? 1) (map swap_cell cs) =
  forallb (fun '(_, (a, _)) => Generic.count a (map (fun '(_, (a', _)) => a') cs) <=? 1) cs.
Proof. rewrite tgts_swap, forallb_map'. apply forallb_ext_in'. now intros [i [a b]] _. Qed.
Section Kinds2.
Variable G : Ctx K.
Hypothesis wG : ok_ctx K T G.
Hypothesis kinds : forall i B, In (i, B) (Multimap.entries G) -> B = star \/ Generic.node_io view_ B <> None \/ is_cell B = true.
(* D changes an entry at most by swapping the ends of a cell between nodes *)
Lemma entry_dual i B : In (i, B) (Multimap.entries G) -> D_ty B = B \/ exists C a b, B = arr C (var a) (var b) /\ D_ty B = arr C (var b) (var a) /\ C <> star.
Proof.
  intros inn. destruct (entry_typed G wG i B inn) as [G' [dB]]. destruct (kinds i B inn) as [->|[n|c]]; [now left|..].
  - left. destruct (Generic.node_io view_ B) as [io|] eqn:e; [|contradiction]. exact (dual_node G' B io dB e).
  - right. destruct (dual_cell_entry G' B dB c) as (C & a & b & -> & e & nC). exists C, a, b. split; [reflexivity|]. split; [exact e|]. intros ->. contradiction.
Qed.
Lemma out_entry i B : In (i, B) (Multimap.entries G) -> Generic.out_of view_ (D_ty B) = Generic.out_of view_ B /\ (match D_ty B with star => true | _ => false end) = (match B with star => true | _ => false end).
Proof. intros inn. destruct (entry_dual i B inn) as [->|(C & a & b & -> & -> & nC)]; [now split|]. destruct C; [contradiction|now split..]. Qed.
Lemma vout_dual n : Generic.vout view_ (D_ctx G) n = Generic.vout view_ G n.
Proof.
  unfold Generic.vout. rewrite lookup_dual. destruct (lookup G n) as [B|] eqn:l; [|reflexivity]. cbn [option_map].
  exact (proj1 (out_entry n B (lookup_entries G n B l))).
Qed.
Lemma rep_of_dual y : Generic.rep_of view_ (D_ctx G) y = Generic.rep_of view_ G y.
Proof. unfold Generic.rep_of. now rewrite (nodes_dual G wG kinds). Qed.
Lemma length_filter_map' {A B} (p : B -> bool) (f : A -> B) l : length (filter p (map f l)) = length (filter (fun x => p (f x)) l).
Proof. induction l as [|a l IH]; [reflexivity|]. cbn [map filter]. destruct (p (f a)); cbn [length]; now rewrite IH. Qed.
Lemma filter_ext_in' {A} (p q : A -> bool) l : (forall x, In x l -> p x = q x) -> filter p l = filter q l.
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn [filter]. rewrite (h a (or_introl eq_refl)), IH by (intros x i; apply h; now right). reflexivity. Qed.
(* D keeps the tree of the parts of a tree context *)
Lemma wparts_dual : option_map Generic.w_tree (Generic.wparts_of view_ (D_ctx G)) = option_map Generic.w_tree (Generic.wparts_of view_ G).
Proof.
  unfold Generic.wparts_of. rewrite (nodes_dual G wG kinds), objs_dual. cbv zeta.
  assert (rp : forall n, (match Generic.vout view_ (D_ctx G) n with Some y => match Generic.rep_of view_ (D_ctx G) y with Some (r, _) => r | None => n end | None => n end) =
    (match Generic.vout view_ G n with Some y => match Generic.rep_of view_ G y with Some (r, _) => r | None => n end | None => n end)) by (intros n; rewrite vout_dual; destruct (Generic.vout view_ G n); [now rewrite rep_of_dual|reflexivity]).
  match goal with |- option_map _ (if ?a && ?b then match Generic.total _ _ ?d with _ => _ end else _) = option_map _ (if ?a' && ?b' then match Generic.total _ _ ?d' with _ => _ end else _) =>
    assert (ea : a = a'); [|assert (eb : b = b'); [|assert (ed : d = d')]] end.
  - unfold Generic.es. rewrite entries_dual, length_map, length_filter_map'. f_equal. f_equal. f_equal. apply filter_ext_in'. intros [i B] inn. cbn beta iota.
    destruct (out_entry i B inn) as [eo es_]. destruct B; destruct (D_ty _); try discriminate es_; try reflexivity; now rewrite eo.
  - apply forallb_ext_in'. intros [i io] _. cbn beta iota. now rewrite rep_of_dual.
  - f_equal. apply filter_ext_in'. intros [i io] _. cbn beta iota. now rewrite rp.
  - rewrite ea, eb, ed, (total_same (D_ctx G) G _ (nodes_dual G wG kinds) (objs_dual G)). destruct (_ && _); [|reflexivity]. destruct (Generic.total view_ G _) as [[[? ?] ?]|]; reflexivity.
Qed.
(* The two ends of a cell are nodes of one vertex *)
Lemma cell_ends i a b : In (i, (a, b)) (Generic.cells view_ G) -> Generic.vout view_ G a = Generic.vout view_ G b.
Proof.
  intros inn. unfold Generic.cells, Generic.es in inn. apply in_flat_map in inn as [[i' B'] [ie h]].
  destruct B' as [|C x y' [|g]|C x y']; try destruct h; [|destruct x, y'; destruct h]. destruct x as [a'| |]; try destruct h. destruct y' as [b'| |]; try destruct h.
  destruct (Generic.node_io view_ C); [|destruct h]. destruct h as [e|[]]. injection e as -> -> ->.
  destruct (entry_prefix T G wG i _ ie) as [G' [[d] pre]]. inversion d as [|? ? ? ? _ _ da db| |]; subst.
  inversion da as [? ? ? la| |]; subst. inversion db as [? ? ? lb| |]; subst. unfold Generic.vout. now rewrite (pre _ _ la), (pre _ _ lb).
Qed.
(* D keeps the gap of the cells *)
Theorem cell_gap_dual g : Generic.cell_gap view_ (D_ctx G) g = Generic.cell_gap view_ G g.
Proof.
  unfold Generic.cell_gap. rewrite (cells_dual G wG kinds). destruct (Generic.cells view_ G) as [|[i [a b]] cs] eqn:ec; [reflexivity|]. cbn [map swap_cell].
  pose proof wparts_dual as wp. destruct (Generic.wparts_of view_ (D_ctx G)) as [p'|], (Generic.wparts_of view_ G) as [p|]; try discriminate wp; [|reflexivity].
  injection wp as wp. rewrite wp. cbn [tgt fst snd]. rewrite vout_dual, <- (cell_ends i a b) by (rewrite ec; now left).
  destruct (Generic.vout view_ G a) as [y|]; [|reflexivity]. now rewrite rep_of_dual.
Qed.
End Kinds2.
Theorem dual_cell_case G0 B s t : ok_ctx K T G0 -> ok_ty K T G0 B -> ok_tm K T G0 s B -> ok_tm K T G0 t B ->
  Generic.cell_case rule_ same view_ G0 B s t = true -> Generic.cell_case rule_ same view_ (D_ctx G0) (D_ty B) (D_tm t) (D_tm s) = true.
Proof.
  intros w dB ds dt h. unfold Generic.cell_case in *. cbv zeta in *.
  remember (Generic.cells view_ G0) as cs eqn:ecs. destruct cs as [|c0 cs']; [discriminate h|]. set (cs := c0 :: cs') in *.
  destruct (filter _ cs) as [|[i0 [n0 b0]] [|? ?]] eqn:est; try discriminate h.
  rewrite !andb_true_iff in h. destruct h as [[[[L U1] U2] cnt] rest]. apply Nat.eqb_eq in L.
  assert (kinds := cell_entries G0 ltac:(rewrite <- ecs; exact cnt)).
  rewrite (cells_dual G0 w kinds), <- ecs.
  assert (U2' : forall e, In e cs -> Generic.count (tgt e) (tgts cs) <= 1).
  { intros e ie. rewrite forallb_forall in U2. specialize (U2 e ie). rewrite tgts_is in U2. destruct e as [i [a b]]. now apply Nat.leb_le in U2. }
  assert (first' : forall e, In e cs -> tgt e <> n0).
  { assert (inn : In (i0, (n0, b0)) (filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) cs)) cs)) by (rewrite est; now left).
    apply filter_In in inn as [_ q]. apply negb_true_iff in q. intros [i [a b]] ie eq. cbn [tgt fst snd] in eq. subst b.
    assert (z : existsb (fun '(_, (_, b)) => Nat.eqb n0 b) cs = true) by (apply existsb_exists; exists (i, (a, n0)); split; [exact ie|apply Nat.eqb_refl]). congruence. }
  destruct (swapped_starts cs n0 L U2' first' ltac:(discriminate)) as [i1 [b1 est']].
  change (filter _ (map swap_cell cs)) with (starts (map swap_cell cs)). rewrite est'.
  assert (em : map swap_cell cs = swap_cell c0 :: map swap_cell cs') by reflexivity. rewrite em at 1. cbv beta iota.
  rewrite length_map, (chain_back (length cs) cs n0 L U2' (length cs) (le_n _)), firstn_all2 by lia.
  set (p := chain (length cs) cs n0) in *.
  rewrite length_rev, L, Nat.eqb_refl, U_swap1, U_swap2, U2, U1, objs_dual, (nodes_dual G0 w kinds), es_len_dual, cnt. cbn [andb].
  destruct (Generic.node_io view_ B) as [[xs z]|] eqn:en; [|discriminate rest]. rewrite (dual_node G0 B _ dB en), en.
  rewrite !(total_same (D_ctx G0) G0 _ (nodes_dual G0 w kinds) (objs_dual G0)), tl_rev, removelast_rev.
  rewrite (total_mem G0 (rev (removelast p)) (removelast p) (fun x => mem_rev x _)), (total_mem G0 (rev (tl p)) (tl p) (fun x => mem_rev x _)).
  destruct (Generic.total view_ G0 (tl p)) as [[[ts ls] r]|]; [|discriminate rest]. destruct (Generic.total view_ G0 (removelast p)) as [[[tg ls'] r']|]; [|discriminate rest].
  destruct (Generic.vvalue rule_ same view_ G0 s) as [v|] eqn:ev; [|discriminate rest]. destruct (Generic.vvalue rule_ same view_ G0 t) as [u|] eqn:eu; [|discriminate rest].
  assert (back_ : forall n, node_at G0 n = node_at (D_ctx G0) n) by (intros n; symmetry; exact (node_at_dual G0 w kinds n)).
  rewrite (Generic.vvalue_of _ _ _ _ _ _ _ (value_ctx _ G0 (D_ctx G0) _ u back_ (value_dual _ G0 t B u dt eu))), (Generic.vvalue_of _ _ _ _ _ _ _ (value_ctx _ G0 (D_ctx G0) _ v back_ (value_dual _ G0 s B v ds ev))).
  rewrite !andb_true_iff in rest |- *. tauto.
Qed.
(* tree_side also asks that the cells stand in the gap g of the type ([cell_gap], S127);
   D keeps it (cell_gap_dual) and keeps g *)
Corollary dual_cell_side G0 B s t g : ok_ctx K T G0 -> ok_ty K T G0 (arrg B s t g) ->
  Generic.cell_case rule_ same view_ G0 B s t = true -> Generic.cell_gap view_ G0 g = true ->
  Generic.tree_side rule_ same view_ (D_ctx G0) (D_ty (arrg B s t g)) = true.
Proof.
  intros w d h hg. assert (parts : (ok_ty K T G0 B * ok_tm K T G0 s B * ok_tm K T G0 t B)%type) by (destruct g; inversion d; subst; auto).
  destruct parts as [[dB ds] dt]. pose proof (dual_cell_case G0 B s t w dB ds dt h) as h'.
  assert (kinds : forall i B, In (i, B) (Multimap.entries G0) -> B = star \/ Generic.node_io view_ B <> None \/ is_cell B = true).
  { unfold Generic.cell_case in h. cbv zeta in h. remember (Generic.cells view_ G0) as cs eqn:ecs. destruct cs; [discriminate h|]. destruct (filter _ _) as [|[? [? ?]] [|? ?]]; try discriminate h.
    rewrite !andb_true_iff in h. destruct h as [[[[_ _] _] cnt] _]. apply cell_entries. now rewrite <- ecs. }
  rewrite <- (cell_gap_dual G0 w kinds g) in hg.
  unfold Generic.cell_case in h. cbv zeta in h. destruct (Generic.cells view_ G0); [discriminate h|]. destruct (filter _ _) as [|[? [? ?]] [|? ?]]; try discriminate h.
  rewrite !andb_true_iff in h. destruct h as [_ rest]. destruct (Generic.node_io view_ B) as [io|] eqn:en; [|discriminate rest].
  destruct B as [|C x y [|gB]|C x y]; try discriminate en; [|destruct C, y; discriminate en]. destruct C; try discriminate en.
  assert (eD : D_ty (arrg (arr star x y) s t g) = arrg (D_ty (arr star x y)) (D_tm t) (D_tm s) g) by (destruct g; reflexivity).
  rewrite eD. rewrite (dual_node G0 _ io dB en) in h' |- *. cbn [Generic.tree_side].
  destruct g; rewrite h', hg; cbn [andb]; now rewrite ?orb_true_r.
Qed.
End Cases.
