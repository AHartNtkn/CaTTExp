(* refl at middle gaps in every dimension (S127 (i)): the input word of the planar
   rule ([word_reading], Core/PlanarTree.v) on the disk of a tower of cells in a
   middle gap of a map. Plan: a refl there is one coherence over the disk; the
   kernel accepts it through the input word, which reads the disk as a globular
   disk. This file: the one-vertex contexts, n + 1 objects and then nodes and cells
   over the vertex of output n. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteOrder.
From CaTTExp Require Import Core.Syntax Core.Cells Core.Side Core.Variables Core.ContractRun Core.Contract Core.ContractInduction Core.ContractShapes Core.Multimap Core.PlanarTree Core.CellsTyped Core.Pure Core.ContractInverse.
Import ListNotations.
Import PlanarTree.Generic.

Section Vertex.
Context {K : Type} (view_ : K -> option mm_name) (mm : mm_name -> K) (view_mm : forall m, view_ (mm m) = Some m).
Local Abbreviation es := (@Multimap.entries K).

Lemma len_fold (As : list (Ty K)) (G : Ctx K) : len (fold_left extend As G) = len G + length As.
Proof. revert G. induction As as [|A As IH]; intros G; cbn; [lia|]. rewrite IH. cbn. lia. Qed.
Lemma entries_fold (As : list (Ty K)) (G : Ctx K) : es (fold_left extend As G) = es G ++ combine (seq (len G) (length As)) As.
Proof.
  revert G. induction As as [|A As IH]; intros G; cbn [fold_left length seq combine]; [now rewrite app_nil_r|].
  rewrite IH. cbn [Multimap.entries len]. now rewrite <- app_assoc.
Qed.
Lemma lookup_fold (As : list (Ty K)) (G : Ctx K) i : lookup (fold_left extend As G) i = if Nat.ltb i (len G) then lookup G i else nth_error As (i - len G).
Proof.
  revert G. induction As as [|A As IH]; intros G; cbn [fold_left].
  - destruct (Nat.ltb_spec i (len G)) as [l|l]; [reflexivity|]. replace (nth_error [] (i - len G)) with (@None (Ty K)) by now destruct (i - len G).
    induction G as [|G IHG B]; [reflexivity|]. cbn [lookup len] in *. destruct (Nat.eqb_spec i (len G)); [lia|]. apply IHG. lia.
  - rewrite IH. cbn [lookup len]. destruct (Nat.ltb_spec i (S (len G))), (Nat.ltb_spec i (len G)), (Nat.eqb_spec i (len G)); try lia; try reflexivity.
    + subst. now rewrite Nat.sub_diag.
    + replace (i - len G) with (S (i - S (len G))) by lia. reflexivity.
Qed.

Lemma filter_all {A} (f : A -> bool) l : (forall x, In x l -> f x = true) -> filter f l = l.
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn. rewrite (h a (or_introl eq_refl)), IH; auto. intros x i. apply h. now right. Qed.
Lemma filter_none {A} (f : A -> bool) l : (forall x, In x l -> f x = false) -> filter f l = [].
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn. rewrite (h a (or_introl eq_refl)), IH; auto. intros x i. apply h. now right. Qed.

Variable n : nat.
Definition hom_n : Ty K := mm_hom mm (seq 0 n) n.
Definition vctx (l : list (Ty K)) : Ctx K := fold_left extend (repeat star (S n) ++ l) empty.
Lemma vctx_len l : len (vctx l) = S n + length l.
Proof. unfold vctx. rewrite len_fold, length_app, repeat_length. reflexivity. Qed.
Lemma entries_stars m : es (fold_left extend (repeat (@star K) m) empty) = map (fun i => (i, star)) (seq 0 m).
Proof.
  rewrite entries_fold. cbn [Multimap.entries len app]. generalize 0. induction m as [|m IH]; intros a; [reflexivity|]. cbn. now rewrite IH.
Qed.
Lemma vctx_entries l : es (vctx l) = map (fun i => (i, star)) (seq 0 (S n)) ++ combine (seq (S n) (length l)) l.
Proof.
  unfold vctx. rewrite fold_left_app, entries_fold, entries_stars. f_equal. f_equal. f_equal.
  rewrite len_fold. cbn. now rewrite repeat_length.
Qed.
Lemma sub_terms_rev (r : list nat) : sub_terms (sub_rev r) = map (@var K) (rev r).
Proof. induction r as [|v r IH]; [reflexivity|]. cbn [sub_rev sub_terms rev]. now rewrite IH, map_app. Qed.
Lemma sub_terms_of (vs : list nat) : sub_terms (sub_of vs) = map (@var K) vs.
Proof. unfold sub_of. now rewrite sub_terms_rev, rev_involutive. Qed.
Lemma all_vars (vs : list nat) : all_some (map (@var_of K) (map var vs)) = Some vs.
Proof. induction vs as [|v vs IH]; [reflexivity|]. cbn. now rewrite IH. Qed.
Definition io_n : list nat * nat := (seq 0 n, n).
Lemma node_hom : node_io view_ hom_n = Some io_n.
Proof.
  unfold hom_n, mm_hom, io_n, node_io. destruct n as [|[|m]] eqn:en; cbn [seq objlist objects].
  - now rewrite view_mm.
  - reflexivity.
  - cbn [length]. replace (S (S m) - 2) with m by lia. rewrite view_mm. change (S m) with (1 + m). rewrite <- seq_shift.
    change (map S (seq 0 (S m))) with (seq 1 (S m)). rewrite sub_terms_of, all_vars. reflexivity.
Qed.
Lemma node_cell (B : Ty K) : wcell B = true -> node_io view_ B = None.
Proof. destruct B as [|[] t u [|g]|]; cbn; try discriminate; reflexivity. Qed.
Lemma wbase_hom : wbase view_ hom_n = Some io_n.
Proof. exact node_hom. Qed.

Lemma flat_map_nil {A B} (f : A -> list B) l : (forall x, In x l -> f x = []) -> flat_map f l = [].
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn. rewrite (h a (or_introl eq_refl)), IH; auto. intros x i. apply h. now right. Qed.

Lemma list_eqb_refl l : list_eqb l l = true.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. now rewrite Nat.eqb_refl, IH. Qed.
Lemma io_eqb_refl io : io_eqb io io = true.
Proof. unfold io_eqb. now rewrite list_eqb_refl, Nat.eqb_refl. Qed.
Lemma flat_map_ext_in2 {A B} (f g : A -> list B) l : (forall x, In x l -> f x = g x) -> flat_map f l = flat_map g l.
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn. rewrite (h a (or_introl eq_refl)), IH; auto. intros x i. apply h. now right. Qed.
Lemma count_seq x a m : count x (seq a m) <= 1.
Proof.
  revert a. induction m as [|m IH]; intros a; cbn [seq count]; [lia|]. destruct (Nat.eqb_spec x a); [|apply IH].
  subst. enough (h : forall b, S a <= b -> count a (seq b m) = 0) by (rewrite (h (S a)); lia). clear IH. induction m as [|m IH]; intros b l; [reflexivity|].
  cbn. destruct (Nat.eqb_spec a b); [lia|]. apply IH. lia.
Qed.
Lemma mem_seq x a m : mem x (seq a m) = (Nat.leb a x && Nat.ltb x (a + m)).
Proof.
  unfold mem. revert a. induction m as [|m IH]; intros a; cbn [seq existsb].
  - destruct (Nat.leb_spec a x), (Nat.ltb_spec x (a + 0)); cbn; lia || reflexivity.
  - rewrite IH. destruct (Nat.eqb_spec x a), (Nat.leb_spec a x), (Nat.leb_spec (S a) x), (Nat.ltb_spec x (a + S m)), (Nat.ltb_spec x (S a + m)); cbn; try reflexivity; lia.
Qed.
(* A context whose tree is one node of type io_n over the objects 0, …, n *)
Section OneNode.
Variables (G0 : Ctx K) (d : list nat).
Hypothesis objs0 : objs G0 = seq 0 (S n).
Hypothesis nodes0 : nodes view_ G0 d = [(S n, io_n)].
Lemma one_grow_leaf f x : x < n -> grow view_ G0 d (S f) x = Some Lf.
Proof. intros l. cbn [grow]. unfold producer. rewrite nodes0. unfold io_n. cbn [find]. replace (Nat.eqb x n) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. Qed.
Lemma one_leaves_leaf f x : x < n -> leaves_of view_ G0 d (S f) x = [x].
Proof. intros l. cbn [leaves_of]. unfold producer. rewrite nodes0. unfold io_n. cbn [find]. replace (Nat.eqb x n) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. Qed.
Lemma one_producer : producer view_ G0 d n = Some (S n, (seq 0 n, n)).
Proof. unfold producer. rewrite nodes0. unfold io_n. cbn [find]. now rewrite Nat.eqb_refl. Qed.
Lemma one_grow_root : grow view_ G0 d 2 n = Some (Nd (S n) (repeat Lf n)).
Proof.
  change (grow view_ G0 d 2 n) with (match producer view_ G0 d n with None => Some Lf | Some (m, (xs, _)) => option_map (Nd m) (all_some (map (grow view_ G0 d 1) xs)) end).
  rewrite one_producer. rewrite (map_ext_in _ (fun _ => Some Lf)) by (intros x h; apply in_seq in h; apply one_grow_leaf; lia).
  replace (all_some (map (fun _ => Some Lf) (seq 0 n))) with (Some (repeat Lf n)); [reflexivity|]. generalize 0. clear. induction n as [|m IH]; intros a; [reflexivity|]. cbn. now rewrite <- IH.
Qed.
Lemma one_leaves_root : leaves_of view_ G0 d 2 n = seq 0 n.
Proof.
  change (leaves_of view_ G0 d 2 n) with (match producer view_ G0 d n with None => [n] | Some (_, (xs, _)) => flat_map (leaves_of view_ G0 d 1) xs end).
  rewrite one_producer. rewrite (flat_map_ext_in2 _ (fun x => [x])) by (intros x h; apply in_seq in h; apply one_leaves_leaf; lia).
  generalize (seq 0 n); intros l; induction l; cbn; congruence.
Qed.
Lemma one_total : total view_ G0 d = Some (Nd (S n) (repeat Lf n), seq 0 n, n).
Proof.
  unfold total, linear, all_inputs, all_outputs. rewrite objs0, nodes0. unfold io_n. cbn [flat_map map app length]. rewrite app_nil_r.
  rewrite (proj2 (forallb_forall _ _)).
  2:{ intros x _. apply andb_true_iff. split; apply Nat.leb_le; [apply count_seq|cbn [count]; destruct (Nat.eqb x n); cbn; lia]. }
  cbn [negb]. rewrite seq_S, filter_app, filter_none.
  2:{ intros x h. apply in_seq in h. rewrite mem_seq. destruct (Nat.leb_spec 0 x), (Nat.ltb_spec x (0 + n)); cbn; lia || reflexivity. }
  cbn [filter app]. rewrite mem_seq. change (0 + n) with n. rewrite (proj2 (Nat.ltb_ge n n)) by lia. rewrite andb_false_r. cbn [negb].
  rewrite one_grow_root, one_leaves_root.
  cbn [tr_nodes length]. replace (flat_map tr_nodes (repeat Lf n)) with (@nil nat) by (clear; induction n; cbn; congruence). cbn [length Nat.eqb andb].
  rewrite <- seq_S. rewrite (proj2 (forallb_forall _ _)); [reflexivity|]. intros x h. apply in_seq in h. rewrite mem_seq. unfold mem. cbn [existsb].
  destruct (Nat.leb_spec 0 x), (Nat.ltb_spec x (0 + n)), (Nat.eqb_spec x n); cbn; try reflexivity; lia.
Qed.
End OneNode.
(* The context of one node: the objects 0, …, n and a map from 0, …, n - 1 to n *)
Local Abbreviation G1 := (vctx [hom_n]).
Lemma G1_objs : objs G1 = seq 0 (S n).
Proof.
  unfold objs, PlanarTree.Generic.es. rewrite vctx_entries. cbn [length seq combine]. rewrite filter_app, map_app.
  rewrite filter_all by (intros [i B] h; apply in_map_iff in h as (j & e & _); now injection e as _ <-).
  rewrite map_map, map_id. unfold hom_n, mm_hom. cbn [filter map]. apply app_nil_r.
Qed.
Lemma G1_all_nodes : all_nodes view_ G1 = [(S n, io_n)].
Proof.
  unfold all_nodes, PlanarTree.Generic.es. rewrite vctx_entries, flat_map_app.
  rewrite flat_map_nil by (intros [i B] h; apply in_map_iff in h as (j & e & _); now injection e as _ <-).
  cbn [length seq combine flat_map app]. now rewrite node_hom.
Qed.
Lemma G1_nodes : nodes view_ G1 [] = [(S n, io_n)].
Proof. unfold nodes. rewrite G1_all_nodes. reflexivity. Qed.
Lemma G1_trees : only_trees view_ G1 = true.
Proof.
  unfold only_trees. rewrite G1_objs, G1_all_nodes. unfold PlanarTree.Generic.es. rewrite vctx_entries.
  cbn [length combine seq]. rewrite length_app, length_map, length_seq. cbn [length]. rewrite length_seq. apply Nat.eqb_refl.
Qed.
(* The operation case at the node itself: the identity of a map is its own tree *)
Lemma op_one : op_case view_ G1 hom_n = true.
Proof.
  unfold op_case. rewrite G1_trees, node_hom, (one_total G1 [] G1_objs G1_nodes). unfold io_n. cbn [andb].
  now rewrite list_eqb_refl, Nat.eqb_refl.
Qed.

(* The disk of a tower: two nodes and then cells *)
Definition cell_n (B : Ty K) := wcell B = true /\ wbase view_ B = Some io_n.
Variable cs : list (Ty K).
Hypothesis cells_n : Forall cell_n cs.
Local Abbreviation G := (vctx (hom_n :: hom_n :: cs)).
Local Abbreviation rest := (combine (seq (S (S (S n))) (length cs)) cs).
Lemma G_entries : es G = map (fun i => (i, star)) (seq 0 (S n)) ++ (S n, hom_n) :: (S (S n), hom_n) :: rest.
Proof. rewrite vctx_entries. reflexivity. Qed.
Lemma in_rest i B : In (i, B) rest -> cell_n B.
Proof. intros h. apply in_combine_r in h. rewrite Forall_forall in cells_n. now apply cells_n. Qed.
Lemma G_objs : objs G = seq 0 (S n).
Proof.
  unfold objs, PlanarTree.Generic.es. rewrite G_entries, filter_app, map_app.
  rewrite filter_all by (intros [i B] h; apply in_map_iff in h as (j & e & _); now injection e as _ <-).
  rewrite map_map, map_id. cbn [filter]. unfold hom_n, mm_hom.
  rewrite filter_none; [cbn [map]; apply app_nil_r|]. intros [i B] h. destruct (in_rest i B h) as [c _]. now destruct B.
Qed.
Lemma G_nodes : all_nodes view_ G = [(S n, io_n); (S (S n), io_n)].
Proof.
  unfold all_nodes, PlanarTree.Generic.es. rewrite G_entries, flat_map_app.
  rewrite flat_map_nil by (intros [i B] h; apply in_map_iff in h as (j & e & _); now injection e as _ <-).
  cbn [flat_map app]. rewrite node_hom. cbn [app].
  rewrite flat_map_nil; [reflexivity|]. intros [i B] h. destruct (in_rest i B h) as [c _]. now rewrite (node_cell B c).
Qed.
Lemma lookup_G i : lookup G i = if Nat.ltb i (S n) then Some star else nth_error (hom_n :: hom_n :: cs) (i - S n).
Proof.
  unfold vctx. rewrite fold_left_app, lookup_fold, len_fold. cbn [len]. rewrite repeat_length. cbn [Nat.add].
  destruct (Nat.ltb_spec i (S n)) as [l|l]; [|reflexivity]. rewrite lookup_fold. cbn [len]. rewrite Nat.sub_0_r.
  now apply nth_error_repeat.
Qed.
Lemma out_hom : out_of view_ hom_n = Some n. Proof. unfold out_of. now rewrite wbase_hom. Qed.
Lemma out_cell B : cell_n B -> out_of view_ B = Some n. Proof. intros [_ w]. unfold out_of. now rewrite w. Qed.
Lemma vout_1 : vout view_ G (S n) = Some n.
Proof. unfold vout. rewrite lookup_G. destruct (Nat.ltb_spec (S n) (S n)); [lia|]. rewrite Nat.sub_diag. apply out_hom. Qed.
Lemma vout_2 : vout view_ G (S (S n)) = Some n.
Proof. unfold vout. rewrite lookup_G. destruct (Nat.ltb_spec (S (S n)) (S n)); [lia|]. replace (S (S n) - S n) with 1 by lia. apply out_hom. Qed.
Lemma rep_n : rep_of view_ G n = Some (S n, io_n).
Proof. unfold rep_of. rewrite G_nodes. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma tree_nodes : nodes view_ G [S (S n)] = [(S n, io_n)].
Proof. unfold nodes, mem. rewrite G_nodes. cbn [filter existsb]. rewrite Nat.eqb_refl. replace (Nat.eqb (S n) (S (S n))) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. Qed.
Lemma G_total : total view_ G [S (S n)] = Some (Nd (S n) (repeat Lf n), seq 0 n, n).
Proof. exact (one_total G [S (S n)] G_objs tree_nodes). Qed.
Lemma firsts_nn : firsts [n; n] [] = [n].
Proof. cbn. unfold mem. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma G_parts : exists rep, wparts_of view_ G = Some {| w_tree := Nd (S n) (repeat Lf n); w_leaves := seq 0 n; w_root := n; w_rep := rep; w_outs := [n] |}.
Proof.
  unfold wparts_of. rewrite G_nodes. unfold io_n. cbn [map]. rewrite firsts_nn. cbn [filter].
  rewrite vout_1, vout_2, rep_n. unfold io_n. rewrite Nat.eqb_refl. replace (Nat.eqb (S n) (S (S n))) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb filter map fst snd].
  cbn [forallb snd]. rewrite rep_n. unfold io_n. rewrite io_eqb_refl. cbn [andb].
  rewrite G_objs, length_seq. unfold PlanarTree.Generic.es. rewrite G_entries, filter_app, length_app.
  rewrite filter_none by (intros [i B] h; apply in_map_iff in h as (j & e & _); now injection e as _ <-).
  cbn [filter]. rewrite out_hom. unfold mem. cbn [existsb]. rewrite Nat.eqb_refl. cbn [orb].
  unfold hom_n at 1 2, mm_hom. rewrite filter_all.
  2:{ intros [i B] h. destruct (in_rest i B h) as [c w]. rewrite (out_cell B (conj c w)). cbn [existsb]. rewrite Nat.eqb_refl. now destruct B. }
  unfold hom_n, mm_hom. cbn [length]. rewrite length_app, length_map, length_seq. cbn [length].
  match goal with |- context [Nat.eqb ?a ?b] => replace (Nat.eqb a b) with true by (symmetry; apply Nat.eqb_eq; lia) end. cbn [andb]. fold (mm_hom mm (seq 0 n) n). fold hom_n.
  rewrite G_total. eexists. reflexivity.
Qed.
(* The word of the tree: g₀ x₁ g₁ … x_n g_n, at the node r *)
Definition wf (r i : nat) : witem := if Nat.even i then w_gap r (Nat.div2 i) else w_obj.
Lemma even_double k : Nat.even (2 * k) = true /\ Nat.even (S (2 * k)) = false /\ Nat.div2 (2 * k) = k /\ Nat.div2 (S (2 * k)) = k.
Proof.
  induction k as [|k (a & b & c & d)]; [repeat split|]. replace (2 * S k) with (S (S (2 * k))) by lia.
  cbn [Nat.even Nat.div2]. repeat split; auto; congruence.
Qed.
Lemma word_go r m k : (fix go (cs : list tr) (k : nat) : list witem := match cs with
      | [] => [] | c :: cs => word_of c ++ w_gap r (S k) :: go cs (S k) end) (repeat Lf m) k = map (wf r) (seq (S (2 * k)) (2 * m)).
Proof.
  revert k. induction m as [|m IH]; intros k; [reflexivity|]. replace (2 * S m) with (S (S (2 * m))) by lia. cbn [repeat seq map word_of app].
  rewrite IH. replace (S (S (S (2 * k)))) with (S (2 * S k)) by lia. destruct (even_double k) as (_ & b & _ & _).
  destruct (even_double (S k)) as (a' & _ & c' & _). replace (S (S (2 * k))) with (2 * S k) by lia. unfold wf. now rewrite b, a', c'.
Qed.
Lemma word_tree r : word_of (Nd r (repeat Lf n)) = map (wf r) (seq 0 (S (2 * n))).
Proof. cbn [word_of]. rewrite (word_go r n 0). reflexivity. Qed.
Lemma nth_word r i : i < S (2 * n) -> nth i (map (wf r) (seq 0 (S (2 * n)))) w_obj = wf r i.
Proof. intros l. rewrite nth_indep with (d' := wf r 0) by now rewrite length_map, length_seq. rewrite map_nth, seq_nth by exact l. reflexivity. Qed.
Lemma objs_from r a m : length (filter is_obj (map (wf r) (seq (2 * a) (S (2 * m))))) = m.
Proof.
  revert a. induction m as [|m IH]; intros a.
  - cbn [seq map filter]. unfold wf. now rewrite (proj1 (even_double a)).
  - replace (S (2 * S m)) with (2 + S (2 * m)) by lia. rewrite seq_app, map_app, filter_app, length_app. replace (2 * a + 2) with (2 * S a) by lia. rewrite IH.
    destruct (even_double a) as (ea & oa & _ & _). cbn [seq map filter]. unfold wf. rewrite ea, oa. cbn. lia.
Qed.
Lemma filter_eq_seq a m : a < m -> filter (fun i => Nat.eqb i a) (seq 0 m) = [a].
Proof.
  intros l. assert (h : forall b, b <= a -> a < b + (m - b) -> filter (fun i => Nat.eqb i a) (seq b (m - b)) = [a]).
  { intros b. remember (m - b) as k eqn:ek. revert b ek. induction k as [|k IH]; intros b ek lb lt; [lia|]. cbn [seq filter].
    destruct (Nat.eqb_spec b a).
    - subst. f_equal. apply filter_none. intros x h. apply in_seq in h. apply Nat.eqb_neq. lia.
    - apply (IH (S b)); lia. }
  specialize (h 0). rewrite Nat.sub_0_r in h. apply h; lia.
Qed.
Lemma G_vertex : in_vertex view_ G n = S n :: S (S n) :: seq (S (S (S n))) (length cs).
Proof.
  unfold in_vertex, PlanarTree.Generic.es. rewrite G_entries, filter_app.
  rewrite filter_none by (intros [i B] h; apply in_map_iff in h as (j & e & _); now injection e as _ <-).
  cbn [filter app]. rewrite out_hom, Nat.eqb_refl. rewrite filter_all.
  2:{ intros [i B] h. destruct (in_rest i B h) as [c w]. rewrite (out_cell B (conj c w)). apply Nat.eqb_refl. }
  cbn [map]. f_equal. f_equal. generalize (S (S (S n))). clear. induction cs as [|c l IH]; intros a; [reflexivity|]. cbn. now rewrite IH.
Qed.
Lemma lookup_rest j : j < length cs -> lookup G (S (S (S n)) + j) = nth_error cs j.
Proof.
  intros l. rewrite lookup_G. destruct (Nat.ltb_spec (S (S (S n)) + j) (S n)); [lia|]. replace (S (S (S n)) + j - S n) with (S (S j)) by lia. reflexivity.
Qed.
Lemma lookup_hom1 : lookup G (S n) = Some hom_n.
Proof. rewrite lookup_G. destruct (Nat.ltb_spec (S n) (S n)); [lia|]. now rewrite Nat.sub_diag. Qed.
Lemma lookup_hom2 : lookup G (S (S n)) = Some hom_n.
Proof. rewrite lookup_G. destruct (Nat.ltb_spec (S (S n)) (S n)); [lia|]. now replace (S (S n) - S n) with 1 by lia. Qed.
Lemma wcell_hom : wcell hom_n = false. Proof. reflexivity. Qed.

Variable g : nat.
Hypothesis gaps_g : Forall (fun B => wgap B = Some g) cs.
Hypothesis some_cell : cs <> [].
Hypothesis valid : gap_valid n g = true.
Lemma G_has : has_cells view_ G n = true.
Proof.
  unfold has_cells. apply existsb_exists. exists (S (S (S n))). rewrite G_vertex.
  assert (h : exists c, nth_error cs 0 = Some c /\ cell_n c) by (destruct cs as [|c l]; [contradiction|]; exists c; split; [reflexivity|]; now inversion cells_n).
  destruct h as (c & e & [cc _]). assert (l : 0 < length cs) by (destruct cs; [discriminate|cbn; lia]).
  split; [right; right; apply in_seq; lia|]. pose proof (lookup_rest 0 l) as h. rewrite Nat.add_0_r in h. now rewrite h, e.
Qed.
Lemma G_places : shape_places view_ G n = Some (S n, [n - gap_pos n g]).
Proof.
  unfold shape_places. rewrite rep_n. unfold io_n. cbn [length]. rewrite length_seq. rewrite G_vertex. cbn [flat_map]. rewrite lookup_hom1, lookup_hom2, wcell_hom. cbn [app].
  rewrite (flat_map_ext_in2 _ (fun _ => [g])).
  2:{ intros e h. apply in_seq in h. replace e with (S (S (S n)) + (e - S (S (S n)))) by lia. rewrite lookup_rest by lia.
      destruct (nth_error cs (e - S (S (S n)))) as [B|] eqn:eB; [|apply nth_error_None in eB; lia]. apply nth_error_In in eB.
      rewrite Forall_forall in cells_n, gaps_g. destruct (cells_n B eB) as [c _]. now rewrite c, (gaps_g B eB). }
  destruct cs as [|c cs'] eqn:e; [contradiction|]. cbn [length seq flat_map app forallb]. rewrite Nat.eqb_refl. cbn [andb].
  replace (forallb (Nat.eqb g) (flat_map (fun _ => [g]) (seq (S (S (S (S n)))) (length cs')))) with true.
  - now rewrite valid.
  - symmetry. apply forallb_forall. intros x h. apply in_flat_map in h as (_ & _ & [<-|[]]). apply Nat.eqb_refl.
Qed.
Lemma existsb_none {A} (f : A -> bool) l : (forall x, In x l -> f x = false) -> existsb f l = false.
Proof. induction l as [|a l IH]; intros h; [reflexivity|]. cbn. rewrite (h a (or_introl eq_refl)), IH; auto. intros x i. apply h. now right. Qed.
Lemma shape_wf r k0 i : shape_at [(r, k0)] (wf r i) = Nat.eqb i (2 * k0).
Proof.
  unfold wf, shape_at. pose proof (Nat.div2_odd i) as e. destruct (Nat.even i) eqn:ev; cbn [existsb]; rewrite <- Nat.negb_even, ev in e; cbn [negb Nat.b2n] in e.
  - rewrite Nat.eqb_refl, orb_false_r. cbn [andb]. destruct (Nat.eqb_spec (Nat.div2 i) k0), (Nat.eqb_spec i (2 * k0)); try reflexivity; lia.
  - destruct (Nat.eqb_spec i (2 * k0)); [lia|reflexivity].
Qed.
Variable p : wparts.
Hypothesis p_tree : w_tree p = Nd (S n) (repeat Lf n).
Lemma G_columns k0 : k0 <= n -> wcolumns view_ G p [(S n, k0)] = Some ([n], n - k0, n).
Proof.
  intros lk. unfold wcolumns. rewrite p_tree, word_tree, length_map, length_seq.
  rewrite (filter_ext_in _ (fun i => Nat.eqb i (2 * k0))).
  2:{ intros i h. apply in_seq in h. rewrite nth_word by lia. apply shape_wf. }
  rewrite filter_eq_seq by lia. cbn [List.last].
  cbv beta iota zeta. rewrite existsb_none by (intros i _; destruct (Nat.ltb_spec (2 * k0) i), (Nat.ltb_spec i (2 * k0)); cbn; lia || reflexivity). cbn [negb].
  - rewrite Nat.sub_diag. cbn [seq flat_map]. rewrite nth_word by lia. unfold wf. destruct (even_double k0) as (ev & _ & dv & _). rewrite ev, dv.
    rewrite vout_1. unfold shape_at. cbn [existsb]. rewrite !Nat.eqb_refl. cbn [andb orb app firsts mem existsb].
    change (fun i : nat => if Nat.even i then w_gap (S n) (Nat.div2 i) else w_obj) with (wf (S n)). change (0 :: seq 1 (2 * n)) with (seq 0 (S (2 * n))).
    replace (seq 0 (S (2 * n))) with (seq 0 (2 * k0) ++ seq (2 * k0) (S (2 * (n - k0)))) by (rewrite <- seq_app; f_equal; lia).
    rewrite map_app, skipn_app, length_map, length_seq, Nat.sub_diag. cbn [skipn app]. rewrite skipn_all2 by (rewrite length_map, length_seq; lia). cbn [app].
    rewrite objs_from, filter_app, length_app, objs_from.
    replace (length (filter is_obj (map (wf (S n)) (seq 0 (2 * k0))))) with k0.
    + do 2 f_equal; lia.
    + symmetry. destruct k0 as [|k]; [reflexivity|]. replace (2 * S k) with (S (2 * k) + 1) by lia. rewrite seq_app, map_app, filter_app, length_app.
      pose proof (objs_from (S n) 0 k) as h. change (2 * 0) with 0 in h. rewrite h. replace (0 + S (2 * k)) with (S (2 * k)) by lia. cbn [seq map filter]. unfold wf.
      rewrite (proj1 (proj2 (even_double k))). cbn. lia.
Qed.
Hypothesis p_leaves : w_leaves p = seq 0 n.
Hypothesis p_root : w_root p = n.
Local Abbreviation env := (make_env view_ G p [n]).
Lemma G_layout : wlayout view_ G [n] = ws_obj 0 :: ws_obj 1 :: map ws_entry (seq (S n) (S (S (length cs)))).
Proof. unfold wlayout. cbn [length seq flat_map nth_error]. rewrite G_vertex. cbn [app map]. now rewrite app_nil_r. Qed.
Lemma wslot_entries a m j : j < m -> wslot_index (ws_entry (a + j)) (map ws_entry (seq a m)) = Some j.
Proof.
  revert a j. induction m as [|m IH]; intros a j l; [lia|]. cbn [seq map wslot_index wslot_eqb]. destruct j as [|j].
  - now rewrite Nat.add_0_r, Nat.eqb_refl.
  - rewrite (proj2 (Nat.eqb_neq _ _)) by lia. replace (a + S j) with (S a + j) by lia. now rewrite IH by lia.
Qed.
Lemma env_slot j : j < S (S (length cs)) -> e_slot env (S n + j) = Some (S (S j)).
Proof. intros l. cbn [e_slot make_env]. rewrite G_layout. cbn [wslot_index wslot_eqb]. now rewrite wslot_entries. Qed.
Lemma env_obj0 : e_obj env 0 = 0. Proof. cbn [e_obj make_env]. now rewrite G_layout. Qed.
Lemma env_obj1 : e_obj env 1 = 1. Proof. cbn [e_obj make_env]. now rewrite G_layout. Qed.
Lemma env_io : e_io env = io_n. Proof. cbn [e_io make_env]. now rewrite p_leaves, p_root. Qed.
Lemma env_m : e_m env = 1. Proof. reflexivity. Qed.

(* The reading of an entry: the map is the 1-cell between the objects 0 and 1, and
   the entry S n + j is the variable 2 + j *)
Definition rdt (t : Tm K) : Tm K := match t with var a => var (a + 2 - S n) | _ => var 0 end.
Fixpoint rd (B : Ty K) : Ty K := match B with
  | star => star
  | arrg star _ _ _ => arr star (var 0) (var 1)
  | arrg C t u _ => arr (rd C) (rdt t) (rdt u)
  | eqv C t u => eqv (rd C) (rdt t) (rdt u) end.
Definition inslot (t : Tm K) := exists a, t = var a /\ S n <= a < S n + S (S (length cs)).
Fixpoint rb (B : Ty K) : Prop := match B with
  | star => False
  | arrg star _ _ _ => B = hom_n
  | arrg C t u _ => rb C /\ inslot t /\ inslot u
  | eqv C t u => rb C /\ inslot t /\ inslot u end.
Variable rule_ : Contract.coh_name -> K.
Variable same : K -> K -> bool.
Lemma wtm_slot f t : inslot t -> wtm rule_ same view_ (S f) G env t = Some (rdt t).
Proof.
  intros (a & -> & l1 & l2). cbn [wtm rdt]. replace a with (S n + (a - S n)) at 1 by lia. rewrite env_slot by lia. cbn [option_map]. do 2 f_equal. lia.
Qed.
Lemma yd_arr (C : Ty K) t u g0 : ydepth (arrg C t u g0) = S (Nat.max (ydepth C) (Nat.max (mdepth t) (mdepth u))). Proof. reflexivity. Qed.
Lemma yd_eqv (C : Ty K) t u : ydepth (eqv C t u) = S (Nat.max (ydepth C) (Nat.max (mdepth t) (mdepth u))). Proof. reflexivity. Qed.
Lemma wty_rd B : forall f, rb B -> ydepth B <= f -> wty rule_ same view_ f G env B = Some (rd B).
Proof.
  induction B as [|C IH t u g0|C IH t u]; intros f r d; [destruct r|..]; (destruct f as [|f]; [cbn in d; lia|]).
  - destruct C as [|C' t' u' g'|C' t' u'].
    + cbn [rb] in r. rewrite r. unfold hom_n at 1, mm_hom. cbn [wty rd]. fold (mm_hom mm (seq 0 n) n). fold hom_n. rewrite node_hom, env_io, io_eqb_refl, env_obj0, env_m, env_obj1. reflexivity.
    + destruct r as (rC & it & iu). first [rewrite yd_arr in d|rewrite yd_eqv in d]. change (wty rule_ same view_ (S f) G env (arrg (arrg C' t' u' g') t u g0)) with
        (match wty rule_ same view_ f G env (arrg C' t' u' g'), wtm rule_ same view_ f G env t, wtm rule_ same view_ f G env u with Some C', Some a', Some b' => Some (arr C' a' b') | _, _, _ => None end).
      rewrite (IH f rC) by lia. destruct f as [|f]; [destruct it as (a0 & -> & _); cbn [mdepth] in d; lia|]. rewrite !wtm_slot by assumption. reflexivity.
    + destruct r as (rC & it & iu). first [rewrite yd_arr in d|rewrite yd_eqv in d]. change (wty rule_ same view_ (S f) G env (arrg (eqv C' t' u') t u g0)) with
        (match wty rule_ same view_ f G env (eqv C' t' u'), wtm rule_ same view_ f G env t, wtm rule_ same view_ f G env u with Some C', Some a', Some b' => Some (arr C' a' b') | _, _, _ => None end).
      rewrite (IH f rC) by lia. destruct f as [|f]; [destruct it as (a0 & -> & _); cbn [mdepth] in d; lia|]. rewrite !wtm_slot by assumption. reflexivity.
  - destruct r as (rC & it & iu). first [rewrite yd_arr in d|rewrite yd_eqv in d]. change (wty rule_ same view_ (S f) G env (eqv C t u)) with
        (match wty rule_ same view_ f G env C, wtm rule_ same view_ f G env t, wtm rule_ same view_ f G env u with Some C', Some a', Some b' => Some (eqv C' a' b') | _, _, _ => None end).
    rewrite (IH f rC) by lia. destruct f as [|f]; [destruct it as (a0 & -> & _); cbn [mdepth] in d; lia|]. rewrite !wtm_slot by assumption. reflexivity.
Qed.
End Vertex.

Section Reading.
Context {K : Type} (view_ : K -> option mm_name) (mm : mm_name -> K) (view_mm : forall m, view_ (mm m) = Some m).
Context (rule_ : Contract.coh_name -> K) (same : K -> K -> bool).
Variables (n g : nat) (cs : list (Ty K)).
Hypothesis cells_n : Forall (cell_n view_ n) cs.
Hypothesis gaps_g : Forall (fun B => wgap B = Some g) cs.
Hypothesis some_cell : cs <> [].
Hypothesis valid : gap_valid n g = true.
Hypothesis middle : 1 <= g.
Hypothesis rb_cs : Forall (rb mm n cs) cs.
Local Abbreviation G := (vctx n (hom_n mm n :: hom_n mm n :: cs)).
Variable A0 : Ty K.
Hypothesis cell_A0 : wcell A0 = true.
Hypothesis base_A0 : wbase view_ A0 = Some (io_n n).
Hypothesis gap_A0 : wgap A0 = Some g.
Hypothesis rb_A0 : rb mm n cs A0.

Lemma all_some_seq {A B} (f : nat -> option B) (h : A -> B) (L : list A) (d : A) a : (forall j, j < length L -> f (a + j) = Some (h (nth j L d))) ->
  all_some (map f (seq a (length L))) = Some (map h L).
Proof.
  revert a. induction L as [|x L IH]; intros a e; [reflexivity|]. cbn [length seq map all_some]. rewrite <- (Nat.add_0_r a) at 1. rewrite (e 0) by (cbn; lia). cbn [nth].
  rewrite IH; [reflexivity|]. intros j l. replace (S a + j) with (a + S j) by lia. apply (e (S j)). cbn. lia.
Qed.
Lemma rb_hom : rb mm n cs (hom_n mm n). Proof. reflexivity. Qed.
Lemma lookup_depth (D : Ctx K) i B : lookup D i = Some B -> ydepth B <= cdepth D.
Proof.
  induction D as [|D IH C]; cbn [lookup cdepth]; [discriminate|]. destruct (Nat.eqb i (len D)); [intros e; injection e as <-; lia|intros e; specialize (IH e); lia].
Qed.
Lemma gap_pos_le : gap_pos n g <= n.
Proof. unfold gap_valid in valid. destruct g as [|[|j]]; [cbn; lia|cbn; lia|]. cbn [gap_pos]. apply orb_true_iff in valid as [v|v]; apply Nat.leb_le in v || apply Nat.ltb_lt in v; lia. Qed.

Theorem tower_word : let Ts := star :: star :: map (rd n) (hom_n mm n :: hom_n mm n :: cs) in
  globular_accept (fst (fst (sorted_reading (fold_left extend Ts empty) (rd n A0)))) (snd (fst (sorted_reading (fold_left extend Ts empty) (rd n A0)))) = true ->
  word_case rule_ same view_ G A0 = true.
Proof.
  intros Ts acc. unfold word_case, word_reading. rewrite cell_A0. cbn [negb].
  destruct (G_parts view_ mm view_mm n cs cells_n) as [rep e]. rewrite e, base_A0. unfold io_n at 1. cbn [w_leaves w_root fst snd]. rewrite io_eqb_refl. cbn [negb w_outs filter].
  rewrite (G_has view_ mm view_mm n cs cells_n g gaps_g some_cell). cbn [map]. rewrite (G_places view_ mm view_mm n cs cells_n g gaps_g some_cell valid).
  cbn [all_some option_map assignments flat_map map first_some app].
  rewrite (G_columns view_ mm view_mm n cs {| w_tree := Nd (S n) (repeat Lf n); w_leaves := seq 0 n; w_root := n; w_rep := rep; w_outs := [n] |} eq_refl (n - gap_pos n g)) by lia.
  unfold mem. cbn [forallb existsb]. rewrite Nat.eqb_refl. cbn [orb andb]. rewrite gap_A0, valid. cbn [andb].
  replace (Nat.eqb (gap_pos n g) (n - (n - gap_pos n g))) with true by (symmetry; apply Nat.eqb_eq; pose proof gap_pos_le; lia). cbn [andb].
  set (P := {| w_tree := Nd (S n) (repeat Lf n); w_leaves := seq 0 n; w_root := n; w_rep := rep; w_outs := [n] |}).
  rewrite (wty_rd view_ mm view_mm n cs cells_n P eq_refl eq_refl rule_ same A0 (wfuel G A0) rb_A0) by apply Nat.le_max_r.
  rewrite (G_layout view_ mm view_mm n cs cells_n). cbn [map all_some]. rewrite map_map.
  rewrite (all_some_seq _ (rd n) (hom_n mm n :: hom_n mm n :: cs) star (S n)).
  - cbn [option_map]. fold Ts. revert acc. destruct (sorted_reading (fold_left extend Ts empty) (rd n A0)) as [[Th A''] xs]. cbn [fst snd]. intros ->. reflexivity.
  - intros j l. rewrite (lookup_G mm n cs). destruct (Nat.ltb_spec (S n + j) (S n)); [lia|]. replace (S n + j - S n) with j by lia.
    rewrite (nth_error_nth' _ star l). apply (wty_rd view_ mm view_mm n cs cells_n P eq_refl eq_refl rule_ same).
    + destruct j as [|[|j]]; [apply rb_hom|apply rb_hom|]. cbn [nth]. rewrite Forall_forall in rb_cs. apply rb_cs, nth_In. cbn in l. lia.
    + eapply Nat.le_trans; [|apply Nat.le_max_l]. apply (lookup_depth G (S n + j)). rewrite (lookup_G mm n cs). destruct (Nat.ltb_spec (S n + j) (S n)); [lia|].
      replace (S n + j - S n) with j by lia. now apply nth_error_nth'.
Qed.
End Reading.

(* The reading of a globular pasting context is itself, in its order *)
Lemma sorted_pasting {K : Type} (Th : Ctx K) (A : Ty K) : is_pasting Th = true -> sorted_reading Th A = (Th, A, seq 0 (len Th)).
Proof.
  intros h. unfold sorted_reading. rewrite PasteOrder.canonical_pasting by exact h. rewrite plain_length.
  rewrite (arguments_ids (len Th)) by (intros i l; f_equal; pose proof (index_nth (seq 0 (len Th)) i (seq_NoDup _ _)) as e; rewrite length_seq, seq_nth in e by lia; now apply e).
  rewrite (proj1 (subst_ids _)). rewrite (map_ext _ (entry Th)) by (intros x; apply (proj1 (subst_ids _))). now rewrite context_entries.
Qed.

(* Towers of cells in gap g over the map (X_0, …, X_{n-1} ▸ X_n) *)
(* The unit cell over the globular disk of dimension m is accepted by the globular rule *)
Lemma unit_globular {K : Type} m : globular_accept (tower_ctx (K := K) m 0) (arr (arrows m) (var (m + m)) (var (m + m))) = true.
Proof.
  assert (below : all_arrows (arrows (K := K) m) = true) by (induction m; cbn; auto).
  destruct (sphere_arrows (K := K) m) as [sa la].
  assert (ge : generic (arrows (K := K) m) = arrows m) by (unfold generic; now rewrite sa).
  destruct (Side.unit_shape (arrows (K := K) m) below) as [ps op]. cbv zeta in op. rewrite ge, la in op.
  destruct (deep_sphere (arrows (K := K) m) below) as [dc dt]. rewrite ge in dt.
  destruct (pure_sphere (K := K) (arrows m) below) as [pc pt].
  assert (dD : deep_ctx (tower_ctx (K := K) m 0) = true) by (cbn [tower_ctx]; unfold disk; cbn [deep_ctx]; now rewrite dc, ge, dt).
  unfold globular_accept. rewrite tower_pure, base_pasting. cbn [andb].
  unfold side. cbn [last_gaps]. rewrite (all_last _ below). cbn [andb]. unfold side_cells. destruct (read_plain (K := K)) as [ty [_ [cx _]]]. rewrite (cx _ dD), (ty _ dt).
  cbn [tower_ctx] in *. unfold disk. rewrite ge. exact op.
Qed.

Section Towers.
Context {K : Type} (view_ : K -> option mm_name) (mm : mm_name -> K) (view_mm : forall m, view_ (mm m) = Some m).
Context (rule_ : Contract.coh_name -> K) (same : K -> K -> bool).
Variables (n g : nat).
Hypothesis valid : gap_valid n g = true.
Hypothesis middle : 1 <= g.
Fixpoint twr (k : nat) : list (Ty K) * Ty K := match k with
  | 0 => ([], hom_n mm n)
  | S k => let '(l, A) := twr k in (l ++ [A; A], arrg A (var (S n + length l)) (var (S (S n + length l))) g) end.
Definition tl_ k := fst (twr k). Definition tA k := snd (twr k).
Lemma twr_S k : twr (S k) = (tl_ k ++ [tA k; tA k], arrg (tA k) (var (S n + length (tl_ k))) (var (S (S n + length (tl_ k)))) g).
Proof. unfold tl_, tA. cbn [twr]. now destruct (twr k). Qed.
Lemma tl_len k : length (tl_ k) = 2 * k.
Proof. induction k as [|k IH]; [reflexivity|]. unfold tl_ at 1. rewrite twr_S. cbn [fst]. rewrite length_app, IH. cbn. lia. Qed.
Lemma tA_S k : tA (S k) = arrg (tA k) (var (S n + 2 * k)) (var (S (S n + 2 * k))) g.
Proof. unfold tA at 1. rewrite twr_S. cbn [snd]. now rewrite tl_len. Qed.
Lemma tl_S k : tl_ (S k) = tl_ k ++ [tA k; tA k].
Proof. unfold tl_ at 1. now rewrite twr_S. Qed.
(* the disk without its top: the two maps, and then cells *)
Definition tcs k := skipn 2 (tl_ k ++ [tA k]).
Lemma tl_head k : 1 <= k -> exists rest, tl_ k = hom_n mm n :: hom_n mm n :: rest.
Proof.
  induction k as [|k IH]; intros l; [lia|]. rewrite tl_S. destruct k as [|k]; [now exists []|]. destruct (IH ltac:(lia)) as [rest ->]. now eexists.
Qed.
Lemma tower_disk k : 1 <= k -> tl_ k ++ [tA k] = hom_n mm n :: hom_n mm n :: tcs k.
Proof. intros l. destruct (tl_head k l) as [rest e]. unfold tcs. now rewrite e. Qed.
Lemma tcs_1 : tcs 1 = [tA 1]. Proof. reflexivity. Qed.
Lemma tcs_S k : 1 <= k -> tcs (S k) = tcs k ++ [tA k; tA (S k)].
Proof.
  intros l. unfold tcs. rewrite tl_S, <- app_assoc. destruct (tl_head k l) as [rest e]. rewrite e. cbn [app skipn]. now rewrite <- app_assoc.
Qed.
Lemma tcs_len k : 1 <= k -> length (tcs k) = 2 * k - 1.
Proof. intros l. unfold tcs. rewrite length_skipn, length_app, tl_len. cbn. lia. Qed.
Lemma tcs_in k B : 1 <= k -> In B (tcs k) -> exists j, 1 <= j <= k /\ B = tA j.
Proof.
  induction k as [|k IH]; intros l i; [lia|]. destruct k as [|k]; [rewrite tcs_1 in i; destruct i as [<-|[]]; now exists 1|].
  rewrite tcs_S in i by lia. apply in_app_or in i as [i|[<-|[<-|[]]]].
  - destruct (IH ltac:(lia) i) as (j & lj & ->). exists j. split; [lia|reflexivity].
  - exists (S k). split; [lia|reflexivity].
  - exists (S (S k)). split; [lia|reflexivity].
Qed.
Lemma tA_form j : exists C t u h, tA j = arrg C t u h.
Proof. destruct j as [|j]; [now do 4 eexists|]. rewrite tA_S. now do 4 eexists. Qed.
Lemma tA_base j : wbase view_ (tA j) = Some (io_n n).
Proof. induction j as [|j IH]; [exact (wbase_hom view_ mm view_mm n)|]. rewrite tA_S. destruct (tA_form j) as (C & t & u & h & e). rewrite e in *. exact IH. Qed.
Lemma wgap_step (C : Ty K) t u h : wgap (arrg C t u h) = match C with arrg star _ _ _ => Some h | _ => wgap C end.
Proof. reflexivity. Qed.
Lemma tA_gap j : 1 <= j -> wgap (tA j) = Some g.
Proof.
  induction j as [|j IH]; intros l; [lia|]. rewrite tA_S. destruct j as [|j]; [reflexivity|].
  destruct (tA_form (S j)) as (C & t & u & h & e). rewrite wgap_step, e. destruct C; cbv beta iota; [|rewrite <- e; apply IH; lia|rewrite <- e; apply IH; lia].
  pose proof (tA_S j) as e'. rewrite e in e'. injection e' as e1 _ _ _. destruct (tA_form j) as (C' & t' & u' & h' & e2). rewrite e2 in e1. discriminate.
Qed.
Lemma tA_cell j : 1 <= j -> cell_n view_ n (tA j).
Proof.
  intros l. split; [|apply tA_base]. destruct j as [|j]; [lia|]. rewrite tA_S. destruct (tA_form j) as (C & t & u & h & e). now rewrite e.
Qed.
Lemma tA_rd j : rd n (tA j) = arrows (S j).
Proof.
  induction j as [|j IH]; [reflexivity|]. rewrite tA_S.
  transitivity (arr (rd n (tA j)) (rdt n (var (S n + 2 * j))) (rdt n (var (S (S n + 2 * j))))).
  - destruct (tA_form j) as (C & t & u & h & e). rewrite e. reflexivity.
  - rewrite IH. cbn [arrows]. unfold rdt. f_equal; f_equal; lia.
Qed.
Lemma tA_rb k j : j <= k -> rb mm n (tcs k) (tA j).
Proof.
  induction j as [|j IH]; intros l; [reflexivity|]. rewrite tA_S. destruct (tA_form j) as (C & t & u & h & e). cbn [rb]. rewrite e in *. cbn [rb] in IH.
  assert (L : length (tcs k) = 2 * k - 1) by (apply tcs_len; lia).
  split; [apply IH; lia|]. split; [exists (S n + 2 * j)|exists (S (S n + 2 * j))]; (split; [reflexivity|]); rewrite L; lia.
Qed.
(* refl at the top of the tower *)
Definition top_ k := var (S n + 2 * k) : Tm K.
Definition reflT k := eqv (tA k) (top_ k) (top_ k).
Lemma reflT_rd k : rd n (reflT k) = eqv (arrows (S k)) (var (S k + S k)) (var (S k + S k)).
Proof. unfold reflT. cbn [rd]. rewrite tA_rd. unfold rdt, top_. f_equal; f_equal; lia. Qed.
Lemma disk_poles k : fold_left extend (star :: star :: map (rd n) (tl_ k)) empty = poles (arrows (K := K) (S k)).
Proof.
  induction k as [|k IH]; [reflexivity|]. rewrite tl_S, map_app. cbn [map]. rewrite app_comm_cons, app_comm_cons, fold_left_app, IH. cbn [fold_left].
  rewrite tA_rd. unfold poles at 2. change (arrows (S (S k))) with (arr (arrows (K := K) (S k)) (var (S k + S k)) (var (S (S k + S k)))). cbn [sphere_at].
  rewrite (proj1 (sphere_arrows (S k))). reflexivity.
Qed.
Lemma disk_read k : 1 <= k -> fold_left extend (star :: star :: map (rd n) (hom_n mm n :: hom_n mm n :: tcs k)) empty = tower_ctx (S k) 0.
Proof.
  intros l. rewrite <- tower_disk by exact l. rewrite map_app, app_comm_cons, app_comm_cons, fold_left_app, disk_poles. cbn [map fold_left]. rewrite tA_rd.
  cbn [tower_ctx]. unfold disk. pose proof (generic_of (K := K) (S k) 0) as e. cbn [shape] in e. now rewrite e.
Qed.
Theorem refl_word k : 1 <= k -> word_case rule_ same view_ (vctx n (tl_ k ++ [tA k])) (reflT k) = true.
Proof.
  intros l. rewrite (tower_disk k l). apply (tower_word view_ mm view_mm rule_ same n g (tcs k)).
  - apply Forall_forall. intros B i. destruct (tcs_in k B l i) as (j & lj & ->). apply tA_cell. lia.
  - apply Forall_forall. intros B i. destruct (tcs_in k B l i) as (j & lj & ->). apply tA_gap. lia.
  - destruct k as [|[|k]]; [lia|discriminate|]. rewrite tcs_S by lia. intros e. now destruct (tcs (S k)).
  - exact valid.
  - exact middle.
  - apply Forall_forall. intros B i. destruct (tcs_in k B l i) as (j & lj & ->). apply tA_rb. lia.
  - reflexivity.
  - apply tA_base.
  - apply tA_gap. exact l.
  - unfold reflT. cbn [rb]. split; [apply tA_rb; lia|]. assert (L : length (tcs k) = 2 * k - 1) by (apply tcs_len; lia).
    split; exists (S n + 2 * k); (split; [reflexivity|]); rewrite L; lia.
  - cbn zeta. rewrite disk_read by exact l. rewrite reflT_rd, sorted_pasting by apply base_pasting. cbn [fst snd].
    unfold globular_accept. rewrite tower_pure, base_pasting. cbn [andb].
    exact (refl_side rule_ (S k) 0).
Qed.
(* |c| at gap g over the tower: its contracted type, a unit cell over the disk *)
Definition unitT k := arrg (tA k) (top_ k) (top_ k) g.
Lemma unitT_rd k : rd n (unitT k) = arr (arrows (S k)) (var (S k + S k)) (var (S k + S k)).
Proof.
  unfold unitT. destruct (tA_form k) as (C & t & u & h & e). transitivity (arr (rd n (tA k)) (rdt n (top_ k)) (rdt n (top_ k))); [rewrite e; reflexivity|].
  rewrite tA_rd. unfold rdt, top_. f_equal; f_equal; lia.
Qed.
Theorem unit_word k : 1 <= k -> word_case rule_ same view_ (vctx n (tl_ k ++ [tA k])) (unitT k) = true.
Proof.
  intros l. rewrite (tower_disk k l). apply (tower_word view_ mm view_mm rule_ same n g (tcs k)).
  - apply Forall_forall. intros B i. destruct (tcs_in k B l i) as (j & lj & ->). apply tA_cell. lia.
  - apply Forall_forall. intros B i. destruct (tcs_in k B l i) as (j & lj & ->). apply tA_gap. lia.
  - destruct k as [|[|k]]; [lia|discriminate|]. rewrite tcs_S by lia. intros e. now destruct (tcs (S k)).
  - exact valid.
  - exact middle.
  - apply Forall_forall. intros B i. destruct (tcs_in k B l i) as (j & lj & ->). apply tA_rb. lia.
  - unfold unitT. destruct (tA_form k) as (C & t0 & u0 & h & e). rewrite e. reflexivity.
  - unfold unitT. transitivity (wbase view_ (tA k)); [|apply tA_base]. destruct (tA_form k) as (C & t0 & u0 & h & e). rewrite e. reflexivity.
  - unfold unitT. destruct k as [|k]; [lia|]. rewrite (wgap_step (tA (S k))). rewrite tA_S at 1. destruct (tA_form k) as (C & t0 & u0 & h & e). rewrite e. cbv iota.
    apply tA_gap. lia.
  - unfold unitT. assert (step : forall cs C t u h t' u' g', rb mm n cs (arrg (arrg C t u h) t' u' g') = (rb mm n cs (arrg C t u h) /\ inslot n cs t' /\ inslot n cs u')) by reflexivity.
    destruct (tA_form k) as (C & t0 & u0 & h & e). rewrite e, step, <- e.
    split; [apply tA_rb; lia|]. assert (L : length (tcs k) = 2 * k - 1) by (apply tcs_len; lia).
    split; exists (S n + 2 * k); (split; [reflexivity|]); rewrite L; lia.
  - cbn zeta. rewrite disk_read by exact l. rewrite unitT_rd, sorted_pasting by apply base_pasting. cbn [fst snd].
    apply unit_globular.
Qed.

End Towers.
