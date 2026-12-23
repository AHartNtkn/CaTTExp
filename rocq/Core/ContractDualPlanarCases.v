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
     both branches of plain_dual_planar; so D keeps the value of a typed map
     term (value_dual);
   - the coherence case: D swaps the two sides s, t of the type, and the check
     is symmetric (dual_coh_case, dual_coh_side).
   The theorems hold for any table whose multimap rows are mm_rows, whose
   multimap heads are no coherences and go to themselves at the index d_nil,
   and whose coherence rows are coh_rows_with with any extra heads and any
   condition; ContractDualPlanarExamples.v
   instantiates them at tree_table.

   Not yet here: the globular half of tree_accept at these rows, the cell case (D reverses the chain of cells), the vertex and
   leaf cases (the reading of Δ* is the dual pasting context of the reading),
   and then the rows (Core/ContractDuality.v at coh_rows_with in_patterns
   accept). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteDual.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Multimap Core.PlanarTree Core.ContractDual Core.ContractDualPlanar.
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
  intros d h. destruct B as [|C x y|C x y]; try discriminate. destruct C; try discriminate. destruct y as [j| |]; try discriminate.
  cbn [Generic.node_io] in h. destruct (Generic.objects view_ x) as [xs|] eqn:e; [|discriminate].
  inversion d as [|? ? ? ? _ _ dx _|]; subst. change (D_ty (arr star x (var j))) with (arr star (D_tm x) (var j)). now rewrite (dual_objects G x xs dx e).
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
Lemma low_reading G0 A0 : Generic.higher A0 = false -> reading rule_ T view_ G0 A0 = None.
Proof.
  intros h. unfold reading.
  assert (l : Generic.leaf_case rule_ same view_ G0 A0 = false) by (unfold Generic.leaf_case; destruct (Generic.leafy view_ G0); [unfold Generic.leaf_counts; now rewrite h|reflexivity]).
  assert (v : Generic.vertex_case rule_ same view_ G0 A0 = false).
  { unfold Generic.vertex_case. destruct A0; try reflexivity; destruct (Generic.vnodes view_ G0); try reflexivity; destruct (Generic.vertex_io view_ G0); try reflexivity; now rewrite h. }
  now rewrite l, v.
Qed.
Lemma low_perms G0 A0 : Generic.higher A0 = false -> perms rule_ T view_ G0 A0 = (fun e => e, fun i => i).
Proof. intros h. unfold perms. now rewrite low_reading. Qed.

Theorem dual_plain_op G Dl A G0 A0 keep a B : ok_tm K T G (former (rule_ plain_name) (index Dl A G0 A0 keep) a) B -> Generic.op_case view_ Dl A = true ->
  exists G1 A1 keep1, D_tm (former (rule_ plain_name) (index Dl A G0 A0 keep) a) = former (rule_ plain_name) (index Dl A G1 A1 keep1) (D_sub a).
Proof.
  intros d op. inversion d as [| |? ? ? r ? row all da]; subst. rewrite rows in row. destruct (row_parts _ _ _ _ _ _ row) as [k [f [eA er]]]. subst r.
  inversion all as [|? ? one _]; subst. inversion one as [| ? ? wD dA | |]; subst. cbn [arity result] in *.
  destruct (dual_op Dl A wD dA op) as [eD eA']. pose proof (sub_length T _ _ _ da) as La. cbn [arity] in La.
  set (ix := index Dl A G0 (subst_ty A k) keep).
  change (D_tm (former (rule_ plain_name) ix a)) with (put_tm (planar_image rule_ T view_ name_of terms (rule_ plain_name) ix (map_data D ix)) (D_sub a)).
  unfold planar_image. rewrite name_of_cell. change (arity_of (map_data D ix)) with (D_ctx Dl). rewrite eD.
  assert (hA : Generic.higher (subst_ty A k) = false).
  { unfold Generic.op_case in op. destruct A as [|C x y|C x y]; try (rewrite andb_false_r in op; discriminate). destruct C; [reflexivity|..]; cbn [Generic.node_io] in op; rewrite andb_false_r in op; discriminate. }
  unfold plain_dual_planar. change (map_data D ix) with (index (D_ctx Dl) (D_ty A) (D_ctx G0) (D_ty (subst_ty A k)) (D_sub keep)). rewrite eD, eA'.
  unfold ix at 1. unfold index at 1 2. cbv beta iota. fold (index Dl A G0 (subst_ty A k) keep). fold ix. fold (index Dl A (D_ctx G0) (D_ty (subst_ty A k)) (D_sub keep)).
  destruct (mixed_ctx rule_ same G0).
  - unfold plain_dual. destruct (refl_shape rule_ T ix) eqn:e1.
    { exfalso. destruct (refl_shape_spec rule_ T ix e1) as [H [ls [rest [e _]]]]. unfold ix, index in e. injection e as _ _ eA2 _. subst A. unfold Generic.op_case in op. now rewrite andb_false_r in op. }
    destruct (arrow_shape rule_ T ix) eqn:e2.
    { exfalso. destruct (arrow_shape_spec rule_ T ix e2) as [H [ls [rest [e _]]]]. unfold ix, index in e. injection e as eD2 _ _ _. unfold Generic.op_case in op. apply andb_true_iff in op as [tr _].
      destruct (trees_entries _ tr _ _ ltac:(rewrite eD2; cbn [Multimap.entries]; apply in_or_app; right; now left)) as [h|h]; [discriminate|now apply h]. }
    exists (dual_ctx G0), (subst_ty (D_ty (subst_ty A k)) (turned G0)), (reorder (PasteDual.pcq (plain_ctx G0)) keep).
    unfold general_dual, ix, index. cbn [arity_of]. rewrite put_former by (now rewrite map_sub_len). reflexivity.
  - rewrite low_perms by exact hA. unfold index. cbv beta iota. rewrite (re_ctx_id Dl _ _ (lift_id keep) (lift_id keep)), (renaming_ext _ (fun i => i)), renaming_id by exact (lift_id keep).
    rewrite (proj1 (subst_ids _)). unfold coh_, coherence. unfold full_contraction, contraction in f. rewrite f. exists G0, (subst_ty A k), keep. rewrite put_former by (now rewrite map_sub_len). reflexivity.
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
Hypothesis name_refl : forall k, same k k = true.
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
    destruct (Generic.is_plain rule_ same k) eqn:pk; [|discriminate e]. destruct (Generic.op_case view_ Dl A) eqn:op; [|discriminate e]. cbn [andb] in e.
    apply (same_name_sound K T) in pk. subst k. change (d_ctx Dl [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) with (index Dl A G0 A0 keep) in *.
    destruct (dual_plain_op G Dl A G0 A0 keep s B d op) as (G1 & A1 & keep1 & ->). unfold index. cbn [Generic.value]. unfold Generic.is_plain. rewrite name_refl, op. cbn [andb].
    destruct (Generic.total view_ Dl []) as [[[tree ls] r]|]; [|discriminate e]. exact (replace_mono _ _ tree v pt e).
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
  intros w dB ds dt h. unfold Generic.coh_case in *. destruct B as [|C x y|C x y]; try discriminate h. destruct C; try discriminate h.
  destruct (Generic.value rule_ same view_ 50 G0 s) as [v|] eqn:ev; [|discriminate h]. destruct (Generic.value rule_ same view_ 50 G0 t) as [u|] eqn:eu; [|discriminate h].
  rewrite !andb_true_iff in h. destruct h as [[[tr eq] nodes] objs]. pose proof (tr_eqb_sound _ _ eq) as <-.
  rewrite (dual_fixed G0 w (trees_entries G0 tr)). change (D_ty (arr star x y)) with (arr star (D_tm x) (D_tm y)).
  rewrite (value_dual 50 G0 t _ v dt eu), (value_dual 50 G0 s _ v ds ev). rewrite tr, eq, nodes. cbn [andb].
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
  unfold Generic.coh_case in h. destruct B as [|C x y|C x y]; try discriminate h. destruct C; try discriminate h.
  destruct form as [->| ->].
  - change (D_ty (arr (arr star x y) s t)) with (arr (arr star (D_tm x) (D_tm y)) (D_tm t) (D_tm s)). cbn [Generic.tree_side]. change (D_ty (arr star x y)) with (arr star (D_tm x) (D_tm y)) in h'. now rewrite h'.
  - change (D_ty (eqv (arr star x y) s t)) with (eqv (arr star (D_tm x) (D_tm y)) (D_tm t) (D_tm s)). cbn [Generic.tree_side]. change (D_ty (arr star x y)) with (arr star (D_tm x) (D_tm y)) in h'. now rewrite h'.
Qed.
Corollary dual_op_side G0 A0 : ok_ctx K T G0 -> ok_ty K T G0 A0 -> Generic.op_case view_ G0 A0 = true -> Generic.tree_side rule_ same view_ (D_ctx G0) (D_ty A0) = true.
Proof.
  intros w d h. destruct (dual_op G0 A0 w d h) as [-> ->]. unfold Generic.op_case in h. destruct A0 as [|C x y|C x y]; try (rewrite andb_false_r in h; discriminate).
  destruct C; [|rewrite andb_false_r in h; discriminate..]. exact h.
Qed.
End Cases.
