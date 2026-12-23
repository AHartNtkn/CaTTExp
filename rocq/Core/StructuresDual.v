(* The duality D on the rows of Core/Structures.v (notes/structures-duality-d.md,
   S129), first part. For any map that keeps the direction of maps between
   objects ([rev0]) and whose coherence images bring in no variables
   ([coh_vars]), and so for D of Core/DualCoh.v:
   - the signature checks are kept ([r_signature], [r_any_signature]): an entry
     keeps its shape, with the ends of its cells swapped where the map reverses;
   - at an index with no base, d_ctx E [] d_nil, the rows (form), (gen) and
     (lift) at the mapped index are the mapped rows ([r_rows], [dual_rows]),
     when (form) and (gen) at such indexes go to the formers at the mapped
     index (nothing is assumed about the images elsewhere).
   Not here: the index with a base, d_ctx E [] (d_sub t d_nil), whose signature
   [based] is built with [comp_ty], whose D-image is not [comp_ty] at the
   dual entries (the obstacle of the note, §2), and the lift cell, (unit), (unit-β), (nat) and
   (nat-β). Also not here: extended carriers N ↓ X, X ↓ N (notes/extension-by-comma.md). The
   results are for the test of heads that recognizes none ([no_ext]): the rows here are
   [st_rows] with [no_ext], not the kernel's [st_rows] with [same_head]. That the two agree at
   signatures with no extended carrier is not proved, and what D does at N ↓ X (presumably
   X ↓ N) is open (notes/open-issues.md, S129). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Maps Core.Cells Core.Contract Core.ContractNatural Core.Brep Core.BrepNatural Core.Structures Core.DualCoh.
Import ListNotations.

Section Reversing.
Context {K : Type} (m : @table_map K K) (st : st_name -> K).
(* No extended carrier is recognized *)
Definition no_ext : K -> K -> bool := fun _ _ => false.
Local Notation same := no_ext.
Hypothesis rev0 : reverse m 0 = false.
Hypothesis coh_vars : forall D0 A0 D A s, incl (tm_vars (coh_image m D0 A0 D A s)) (sub_vars s).
Implicit Types (E D : Ctx K) (t a c : Tm K) (A B C : Ty K) (s : Sub K).
Local Notation mt := (map_tm m). Local Notation mT := (map_ty m). Local Notation mC := (map_ctx m). Local Notation mS := (map_sub m).

Lemma r_vars : (forall t, incl (tm_vars (mt t)) (tm_vars t)) /\ (forall s, incl (sub_vars (mS s)) (sub_vars s)).
Proof.
  destruct (syntax_ind K (fun _ => True) (fun t => incl (tm_vars (mt t)) (tm_vars t)) (fun s => incl (sub_vars (mS s)) (sub_vars s))) as [_ all];
    try exact all; auto; intros; cbn [map_tm map_sub tm_vars sub_vars].
  - apply incl_refl.
  - exact (incl_tran (coh_vars _ _ _ _ _) H).
  - change (incl (tm_vars (put_tm (tm_image m k ix (map_data m ix)) (mS s))) (sub_vars s)). unfold put_tm. destruct (tm_image m k ix (map_data m ix)) as [[n t]|]; [|apply incl_nil_l].
    destruct (Nat.eqb (sub_len (mS s)) n && tm_in n t) eqn:e; [|apply incl_nil_l].
    apply andb_true_iff in e as [e f]. apply Nat.eqb_eq in e as <-. eapply incl_tran; [exact (proj1 subst_vars t _ f)|exact H].
  - apply incl_refl.
  - apply incl_app; [now apply incl_appl|now apply incl_appr].
Qed.
Lemma r_uses q t : uses_from q t = false -> uses_from q (mt t) = false.
Proof.
  rewrite !(proj1 (proj2 (uses_vars q))). intros no. apply not_true_iff_false. intros yes. apply not_true_iff_false in no. apply no.
  apply existsb_exists in yes as [x [here e]]. apply existsb_exists. exists x. split; [exact (proj1 r_vars t x here)|exact e].
Qed.
Lemma r_lookup_star E i : lookup E i = Some star -> lookup (mC E) i = Some star.
Proof. intros e. now rewrite (map_lookup m E i star e). Qed.
Lemma r_sort_at q E i : sort_at q E i = true -> sort_at q (mC E) i = true.
Proof.
  unfold sort_at. intros h. parts. rewrite H. cbn. destruct (lookup E i) as [[]|] eqn:e; try discriminate. now rewrite (r_lookup_star E i e).
Qed.
Lemma classify_c q E (t : Tm K) : uses_from q t = false -> classify st same q E t = Some p_const.
Proof.
  destruct t as [j| |]; cbn [classify]; intros u; [|now rewrite u..].
  cbn [uses_from] in u. unfold sort_at. rewrite u. cbn [andb]. apply Nat.leb_gt in u. destruct (Nat.ltb_spec j q); [reflexivity|lia].
Qed.
Lemma ext_none t : ext_args st same t = None.
Proof. unfold ext_args. destruct t; try reflexivity. repeat match goal with |- match ?x with _ => _ end = _ => destruct x; try reflexivity end. Qed.
Lemma r_classify q E t p : classify st same q E t = Some p -> classify st same q (mC E) (mt t) = Some p.
Proof.
  destruct p as [k|k d|].
  - intros c. destruct (classify_sort st same _ _ _ _ c) as [-> so]. change (mt (var k)) with (@var K k). cbn [classify].
    now rewrite (r_sort_at q E k so).
  - unfold classify. destruct t as [j|D A r|f ix r].
    + destruct (sort_at q E j); [discriminate|]. destruct (Nat.ltb j q); discriminate.
    + destruct (negb _); [discriminate|]. cbn. discriminate.
    + destruct (negb _); [discriminate|]. now rewrite ext_none.
  - intros c. destruct t as [j|D A r|f ix r].
    + cbn [classify] in c |- *. change (mt (var j)) with (@var K j). cbn [classify]. destruct (sort_at q E j) eqn:so; [discriminate|].
      destruct (Nat.ltb j q) eqn:lt; [|discriminate]. apply Nat.ltb_lt in lt.
      assert (sort_at q (mC E) j = false) as -> by (unfold sort_at; now rewrite (proj2 (Nat.leb_gt q j) lt)).
      destruct (Nat.ltb_spec j q); [reflexivity|lia].
    + apply classify_c, r_uses. cbn [classify] in c. destruct (uses_from q (coh D A r)) eqn:u; [|reflexivity]. cbn in c. discriminate.
    + apply classify_c, r_uses. unfold classify in c. destruct (uses_from q (former f ix r)) eqn:u; [|reflexivity].
      cbn [negb] in c. destruct (ext_args st same (former f ix r)) as [[[[[? ?] ?] [| |]] [| |]]|]; try discriminate. destruct (_ && _); discriminate.
Qed.

(* Shapes of entries: D keeps the shape and swaps the ends of cells of
   dimension ≥ 2 exactly where [reverse] says *)
Definition swap_if (b : bool) (u v : Tm K) : Tm K * Tm K := if b then (v, u) else (u, v).
Definition r_cshape (sh : cshape) : cshape := match sh with
  | c_sort => c_sort | c_op Sr Tg => c_op (mt Sr) (mt Tg)
  | c_cell d Sr Tg u v => let '(u', v') := swap_if (reverse m 1) (mt u) (mt v) in c_cell d (mt Sr) (mt Tg) u' v'
  | c_cell3 d1 d2 Sr Tg u v r r' => let '(u', v') := swap_if (reverse m 1) (mt u) (mt v) in
      let '(r1, r1') := swap_if (reverse m 2) (mt r) (mt r') in c_cell3 d1 d2 (mt Sr) (mt Tg) u' v' r1 r1' end.
Lemma r_cshape_of A sh : cshape_of A = Some sh -> cshape_of (mT A) = Some (r_cshape sh).
Proof.
  intros h. unfold cshape_of in h.
  repeat match type of h with context [match ?X with _ => _ end] => is_var X; destruct X end; try discriminate h;
  injection h as <-; cbn [map_ty dim r_cshape swap_if]; unfold directed, directed_eqv; rewrite ?rev0;
  destruct (reverse m 1), (reverse m 2); reflexivity.
Qed.
(* The checks read only the ends Sr, Tg of the shape, which D maps as terms *)
Lemma r_entry_ok first q E A : Structures.entry_ok st same first q E A = true -> Structures.entry_ok st same first q (mC E) (mT A) = true.
Proof.
  unfold Structures.entry_ok, ends_ok. destruct (cshape_of A) as [sh|] eqn:e; [|discriminate]. rewrite (r_cshape_of _ _ e).
  destruct sh; cbn [r_cshape]; destruct (reverse m 1), (reverse m 2); cbn [swap_if]; try reflexivity; destruct (classify st same q E Sr) eqn:c1; try discriminate;
    destruct (classify st same q E Tg) eqn:c2; try discriminate; pose proof (r_classify q E _ _ c1) as k1; pose proof (r_classify q E _ _ c2) as k2; rewrite ?k1, ?k2; exact (fun x => x).
Qed.
Lemma r_lookup E j : lookup (mC E) j = option_map mT (lookup E j).
Proof. induction E as [|E IH A]; cbn; [reflexivity|]. rewrite map_len. now destruct (Nat.eqb j (len E)). Qed.
Theorem r_signature first q E : signature st same first q E = true -> signature st same first q (mC E) = true.
Proof.
  unfold signature. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite r_lookup. destruct (lookup E j); [|discriminate]. now apply r_entry_ok.
Qed.
Lemma r_covariant_entry q E A : covariant_entry st same true q E A = true -> covariant_entry st same true q (mC E) (mT A) = true.
Proof.
  unfold covariant_entry, covariant_ends. destruct (cshape_of A) as [sh|] eqn:e; [|discriminate]. rewrite (r_cshape_of _ _ e).
  destruct sh; cbn [r_cshape]; destruct (reverse m 1), (reverse m 2); cbn [swap_if]; try reflexivity; destruct (classify st same q E Sr) eqn:c1; try discriminate;
    destruct (classify st same q E Tg) eqn:c2; try (destruct p; discriminate); pose proof (r_classify q E _ _ c1) as k1; pose proof (r_classify q E _ _ c2) as k2; rewrite ?k1, ?k2; exact (fun x => x).
Qed.
Theorem r_any_signature q E : any_signature st same true q E = true -> any_signature st same true q (mC E) = true.
Proof.
  unfold any_signature. rewrite map_len, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite r_lookup. destruct (lookup E j); [|discriminate]. now apply r_covariant_entry.
Qed.

(* The rows (form), (gen) and (lift) at an index with no base *)
Context (cell : coh_name -> K).
(* Only (form) and (gen), and only at indexes with no base, are read *)
Hypothesis st_image : forall (b : st_name) ix0 E r, s_kind b = s_form \/ s_kind b = s_gen ->
  st_rows st cell same b (d_ctx E [] d_nil) = Some r ->
  tm_image m (st b) ix0 (d_ctx E [] d_nil) = Some (len (arity r), former (st b) (d_ctx E [] d_nil) (ids (len (arity r)))).
Local Notation rows := (st_rows st cell same).
Lemma r_st (b : st_name) E s r : s_kind b = s_form \/ s_kind b = s_gen -> rows b (map_data m (d_ctx E [] d_nil)) = Some r -> sub_len s = len (arity r) ->
  mt (former (st b) (d_ctx E [] d_nil) s) = former (st b) (map_data m (d_ctx E [] d_nil)) (mS s).
Proof.
  intros kd found length. set (ix := d_ctx E [] d_nil) in *. change (mt (former (st b) ix s)) with (put_tm (tm_image m (st b) ix (map_data m ix)) (mS s)).
  rewrite (st_image _ _ (mC E) _ kd found). cbn [put_tm]. rewrite map_sub_len, length, Nat.eqb_refl.
  cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm]. rewrite <- length, <- (map_sub_len m). now rewrite compose_ids.
Qed.
Lemma r_arr0 t u : mT (arr star t u) = arr star (mt t) (mt u).
Proof. change (mT (arr star t u)) with (directed (reverse m 0) star (mt t) (mt u)). unfold directed. now rewrite rev0. Qed.
Lemma r_take n G : mC (Brep.take n G) = Brep.take n (mC G).
Proof. induction G as [|G IH A]; [reflexivity|]. change (mC (extend G A)) with (extend (mC G) (mT A)). cbn [Brep.take len]. rewrite map_len. destruct (Nat.leb (S (len G)) n); [reflexivity|exact IH]. Qed.
Lemma r_fold_sub (f g : nat -> Tm K) l s0 : (forall j, In j l -> mt (f j) = g j) ->
  mS (fold_left (fun s j => sub_extend s (f j)) l s0) = fold_left (fun s j => sub_extend s (g j)) l (mS s0).
Proof.
  revert s0. induction l as [|j l IH]; intros s0 fg; [reflexivity|]. cbn [fold_left]. rewrite IH by (intros; apply fg; now right).
  change (mS (sub_extend s0 (f j))) with (sub_extend (mS s0) (mt (f j))). now rewrite (fg j (or_introl eq_refl)).
Qed.
Lemma sig_len first q E : signature st same first q E = true -> q <= len E.
Proof. unfold signature. rewrite andb_true_iff. intros [l _]. now apply Nat.leb_le. Qed.
Lemma sig_entry first q E j B : signature st same first q E = true -> q <= j -> lookup E j = Some B -> exists sh, cshape_of B = Some sh.
Proof.
  unfold signature. rewrite andb_true_iff, forallb_forall. intros [l h] qj lk. assert (j < len E) as jl.
  { clear -lk. revert j lk. induction E as [|G IH A]; cbn; intros j lk; [discriminate|]. destruct (Nat.eqb_spec j (len G)); [lia|]. specialize (IH j lk). lia. }
  apply Nat.leb_le in l. assert (In j (seq q (len E - q))) as inj by (apply in_seq; lia). specialize (h j inj). rewrite lk in h. unfold Structures.entry_ok in h.
  destruct (cshape_of B); [now eexists|discriminate].
Qed.
Lemma r_not_star B sh : cshape_of B = Some sh -> (mT B = star <-> B = star).
Proof.
  intros e. split; [|now intros ->]. destruct B as [|B t u|B t u]; cbn [map_ty]; unfold directed, directed_eqv; intros h.
  - reflexivity.
  - destruct (reverse m (dim B)); discriminate.
  - destruct (reverse m (dim B)); discriminate.
Qed.
Section Plain.
Context (first : bool) (q : nat) (E : Ctx K).
Hypothesis sg : signature st same first q E = true.
Let ix := d_ctx E [] d_nil.
Lemma r_plain : structure_sig st cell same first q (map_data m ix) = Some (mC E).
Proof. change (map_data m ix) with (d_ctx (mC E) [] (@d_nil K)). cbn [structure_sig]. now rewrite (r_signature _ _ _ sg). Qed.
Lemma plain_sig : structure_sig st cell same first q ix = Some E.
Proof. unfold ix. cbn [structure_sig]. now rewrite sg. Qed.
Lemma r_op_entry k : op_entry q E k = true -> op_entry q (mC E) k = true.
Proof.
  unfold op_entry. rewrite !andb_true_iff. intros [qk h]. split; [exact qk|]. apply Nat.leb_le in qk.
  destruct (lookup E k) as [B|] eqn:l; [|discriminate]. rewrite (map_lookup m E k B l).
  destruct (sig_entry _ _ _ _ _ sg qk l) as [sh e]. destruct (mT B) eqn:mB; try reflexivity.
  apply (r_not_star _ _ e) in mB. now subst B.
Qed.
Lemma r_sort_entry k : sort_entry q E k = true -> sort_entry q (mC E) k = true.
Proof. exact (r_sort_at q E k). Qed.
Lemma r_form k s : sort_entry q E k = true -> sub_len s = q ->
  mt (at_head st s_form first q k ix s) = at_head st s_form first q k (map_data m ix) (mS s).
Proof.
  intros se l. unfold at_head. apply (r_st _ E _ (Structures.mk_row [is_ctx (mC E)] (Brep.take q (mC E)) star)); [now left|..].
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. fold ix. rewrite r_plain. now rewrite (r_sort_entry k se).
  - cbn [arity Structures.mk_row]. rewrite BrepNatural.take_len; [exact l|]. rewrite map_len. exact (sig_len _ _ _ sg).
Qed.
Lemma r_gen k s : op_entry q E k = true -> sub_len s = q ->
  mt (at_head st s_gen first q k ix s) = at_head st s_gen first q k (map_data m ix) (mS s).
Proof.
  intros oe l. destruct (lookup E k) as [B|] eqn:lk; [|unfold op_entry in oe; rewrite lk in oe; now rewrite andb_false_r in oe].
  unfold at_head. apply (r_st _ E _ (Structures.mk_row [is_ctx (mC E)] (Brep.take q (mC E)) (subst_ty (mT B) (gen_sub st first q (map_data m ix) (mC E))))); [now right|..].
  - unfold st_rows. cbn [s_kind s_first s_q s_i]. fold ix. now rewrite r_plain, (map_lookup m E k B lk), (r_op_entry _ oe).
  - cbn [arity Structures.mk_row]. rewrite BrepNatural.take_len; [exact l|]. rewrite map_len. exact (sig_len _ _ _ sg).
Qed.
Lemma r_gen_sub : mS (gen_sub st first q ix E) = gen_sub st first q (map_data m ix) (mC E).
Proof.
  unfold gen_sub. rewrite map_len, (r_fold_sub _ (gen_term st first q (map_data m ix) (mC E))), map_ids; [reflexivity|].
  intros j inj. apply in_seq in inj. pose proof (sig_len _ _ _ sg).
  assert (exists B, lookup E j = Some B) as [B lk].
  { destruct (lookup E j) eqn:e; [now eexists|]. exfalso. assert (j < len E) as jl by lia. clear -e jl. revert j e jl. generalize E as G.
    induction G as [|G IH A]; cbn; intros j e jl; [lia|]. destruct (Nat.eqb_spec j (len G)); [discriminate|]. apply (IH j e). lia. }
  destruct (sig_entry first q E j B sg ltac:(lia) lk) as [sh e]. pose proof (r_not_star _ _ e) as iff.
  unfold gen_term. rewrite (map_lookup m E j B lk), lk.
  assert (sub_len (@ids K q) = q) as lq by apply ids_len.
  destruct B eqn:eB.
  1: rewrite (proj2 iff eq_refl), (r_form j (ids q)), map_ids; [reflexivity| |exact lq]; unfold sort_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q j) ltac:(lia)).
  all: destruct (mT _) eqn:mB; [discriminate (proj1 iff eq_refl)|..];
    (rewrite (r_gen j (ids q)), map_ids; [reflexivity| |exact lq]; unfold op_entry; rewrite lk; now rewrite (proj2 (Nat.leb_le q j) ltac:(lia))).
Qed.
(* D carries the rows (form), (gen) and (lift) at E to the same rows at D E *)
Theorem r_rows (b : st_name) r : s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift ->
  s_first b = first -> s_q b = q -> rows b ix = Some r -> rows b (map_data m ix) = Some (map_row m r).
Proof.
  intros kd ef eq_ found. unfold st_rows in *. rewrite ef, eq_ in *. rewrite plain_sig in found. rewrite r_plain.
  destruct kd as [k|[k|k]]; rewrite k in *.
  - destruct (sort_entry q E (s_i b)) eqn:se; [|discriminate]. injection found as <-.
    rewrite (r_sort_entry _ se). unfold map_row, Structures.mk_row. cbn. now rewrite r_take.
  - destruct (lookup E (s_i b)) as [B|] eqn:lk; [|discriminate]. destruct (op_entry q E (s_i b)) eqn:oe; [|discriminate].
    injection found as <-. rewrite (map_lookup m E _ B lk), (r_op_entry _ oe). unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise].
    rewrite r_take, map_subst. fold ix. now rewrite r_gen_sub.
  - destruct (sort_entry q E (s_i b)) eqn:se; [|discriminate]. injection found as <-.
    rewrite (r_sort_entry _ se). unfold map_row, Structures.mk_row. cbn [premises arity result map map_premise]. f_equal. f_equal.
    pose proof (r_form (s_i b) (ids q) se (ids_len q)) as fm. rewrite map_ids in fm.
    destruct first; rewrite r_arr0, fm; reflexivity.
Qed.
End Plain.
End Reversing.

(* D of Core/DualCoh.v is such a map, whatever the images of the formers *)
Section D.
Context {K : Type} (tms : K -> Data K -> Data K -> option (nat * Tm K)).
Local Notation same := no_ext.
Local Notation D := (dual_map tms).
Lemma lookup_vars (r : Sub K) i : i < sub_len r -> incl (tm_vars (sub_lookup r i)) (sub_vars r).
Proof.
  induction r as [|r IH t]; cbn [sub_len sub_lookup sub_vars]; [lia|]. intros below.
  destruct (Nat.eqb_spec i (sub_len r)); [apply incl_appr, incl_refl|apply incl_appl, IH; lia].
Qed.
Lemma reorder_vars q (r : Sub K) : incl (sub_vars (reorder q r)) (sub_vars r).
Proof.
  unfold reorder. enough (forall n, n <= sub_len r -> incl (sub_vars (reorder_upto q r n)) (sub_vars r)) by now apply H.
  induction n as [|n IH]; intros le; cbn [reorder_upto sub_vars]; [apply incl_nil_l|]. apply incl_app; [apply IH; lia|].
  destruct (Nat.ltb_spec (q n) (sub_len r)); apply lookup_vars; lia.
Qed.
Lemma D_rev0 : reverse D 0 = false. Proof. reflexivity. Qed.
Lemma D_coh_vars D0 A0 D1 A s : incl (tm_vars (coh_image D D0 A0 D1 A s)) (sub_vars s).
Proof. cbn [coh_image dual_map coh_dual tm_vars]. apply reorder_vars. Qed.
(* D carries (form), (gen) and (lift) at a signature E with no extended carrier to the same rows at D E,
   when it sends the structure formers to the formers at the dual index. *)
Theorem dual_rows (st : st_name -> K) (cell : coh_name -> K)
  (st_image : forall (b : st_name) ix0 E r, s_kind b = s_form \/ s_kind b = s_gen ->
     st_rows st cell same b (d_ctx E [] d_nil) = Some r ->
     tms (st b) ix0 (d_ctx E [] d_nil) = Some (len (arity r), former (st b) (d_ctx E [] d_nil) (ids (len (arity r)))))
  first q E (b : st_name) r : signature st same first q E = true ->
  s_kind b = s_form \/ s_kind b = s_gen \/ s_kind b = s_lift -> s_first b = first -> s_q b = q ->
  st_rows st cell same b (d_ctx E [] d_nil) = Some r ->
  st_rows st cell same b (map_data D (d_ctx E [] d_nil)) = Some (map_row D r).
Proof. intros sg. exact (r_rows D st D_rev0 D_coh_vars cell st_image first q E sg b r). Qed.
End D.
