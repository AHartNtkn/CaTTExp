(* The input word reads the refl terms that the contraction of levels of ≡ puts into
   a type (S127 (i)): over the disk of a tower of cells in a middle gap (the context
   of MiddleTowers.v's Reading section), ρ_{i+1} = refl at ρ_i (EqLevels.v) is read as
   the coherence over the globular disk of the read type ρ_i ≡ ρ_i, and T_i as the
   type built from these. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Variables Core.Contract Core.ContractRun Core.ContractInduction Core.ContractShapes Core.Multimap Core.PlanarTree Core.PlanarWordFuel Core.MiddleTowers Core.EqLevels.
Import ListNotations.
Import PlanarTree.Generic.

Section Word.
Context {K : Type} (view_ : K -> option mm_name) (mm : mm_name -> K) (view_mm : forall m, view_ (mm m) = Some m).
Context (rule_ : Contract.coh_name -> K) (same : K -> K -> bool).
Hypothesis same_refl : forall x, same x x = true.
Variables (n g : nat) (cs : list (Ty K)).
Hypothesis cells_n : Forall (cell_n view_ n) cs.
Hypothesis some_cell : cs <> [].
Hypothesis rb_cs : Forall (rb mm n cs) cs.
Local Abbreviation G := (vctx n (hom_n mm n :: hom_n mm n :: cs)).
Variable A0 : Ty K.
Hypothesis rb_A0 : rb mm n cs A0.
Local Abbreviation b := (S n + S (length cs)).
Variable rep : nat -> nat.
Local Abbreviation P := {| w_tree := Nd (S n) (repeat Lf n); w_leaves := seq 0 n; w_root := n; w_rep := rep; w_outs := [n] |}.
Hypothesis eP : wparts_of view_ G = Some P.
Local Abbreviation env := (make_env view_ G P [n]).
Local Abbreviation r := (refl_ rule_).
Local Abbreviation T_ := (etype A0 b r).
Local Abbreviation rho := (ecell A0 b r).
(* each ρ_{i+1} is a plain coherence read at (G, T_{i+1}), with the variables of G kept *)
Hypothesis former_form : forall i, exists X Y s0, rho (S i) = former (rule_ plain_name) (index X Y G (T_ (S i)) (ids (S b))) s0 /\
  forall j, j < S b -> nth_error (sub_terms s0) j = Some (var j).
Local Abbreviation Ts := (star :: star :: map (rd n) (hom_n mm n :: hom_n mm n :: cs)).
Local Abbreviation GT := (fold_left extend Ts empty).
Hypothesis GT_pasting : is_pasting GT = true.
Fixpoint gtw (i : nat) : Ty K * Tm K := match i with
  | 0 => (rd n A0, rdt n (var b))
  | S i => let '(T, p) := gtw i in (eqv T p p, coh_ rule_ GT (eqv T p p) (ids (len GT))) end.
Definition gtype i := fst (gtw i).
Definition gcell i := snd (gtw i).
Lemma gtype_step i : gtype (S i) = eqv (gtype i) (gcell i) (gcell i). Proof. unfold gtype, gcell. cbn [gtw]. now destruct (gtw i). Qed.
Lemma gcell_step i : gcell (S i) = coh_ rule_ GT (gtype (S i)) (ids (len GT)). Proof. rewrite gtype_step. unfold gtype, gcell. cbn [gtw]. now destruct (gtw i). Qed.
Hypothesis accepted : forall i, globular_accept GT (gtype (S i)) = true.

Lemma G_len : len G = S b. Proof. rewrite vctx_len. cbn [length]. lia. Qed.
Lemma only_trees_G : only_trees view_ G = false.
Proof.
  unfold only_trees. rewrite (G_objs view_ mm n cs cells_n), (G_nodes view_ mm view_mm n cs cells_n). unfold PlanarTree.Generic.es. rewrite vctx_entries.
  rewrite length_seq, length_app, length_map, length_seq. cbn [length combine seq]. destruct cs as [|c l]; [contradiction|]. cbn [length combine seq].
  apply Nat.eqb_neq. rewrite length_combine, length_seq. lia.
Qed.
Lemma vvalue_none X Y A keep s0 : vvalue rule_ same view_ G (former (rule_ plain_name) (index X Y G A keep) s0) = None.
Proof. unfold vvalue. cbn [tdepth]. unfold index. cbn [value]. unfold op_case. rewrite only_trees_G. now rewrite !andb_false_r. Qed.
Lemma sub_terms_ids m : sub_terms (ids (K := K) m) = map var (seq 0 m).
Proof. induction m as [|m IH]; [reflexivity|]. cbn [ids sub_terms]. rewrite IH, seq_S, map_app. reflexivity. Qed.
Lemma all_some_ext {A B} (f : A -> option B) (h : A -> B) l : (forall x, In x l -> f x = Some (h x)) -> all_some (map f l) = Some (map h l).
Proof. induction l as [|x l IH]; intros e; [reflexivity|]. cbn [map all_some]. rewrite (e x (or_introl eq_refl)), IH by (intros y i; apply e; now right). reflexivity. Qed.
Lemma kept_ids (s0 : Sub K) m : (forall j, j < m -> nth_error (sub_terms s0) j = Some (var j)) ->
  all_some (map (kept (ids m) s0) (seq 0 (sub_len (ids (K := K) m)))) = Some (map var (seq 0 m)).
Proof.
  intros h. rewrite ids_len. apply all_some_ext. intros j i. apply in_seq in i. unfold kept. rewrite sub_terms_ids, nth_error_map, nth_error_seq by lia.
  replace (Nat.ltb j m) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. rewrite Nat.add_0_l. apply h. lia.
Qed.
Lemma all_some_nth {A B} (f : nat -> option B) (h : A -> B) (L : list A) (d : A) a : (forall j, j < length L -> f (a + j) = Some (h (nth j L d))) ->
  all_some (map f (seq a (length L))) = Some (map h L).
Proof.
  revert a. induction L as [|x L IH]; intros a e; [reflexivity|]. cbn [length seq map all_some]. rewrite <- (Nat.add_0_r a) at 1. rewrite (e 0) by (cbn; lia). cbn [nth].
  rewrite IH; [reflexivity|]. intros j l. replace (S a + j) with (a + S j) by lia. apply (e (S j)). cbn. lia.
Qed.
Lemma all_some_shift (F : nat -> option (Tm K)) m : forall a c, (forall j, j < m -> F (a + j) = Some (var (c + j))) -> all_some (map F (seq a m)) = Some (map var (seq c m)).
Proof.
  induction m as [|m IH]; intros a c e; [reflexivity|]. cbn [seq map all_some]. rewrite <- (Nat.add_0_r a) at 1. rewrite (e 0) by lia. rewrite Nat.add_0_r.
  rewrite (IH (S a) (S c)); [reflexivity|]. intros j l. replace (S a + j) with (a + S j) by lia. replace (S c + j) with (c + S j) by lia. apply e. lia.
Qed.
Lemma entries_list : S n :: S (S n) :: seq (S (S (S n))) (length cs) = seq (S n) (length (hom_n mm n :: hom_n mm n :: cs)). Proof. reflexivity. Qed.
Lemma Ts_read f (h : nat -> option (Ty K)) : cdepth G <= f ->
  all_some (map (fun sl => match sl with ws_obj j => h j | ws_entry e => match lookup G e with Some Be => wty rule_ same view_ f G env Be | None => None end end)
    (map ws_entry (S n :: S (S n) :: seq (S (S (S n))) (length cs)))) = Some (map (rd n) (hom_n mm n :: hom_n mm n :: cs)).
Proof.
  intros dG. rewrite entries_list, map_map. apply (all_some_nth _ (rd n) _ star). intros j l. rewrite (lookup_G mm n cs). destruct (Nat.ltb_spec (S n + j) (S n)); [lia|]. replace (S n + j - S n) with j by lia.
  rewrite (nth_error_nth' _ star l). apply (wty_rd view_ mm view_mm n cs cells_n P eq_refl eq_refl rule_ same).
  - destruct j as [|[|j]]; [apply rb_hom|apply rb_hom|]. cbn [nth]. rewrite Forall_forall in rb_cs. apply rb_cs, nth_In. cbn in l. lia.
  - pose proof (PlanarWordFuel.lookup_depth G (S n + j) (nth j (hom_n mm n :: hom_n mm n :: cs) star)) as e. rewrite (lookup_G mm n cs) in e. destruct (Nat.ltb_spec (S n + j) (S n)); [lia|].
    replace (S n + j - S n) with j in e by lia. rewrite (nth_error_nth' _ star l) in e. specialize (e eq_refl). lia.
Qed.
Lemma args_read f (h : nat -> option (Tm K)) : 1 <= f ->
  all_some (map (fun sl => match sl with ws_obj j => h j | ws_entry e => match nth_error (var 0 :: map var (seq 1 b)) e with Some a => wtm rule_ same view_ f G env a | None => None end end)
    (map ws_entry (S n :: S (S n) :: seq (S (S (S n))) (length cs)))) = Some (map var (seq 2 (S (S (length cs))))).
Proof.
  intros pf. rewrite entries_list, map_map. cbn [length]. apply all_some_shift. intros j l.
  change (var 0 :: map var (seq 1 b)) with (map (@var K) (seq 0 (S b))). rewrite nth_error_map, nth_error_seq by lia.
  replace (Nat.ltb (S n + j) (S b)) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [option_map]. rewrite Nat.add_0_l.
  destruct f as [|f]; [lia|]. rewrite (wtm_slot view_ mm view_mm n cs cells_n P eq_refl rule_ same f) by (exists (S n + j); split; [reflexivity|lia]).
  cbn [rdt]. f_equal. f_equal. lia.
Qed.
Lemma read_levels i : (forall f, ydepth (T_ i) <= f -> wty rule_ same view_ f G env (T_ i) = Some (gtype i)) /\
  (forall f, mdepth (rho i) <= f -> wtm rule_ same view_ f G env (rho i) = Some (gcell i)).
Proof.
  induction i as [|i [IHt IHc]].
  - split.
    + intros f d. exact (wty_rd view_ mm view_mm n cs cells_n P eq_refl eq_refl rule_ same A0 f rb_A0 d).
    + intros f d. destruct f as [|f]; [cbn in d; lia|]. apply (wtm_slot view_ mm view_mm n cs cells_n P eq_refl rule_ same f). exists b. split; [reflexivity|]. lia.
  - assert (ty : forall f, ydepth (T_ (S i)) <= f -> wty rule_ same view_ f G env (T_ (S i)) = Some (gtype (S i))).
    { intros f d. rewrite etype_step in *. rewrite gtype_step. destruct f as [|f]; [cbn in d; lia|]. rewrite yd_eqv in d. cbn [wty]. rewrite IHt, IHc by lia. reflexivity. }
    split; [exact ty|]. intros f d. destruct (former_form i) as (X & Y & s0 & e & hs). rewrite e in *. destruct f as [|f]; [cbn in d; lia|].
    remember (ids (S b)) as kk eqn:Ekk. remember (T_ (S i)) as TT eqn:ETT. simpl wtm. rewrite vvalue_none. unfold is_plain. rewrite same_refl. subst kk. rewrite (kept_ids s0 (S b) hs).
    rewrite eP. change (fold_left sub_extend (map var (seq 0 (S b))) sub_empty) with (arguments (map (@var K) (seq 0 (S b)))).
    rewrite (arguments_ids (S b) var) by reflexivity. rewrite sub_terms_ids. cbn [w_outs map all_some].
    rewrite (rep_n view_ mm view_mm n cs cells_n), (lookup_hom1 mm n cs), nth_error_map, nth_error_seq by lia. cbn [option_map]. rewrite (proj1 (subst_ids _)).
    assert (dG : cdepth G <= f /\ ydepth TT <= f) by (unfold index in d; cbn [mdepth ddepth] in d; lia). destruct dG as [dG dT].
    assert (fG : ydepth (hom_n mm n) <= f) by (pose proof (PlanarWordFuel.lookup_depth G (S n) _ (lookup_hom1 mm n cs)); lia).
    rewrite (wty_rd view_ mm view_mm n cs cells_n P eq_refl eq_refl rule_ same (hom_n mm n) f (rb_hom mm n cs) fG).
    replace (S n <? S b) with true by (symmetry; apply Nat.ltb_lt; lia). replace (rd n (hom_n mm n)) with (arrg (K := K) star (var 0) (var 1) 0) by reflexivity.
    cbv beta iota. cbn [option_map Nat.eqb Nat.ltb Nat.leb flat_map find app length andb forallb map fst snd].
    repeat rewrite (G_vertex view_ mm view_mm n cs cells_n). cbn [seq flat_map nth_error map app]. rewrite !app_nil_r. cbn [Nat.eqb option_map all_some]. rewrite (G_vertex view_ mm view_mm n cs cells_n).
    rewrite (Ts_read f _ dG), (ty f dT), (args_read f _ ltac:(pose proof (ydepth_pos (hom_n mm n)); lia)). cbn [option_map].
    pose proof (sorted_pasting GT (gtype (S i)) GT_pasting) as sp. unfold sorted_reading in sp. pose proof (f_equal (fun x => fst (fst x)) sp) as e1. pose proof (f_equal (fun x => snd (fst x)) sp) as e2. pose proof (f_equal snd sp) as e3. cbn [fst snd] in e1, e2, e3. rewrite e1, e2, e3, accepted.
    rewrite gcell_step. f_equal. f_equal. apply arguments_ids. intros x l.
    assert (lGT : len GT = S (S (S (S (length cs))))) by (rewrite MiddleTowers.len_fold; cbn [len length]; rewrite length_map; reflexivity).
    rewrite lGT in l. change (var 0 :: var 1 :: map var (seq 2 (S (S (length cs))))) with (map (@var K) (seq 0 (S (S (S (S (length cs))))))).
    rewrite nth_error_map, nth_error_seq by lia. replace (Nat.ltb x _) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
Qed.

(* The input word accepts T_{j+1} = (ρ_j ≡ ρ_j) over the disk *)
Hypothesis gaps_g : Forall (fun B => wgap B = Some g) cs.
Hypothesis valid : gap_valid n g = true.
Hypothesis middle : 1 <= g.
Hypothesis base_A0 : wbase view_ A0 = Some (io_n n).
Hypothesis gap_A0 : wgap A0 = Some g.
Lemma etype_word_facts j : wcell (T_ (S j)) = true /\ wbase view_ (T_ (S j)) = Some (io_n n) /\ wgap (T_ (S j)) = Some g.
Proof.
  rewrite etype_step. cbn [wcell wbase wgap]. split; [reflexivity|].
  induction j as [|j IH]; [unfold etype; cbn [etw fst]; split; assumption|]. rewrite etype_step. cbn [wbase wgap]. exact IH.
Qed.
Lemma gpl : gap_pos n g <= n.
Proof. unfold gap_valid in valid. destruct g as [|[|j]]; [cbn; lia|cbn; lia|]. cbn [gap_pos]. apply orb_true_iff in valid as [v|v]; apply Nat.leb_le in v || apply Nat.ltb_lt in v; lia. Qed.
Theorem tower_eq_word j : word_case rule_ same view_ G (T_ (S j)) = true.
Proof.
  destruct (etype_word_facts j) as (cell_A & base_A & gap_A).
  unfold word_case, word_reading. rewrite cell_A. cbn [negb].
  rewrite eP, base_A. unfold io_n at 1. cbn [w_leaves w_root fst snd]. rewrite io_eqb_refl. cbn [negb w_outs filter].
  rewrite (G_has view_ mm view_mm n cs cells_n g gaps_g some_cell). cbn [map]. rewrite (G_places view_ mm view_mm n cs cells_n g gaps_g some_cell valid).
  cbn [all_some option_map assignments flat_map map first_some app].
  rewrite (G_columns view_ mm view_mm n cs P eq_refl (n - gap_pos n g)) by (pose proof gpl; lia).
  unfold mem. cbn [forallb existsb]. rewrite Nat.eqb_refl. cbn [orb andb]. rewrite gap_A, valid. cbn [andb].
  replace (Nat.eqb (gap_pos n g) (n - (n - gap_pos n g))) with true by (symmetry; apply Nat.eqb_eq; pose proof gpl; lia). cbn [andb].
  rewrite (proj1 (read_levels (S j)) (wfuel G (T_ (S j)))) by apply Nat.le_max_r.
  rewrite (G_layout view_ mm view_mm n cs cells_n). cbn [map all_some].
  match goal with |- context [all_some (map ?F (map ws_entry (seq (S n) (S (S (length cs))))))] =>
    replace (all_some (map F (map ws_entry (seq (S n) (S (S (length cs))))))) with (Some (map (rd n) (hom_n mm n :: hom_n mm n :: cs))) end.
  - cbn [option_map]. pose proof (sorted_pasting GT (gtype (S j)) GT_pasting) as sp. rewrite sp. now rewrite accepted.
  - symmetry. change (seq (S n) (S (S (length cs)))) with (S n :: S (S n) :: seq (S (S (S n))) (length cs)). apply (Ts_read _ (fun _ => Some star)). apply Nat.le_max_l.
Qed.

(* At the disk of a tower the read type is accepted: its reading for the side condition
   is that of ContractShapes.v's T_{m, i+1}, which refl_side accepts *)
Variable m : nat.
Hypothesis GT_tower : GT = tower_ctx m 0.
Hypothesis rd_A0 : rd n A0 = arrows m.
Hypothesis rd_b : rdt n (var (K := K) b) = var (m + m).
Hypothesis m_pos : 1 <= m.
Local Abbreviation T' := (type_at (refl_ rule_) m).
Local Abbreviation rho' := (cell_at (refl_ rule_) m).
Lemma read_coherence k A : read_tm (coh_ rule_ (tower_ctx m k) A (kappa_at (refl_ rule_) m k)) = Old.coh (DesArity.disk m) (read_ty (subst_ty A (kappa_at (refl_ rule_) m k))) (old_ids (S (m + m))).
Proof. unfold coh_. rewrite coherence_tower by (first [exact (refl_in rule_)|intros _; exact (refl_steady_ rule_)]). cbn [read_tm index]. now rewrite read_base, pick_ids by (apply read_kappa). Qed.
Lemma gread i : read_ty (gtype i) = read_ty (T' i) /\ read_tm (gcell i) = read_tm (rho' i) /\ last_gaps (gtype i) = true /\ (exists C x y, gtype i = arr C x y \/ gtype i = eqv C x y).
Proof.
  induction i as [|i (IHt & IHc & IHl & IHs)].
  - unfold gtype, gcell, type_at, cell_at. cbn [gtw tower fst snd]. rewrite rd_A0, rd_b. split; [reflexivity|split; [reflexivity|split; [apply arrows_last|]]].
    destruct m as [|m']; [lia|]. cbn [arrows]. eauto.
  - rewrite gtype_step, type_step. split; [|split; [|split]].
    + cbn [read_ty]. now rewrite IHt, IHc.
    + rewrite gcell_step, (cell_next (rule_) m i). rewrite GT_tower, tower_len.
      rewrite !Nat.add_0_r. change (ids (S (m + m))) with (kappa_at (refl_ rule_) m 0). rewrite !read_coherence.
      change (kappa_at r m 0) with (ids (K := K) (S (m + m))). rewrite (proj1 (subst_ids _)), (refl_type rule_), type_step. cbn [read_ty]. rewrite gtype_step. cbn [read_ty]. now rewrite IHt, IHc.
    + exact IHl.
    + eauto.
Qed.
Theorem gaccepted i : globular_accept GT (gtype (S i)) = true.
Proof.
  unfold globular_accept. rewrite GT_tower, tower_pure, base_pasting. cbn [andb].
  rewrite <- (refl_side rule_ m i). rewrite gtype_step, type_step. destruct (gread i) as (et & ec & el & es).
  assert (sT : exists C x y, T' i = arr C x y \/ T' i = eqv C x y).
  { destruct i as [|i]; [unfold type_at; cbn [tower fst]; destruct m as [|m']; [lia|cbn [arrows]; eauto]|rewrite type_step; eauto]. }
  unfold side. cbn [last_gaps]. rewrite el, (type_last (refl_ rule_) m i). cbn [andb]. unfold side_cells.
  destruct es as (C & x & y & [e|e]), sT as (C' & x' & y' & [e'|e']); rewrite e in *; rewrite e' in *; cbn [read_ty] in *; rewrite et, ec; reflexivity.
Qed.
End Word.
