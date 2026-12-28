(* The coherence rule (coh) for ≡ under the duality D: the row of
   the dual index is there, and the dual coherence has the dual type. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax TypingWith Pasting PastingCheck GraySupport Duality PasteDual GrayDual GrayDualRaw DualShapes Pure.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.CellsNatural Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractArrange Core.ContractInduction Core.ContractInverse Core.ContractNatural Core.ContractStrict Core.ContractDeep Core.ContractDualDeep Core.ContractDual Core.ContractDualSide.
Import ListNotations.
Module W := CaTTExp.TypingWith.
Local Notation theory := CaTTExp.Pure.pure.
Local Notation gray := GraySupport.gray_side.

Section Row.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Context (facts : shapes_good cell T).
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (name_of_sound : forall k c, name_of k = Some c -> k = cell c).
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation arrow_of := (arrow_of cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation dual := (dual cell T name_of terms).
Local Notation D_ty := (map_ty dual). Local Notation D_tm := (map_tm dual). Local Notation D_ctx := (map_ctx dual).
Local Notation D_sub := (map_sub dual). Local Notation D_data := (map_data dual).

Local Notation mixed_ty := (mixed_ty cell same). Local Notation mixed_tm := (mixed_tm cell same). Local Notation mixed_ctx := (mixed_ctx cell same). Local Notation mixed_sub := (mixed_sub cell same).

(* D brings in no variables. *)
Lemma reorder_vars q (r : Sub K) : incl (sub_vars (reorder q r)) (sub_vars r).
Proof.
  assert (at_ : forall (s : Sub K) i, i < sub_len s -> incl (tm_vars (sub_lookup s i)) (sub_vars s)).
  { induction s as [|s IH t]; cbn [sub_len sub_lookup sub_vars]; [lia|]. intros i below. destruct (Nat.eqb_spec i (sub_len s)); [apply incl_appr, incl_refl|apply incl_appl, IH; lia]. }
  unfold reorder. assert (all : forall n, n <= sub_len r -> incl (sub_vars (reorder_upto q r n)) (sub_vars r)); [|now apply all].
  induction n as [|n IH]; intros le; cbn [reorder_upto sub_vars]; [apply incl_nil_l|]. apply incl_app; [apply IH; lia|]. destruct (Nat.ltb_spec (q n) (sub_len r)); apply at_; lia.
Qed.
Lemma dual_vars : (forall t, incl (tm_vars (D_tm t)) (tm_vars t)) /\ (forall s, incl (sub_vars (D_sub s)) (sub_vars s)).
Proof.
  destruct (syntax_ind K (fun _ => True) (fun t => incl (tm_vars (D_tm t)) (tm_vars t)) (fun s => incl (sub_vars (D_sub s)) (sub_vars s))) as [_ all];
    try exact all; auto; intros.
  - apply incl_refl.
  - change (incl (sub_vars (reorder (pcq (plain_ctx D)) (D_sub s))) (sub_vars s)). eapply incl_tran; [apply reorder_vars|assumption].
  - rewrite step_former. unfold put_tm. destruct (dual_image cell T name_of terms k ix (D_data ix)) as [[n t]|]; [|apply incl_nil_l].
    destruct (Nat.eqb (sub_len (D_sub s)) n && tm_in n t) eqn:e; [|apply incl_nil_l].
    apply andb_true_iff in e as [e f]. apply Nat.eqb_eq in e as <-. eapply incl_tran; [exact (proj1 subst_vars t _ f)|assumption].
  - apply incl_refl.
  - rewrite step_snoc. cbn [sub_vars]. apply incl_app; [now apply incl_appl|now apply incl_appr].
Qed.
(* Typed terms are not the failure value of [coherence]. *)
Lemma typed_fine G t A : ok_tm G t A -> fine t.
Proof. intros d. destruct d as [| G D A t u s ps pc pt side_ wd ty args|]; try exact I. destruct D; [|exact I]. destruct sides as [e _]. rewrite e in ps. discriminate ps. Qed.
Lemma typed_all_fine G s D : ok_sub G s D -> all_fine fine s.
Proof. revert D. induction s as [|s IH t]; intros D d; inversion d; subst; [exact I|]. split; [eauto|now apply (typed_fine G t (subst_ty A s))]. Qed.
Lemma dual_ty_vars A : incl (ty_vars (D_ty A)) (ty_vars A).
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; [apply incl_refl|..].
  - rewrite step_arr. pose proof (proj1 dual_vars t). pose proof (proj1 dual_vars u). intros x. destruct (back _); cbn [ty_vars]; rewrite !in_app_iff; intuition.
  - rewrite step_gap. pose proof (proj1 dual_vars t). pose proof (proj1 dual_vars u). intros x. destruct (back _); cbn [ty_vars]; rewrite !in_app_iff; intuition.
  - rewrite step_eqv. pose proof (proj1 dual_vars t). pose proof (proj1 dual_vars u). intros x. destruct (back _); cbn [ty_vars]; rewrite !in_app_iff; intuition.
Qed.
Hypothesis solid_terms : forall k ix0 ix n t, terms k ix0 ix = Some (n, t) -> is_var t = false.
(* Duality is taken over contexts with every gap the first or the last (ContractDual.v,
   dual_sphere): at the strict test, or where sources have one input *)
Lemma low_entries (D : Ctx K) : low_ctx D = true -> forall c, low_gaps (entry D c) = true.
Proof. intros h c. unfold entry. destruct (lookup D c) eqn:e; [exact (low_lookup D c _ h e)|reflexivity]. Qed.
Lemma ctx_low (narrow : forall t, width K T t <= 1) D : ok_ctx D -> low_ctx D = true.
Proof. induction 1 as [|G A wG IH dA]; cbn [low_ctx]; [reflexivity|]. now rewrite IH, (typed_low T narrow G A dA). Qed.
(* over contexts with every gap the first or the last (ContractDual.v, dual_sphere) *)
Theorem contraction_dual chosen D G k l : low_at chosen D -> contraction cell chosen D = Some (G, k, l) -> all_fine fine k ->
  contraction cell chosen (D_ctx D) = Some (D_ctx G, D_sub k, l).
Proof.
  unfold low_at. apply (contraction_commutes cell dual (proj1 dual_vars) dual_ty_vars (dual_solid cell T name_of terms solid_terms) fine fine_before (fun B => low_gaps B = true)).
  - intros B s h. now rewrite low_subst.
  - intros B a b h. exact h.
  - intros B u low. apply dual_refl; auto.
Qed.

(* The entries that are left, in the order of the dual context *)
Lemma turned_order (G : Ctx K) ys xs : inhabited (Pasting.pasting (plain_ctx G)) -> NoDup xs -> length xs = len G -> incl ys xs ->
  let xs' := map (fun j => nth (pcq (plain_ctx G) j) xs 0) (seq 0 (length xs)) in
  reorder (pcq (plain_ctx G)) (arguments (map (var (K := K)) xs)) = arguments (map var xs') /\ length xs' = length xs /\ incl xs xs' /\ NoDup xs' /\
  compose (reordering (arguments (map (var (K := K)) ys)) (arguments (map var xs))) (turned G) = reordering (arguments (map var ys)) (arguments (map var xs')).
Proof.
  intros p nd L inc xs'. set (pi := pcq (plain_ctx G)) in *. set (sg := pcq (pcd (plain_ctx G))).
  assert (LG : Old.len (plain_ctx G) = length xs) by (now rewrite plain_len).
  assert (small : forall i, i < length xs -> pi i < length xs) by (intros i lt; rewrite <- LG in *; now apply PasteDual.pcq_range).
  assert (small' : forall i, i < length xs -> sg i < length xs) by (intros i lt; rewrite <- LG in *; now apply GrayDual.sg_range).
  assert (there : forall i, i < length xs -> pi (sg i) = i) by (intros i lt; rewrite <- LG in *; now apply GrayDual.pi_sg).
  assert (l' : length xs' = length xs) by (unfold xs'; now rewrite length_map, length_seq).
  assert (at_ : forall i, i < length xs -> nth i xs' 0 = nth (pi i) xs 0).
  { intros i lt. unfold xs'. rewrite (nth_indep _ 0 ((fun j => nth (pi j) xs 0) 0)) by (now rewrite length_map, length_seq). rewrite (map_nth (fun j => nth (pi j) xs 0)). now rewrite seq_nth. }
  assert (inc' : incl xs xs').
  { intros x here. destruct (In_nth _ _ 0 here) as [i [lt e]]. rewrite <- e, <- (there i lt), <- at_ by auto. apply nth_In. rewrite l'. auto. }
  assert (nd' : NoDup xs') by (apply (NoDup_incl_NoDup nd); [lia|exact inc']).
  split; [unfold xs'; rewrite map_map; now apply reorder_arguments|]. split; [exact l'|]. split; [exact inc'|]. split; [exact nd'|].
  rewrite !reordering_vars, compose_arguments, map_map. f_equal. apply map_ext_in. intros y here. cbn [subst_tm]. rewrite (turned_names G p). f_equal. fold sg.
  destruct (In_nth _ _ 0 (inc y here)) as [i [lt e]]. assert (v : nth (sg i) xs' 0 = y) by (rewrite at_, there by auto; exact e).
  transitivity (sg i); [f_equal; rewrite <- e; now apply index_nth|]. rewrite <- v. symmetry. apply index_nth; [exact nd'|]. rewrite l'. auto.
Qed.

(* What is left after the contraction stays accepted. *)
Lemma accepted G A : deep_ctx G = true -> good_ty cell T A -> globular_accept G A = true -> globular_accept (dual_ctx G) (subst_ty (D_ty A) (turned G)) = true.
Proof.
  intros dG gA h. rewrite globular_spec in h |- *. apply andb_true_iff in h as [_ h]. apply andb_true_iff in h as [ps h]. pose proof (pasting_of G dG ps) as p.
  rewrite !andb_true_iff. split; [apply up_pure|]. split.
  { unfold is_pasting, dual_ctx. rewrite (proj1 (proj2 (proj2 plain_up))). apply PastingCheck.check_pasting_complete, PasteDual.pcd_pasting. }
  assert (lA' : last_gaps A = true) by (unfold side in h; apply andb_true_iff in h as [l _]; exact l).
  pose proof (proj1 (reads_dual cell T facts name_of name_of_cell terms) A gA lA' _ _ (turned_names G p) (GrayDual.sg_inj _)) as rel.
  unfold side in *. apply andb_true_iff in h as [lA h]. rewrite last_subst, dual_last, lA. cbn [andb]. unfold side_cells in *. rewrite (proj1 (proj2 (proj2 read_plain)) G dG) in h. rewrite dual_reading_ctx.
  destruct A as [|B t u [|g]|B t u]; try discriminate; try (cbn in lA; discriminate).
  - rewrite step_arr in *. destruct (back (dim B)); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_side_raw.
  - destruct B as [|C a b [|g]|C a b]; try (cbn in lA; discriminate).
    + rewrite !step_eqv in *. destruct (back (dim (@star K))); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_coherence_raw.
    + rewrite !step_eqv, ?step_arr in *. destruct (back (dim (arr C a b))), (back (dim C)); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_coherence_raw.
    + rewrite !step_eqv in *. destruct (back (dim (eqv C a b))), (back (dim C)); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_coherence_raw.
Qed.

(* D of variables and coherences is made of variables and coherences. *)
Lemma mixed_generic A : proper A = true -> mixed_ty (D_ty (generic A)) = true.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; try discriminate; intros h; [reflexivity|..].
  - destruct (sphere_arr B t u) as [_ [-> _]]. rewrite step_arr, !D_var. destruct (back _); cbn; now rewrite IH by (now apply proper_arrows).
  - destruct (sphere_eqv B t u) as [_ [-> _]]. rewrite step_eqv, !D_var. destruct (back _); cbn; now rewrite IH.
Qed.
Lemma mixed_reorder q (s : Sub K) : mixed_sub s = true -> mixed_sub (reorder q s) = true.
Proof.
  intros h. unfold reorder. generalize (sub_len s) as n. induction n as [|n IH]; [reflexivity|]. cbn [reorder_upto]. rewrite mixed_snoc, IH. cbn [andb].
  destruct (Nat.ltb _ _); now apply (mixed_at cell same).
Qed.
Definition args_mixed (A : Ty K) := mixed_ty (D_ty A) = true.
Lemma mixed_dual : (forall A, good_ty cell T A -> mixed_ty (D_ty A) = true) /\ (forall t, good_tm cell T t -> mixed_tm (D_tm t) = true) /\ (forall s, good_sub cell T s -> mixed_sub (D_sub s) = true).
Proof.
  apply syntax_ind.
  - reflexivity.
  - intros A IA t It u Iu [|g] [a [b c]]; [rewrite step_arr|rewrite step_gap]; destruct (back _); cbn [Contract.mixed_ty]; now rewrite IA, It, Iu.
  - intros A IA t It u Iu [a [b c]]. rewrite step_eqv. destruct (back _); cbn [Contract.mixed_ty]; now rewrite IA, It, Iu.
  - reflexivity.
  - intros D A s Is [_ [_ [_ [_ [_ g]]]]]. change (mixed_sub (reorder (pcq (plain_ctx D)) (D_sub s)) = true). apply mixed_reorder. auto.
  - intros k ix s Is good. destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try (now destruct good).
    destruct good as [-> [-> [-> [-> [pA [[row pf] [dc [gA0 [L gq]]]]]]]]]. specialize (Is gq). change (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) with (index D A G0 A0 keep) in *. set (ix := index D A G0 A0 keep) in *.
    destruct (refl_shape cell T ix) eqn:e1; [|destruct (arrow_shape cell T ix) eqn:e2].
    + destruct (refl_shape_spec cell T ix e1) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : proper H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1 |- *. rewrite eD in L. rewrite (refl_image cell T name_of name_of_cell terms H ls' _ s (proper_low H pH) e1 g L).
      apply (proj1 (proj2 (mixed_subst cell same))); [|exact Is]. apply (mixed_refl cell same name_refl); [|reflexivity]. rewrite <- g. now apply mixed_generic.
    + destruct (arrow_shape_spec cell T ix e2) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : all_arrows H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1, e2 |- *. rewrite eD in L. rewrite (arrow_image cell T name_of name_of_cell terms H _ ls' _ s (last_low _ (all_last H pH)) e1 e2 g L).
      apply (proj1 (proj2 (mixed_subst cell same))); [|exact Is]. assert (mH : mixed_ty (D_ty H) = true) by (rewrite <- g; now apply mixed_generic, proper_arrows).
      unfold turned_arrow. destruct (back _); unfold Contract.arrow_of, coh_; apply (mixed_coherence cell same name_refl); rewrite !mixed_snoc, (mixed_boundary cell same) by exact mH; reflexivity.
    + pose proof (general_image cell T name_of name_of_cell terms _ _ _ _ _ _ e1 e2 L) as im. fold ix in im. rewrite im. cbn. unfold is_plain. now rewrite name_refl.
  - reflexivity.
  - intros s Is t It [a b]. rewrite step_snoc, mixed_snoc. now rewrite Is, It.
Qed.

(* The renaming from the dual pasting context *)
Lemma dual_ctx_ok G : inhabited (Pasting.pasting (plain_ctx G)) -> ok_ctx (dual_ctx G).
Proof. intros p. destruct sides as [s1 [s2 s3]]. unfold dual_ctx. apply (up_ok_ctx T s1 s3). apply DerivedWithBase.pasting_wf; [intros []|intros []|]. apply PasteDual.pcd_pasting. Qed.
Lemma turned_ok G : is_pasting G = true -> ok_ctx G -> pure_ctx G = true -> ok_ctx (D_ctx G) -> ok_sub (dual_ctx G) (turned G) (D_ctx G).
Proof.
  intros ps wG pu wD. pose proof (deep_ok_ctx T G wG pu) as dG. destruct sides as [s1 [s2 s3]]. pose proof (pasting_of G dG ps) as p. pose proof (proj1 (proj2 (proj2 (dual_deep (dual_image cell T name_of terms)))) G dG) as e. change (map_ctx (dual_map (dual_image cell T name_of terms)) G) with (D_ctx G) in e.
  assert (pG : pure_ctx (D_ctx G) = true) by (rewrite e; apply up_pure). pose proof (plain_ok_ctx T s1 s3 _ wD pG) as w. rewrite e, (proj1 (proj2 (proj2 plain_up))) in w.
  rewrite e, turned_up. unfold dual_ctx. apply (up_ok_sub T s1 s3); [|now apply dual_ctx_ok].
  assert (pg : Pasting.pasting (plain_ctx G)) by (apply PastingCheck.check_pasting_sound in ps; [exact ps|intros []]).
  apply PasteDual.pasting_turn; [intros []|intros []|exact pg|apply (plain_ok_ctx T s1 s3 _ wG pu)|exact w].
Qed.


Lemma map_lookup_all G i : lookup (D_ctx G) i = option_map (map_ty dual) (lookup G i).
Proof. induction G as [|G IH B]; [reflexivity|]. rewrite step_ctx. cbn [lookup]. rewrite map_len. now destruct (Nat.eqb i (len G)). Qed.

(* The row of the dual index *)
Lemma dual_row D A G0 A0 keep r (w0 : ok_ctx G0) (w0' : ok_ctx (D_ctx G0)) (goodA0 : good_ty cell T A0) (kfine : forall G k l, contraction cell Contract.all D = Some (G, k, l) -> all_fine fine k) (wD : ok_ctx D) (lD : low_ctx D = true) (wD' : ok_ctx (D_ctx D)) (mD' : mixed_ctx (D_ctx D) = true) (goodA : good_ty cell T A) (goodIn : ty_in (len D) (D_ty A) = true) :
  coh_rows cell same plain_name (index D A G0 A0 keep) = Some r ->
  exists k, premises r = [is_sub G0 k D] /\ arity r = D /\ result r = A /\
  coh_rows cell same plain_name (index (D_ctx D) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)) =
    Some {| premises := [is_sub (dual_ctx G0) (compose (D_sub k) (turned G0)) (D_ctx D)]; arity := D_ctx D; result := D_ty A |}.
Proof.
  intros found. pose proof (plain_facts_of cell T _ _ _ _ _ _ found) as pf. destruct pf as [(G & k & l & ys & c & el & nd & below & xs & ek & l1 & l2 & inc & eA & er & e0) [m1 [m2 m3]] [a1 [a2 a3]]].
  pose proof (deep_ok_ctx T G0 w0 a1) as d0. pose proof (pasting_of G0 d0 a2) as p.
  assert (ndx : NoDup xs) by (apply (NoDup_incl_NoDup nd); [lia|exact inc]).
  assert (back_ : incl xs ys) by (apply NoDup_length_incl; [exact nd|lia|exact inc]).
  destruct (turned_order G0 ys xs p ndx l2 inc) as [ro [lx' [inc' [nd' whole]]]]. cbn zeta in ro. set (xs' := map (fun j => nth (pcq (plain_ctx G0) j) xs 0) (seq 0 (length xs))) in *.
  exists (compose k (reordering l keep)). subst r. do 3 (split; [reflexivity|]).
  assert (acc : globular_accept (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) = true) by (apply accepted; [exact d0|exact goodA0|]; rewrite globular_spec; now rewrite a1, a2, a3).
  pose proof (ctx_scope K T _ wD) as iD. pose proof (ctx_scope K T _ wD') as iD'. destruct (contraction_scope cell D iD _ G k l c) as [Lk sk].
  assert (Ll : sub_len l = length ys) by (now rewrite el, arguments_length, length_map).
  assert (Lr : forall s, sub_len (reordering l s) = sub_len l) by (intros s; unfold reordering; now rewrite arguments_length, length_map, el, vars_arguments, arguments_length, length_map).
  assert (whole' : compose (reordering l keep) (turned G0) = reordering l (arguments (map var xs'))) by (now rewrite el, ek).
  assert (fixed_ : D_sub (reordering l keep) = reordering l keep) by (rewrite el, ek, !reordering_vars, map_arguments, map_map; reflexivity).
  (* what is left of the dual context, listed as xs', is the dual pasting context *)
  assert (laid : laid_out (D_ctx D) (D_sub k) l (arguments (map var xs')) xs' = dual_ctx G0).
  { assert (Lp : len (dual_ctx G0) = length xs) by (unfold dual_ctx; now rewrite up_len, (PasteDual.pcd_len _ p), plain_len).
    apply ctx_ext; [unfold laid_out; now rewrite context_len, length_map, lx'|]. unfold laid_out at 1. rewrite context_len, length_map, lx'. intros j lt.
    unfold laid_out. rewrite context_nth by (now rewrite length_map, lx'). set (B x := subst_ty (subst_ty (entry (D_ctx D) x) (D_sub k)) (reordering l (arguments (map var xs')))).
    rewrite (nth_indep _ star (B 0)), (map_nth B) by (now rewrite length_map, lx').
    assert (LG : Old.len (plain_ctx G0) = length xs) by (now rewrite plain_len).
    assert (lp : pcq (plain_ctx G0) j < length xs) by (rewrite <- LG in *; now apply PasteDual.pcq_range).
    assert (ex : nth j xs' 0 = nth (pcq (plain_ctx G0) j) xs 0).
    { unfold xs'. rewrite (nth_indep _ 0 ((fun j => nth (pcq (plain_ctx G0) j) xs 0) 0)) by (now rewrite length_map, length_seq). rewrite (map_nth (fun j => nth (pcq (plain_ctx G0) j) xs 0)). now rewrite seq_nth. }
    rewrite ex. set (x := nth (pcq (plain_ctx G0) j) xs 0). assert (hx : In x ys) by (apply back_, nth_In, lp). pose proof (proj1 (Forall_forall _ _) below x hx) as bx. cbn beta in bx.
    assert (at0 : lookup G0 (pcq (plain_ctx G0) j) = Some (subst_ty (subst_ty (entry D x) k) (reordering l keep))).
    { rewrite e0 at 1. unfold laid_out. rewrite context_nth by (now rewrite length_map). f_equal. set (B0 y := subst_ty (subst_ty (entry D y) k) (reordering l keep)). rewrite (nth_indep _ star (B0 0)), (map_nth B0) by (now rewrite length_map). reflexivity. }
    pose proof (var_subst K T (D_ctx G0) (dual_ctx G0) (turned G0) (turned_ok G0 a2 w0 a1 w0') (ctx_scope K T _ w0') _ _ (map_lookup dual _ _ _ at0)) as v.
    rewrite (turned_names G0 p), GrayDual.sg_pi in v by (auto; now rewrite LG). assert (at_ : lookup (dual_ctx G0) j = Some (subst_ty (D_ty (subst_ty (subst_ty (entry D x) k) (reordering l keep))) (turned G0))) by (now inversion v). rewrite at_. f_equal. unfold B. rewrite <- whole'.
    assert (en : entry (D_ctx D) x = D_ty (entry D x)) by (unfold entry; rewrite map_lookup_all; now destruct (lookup D x)).
    rewrite en, !map_subst, fixed_. symmetry. apply assoc. rewrite Lr.
    rewrite <- map_subst. apply vars_below. apply Forall_forall. intros z hz. apply dual_ty_vars in hz.
    assert (sx : ty_in (sub_len l) (subst_ty (entry D x) k) = true) by (apply subst_in; [rewrite Lk; unfold entry; destruct (lookup D x) as [C|] eqn:e1; [exact (lookup_scope D x C iD e1)|reflexivity]|exact sk]).
    apply (proj1 vars_below) in sx. rewrite Forall_forall in sx. now apply sx. }
  assert (inx' : incl xs' ys) by (intros z hz; apply back_; refine (NoDup_length_incl ndx _ inc' z hz); lia).
  assert (full : full_contraction cell (D_ctx D) = Some (dual_ctx G0, compose (D_sub k) (reordering l (arguments (map var xs'))), arguments (map var xs'))).
  { pose proof (arranged_found cell (D_ctx D) iD' (D_ctx G) (D_sub k) l ys xs' (contraction_dual _ _ _ _ _ (low_ctx_at _ D lD) c (kfine _ _ _ c)) el nd' inx' ltac:(lia)) as h. cbv zeta in h. rewrite laid in h.
    rewrite globular_spec in acc. rewrite !andb_true_iff in acc. now apply h. }
  assert (same_k : compose (D_sub (compose k (reordering l keep))) (turned G0) = compose (D_sub k) (reordering l (arguments (map var xs')))).
  { rewrite map_compose, fixed_, <- whole'. apply assoc. rewrite Lr. apply vars_below. apply Forall_forall. intros z hz. apply (proj2 dual_vars) in hz. apply (proj2 (proj2 vars_below)) in sk. rewrite Forall_forall in sk. now apply sk. }
  assert (h3 : subst_ty (D_ty A) (compose (D_sub k) (reordering l (arguments (map var xs')))) = subst_ty (D_ty A0) (turned G0)).
  { rewrite <- same_k, eA, map_subst. symmetry. apply assoc. now rewrite map_sub_len, compose_len, Lk. }
  assert (h4 : mixed_ctx (dual_ctx G0) = true).
  { assert (dd : deep_ctx (dual_ctx G0) = true) by apply up_deep. revert dd. clear -name_refl. induction (dual_ctx G0) as [|G IH B]; [reflexivity|]. cbn [deep_ctx Contract.mixed_ctx]. intros h. apply andb_true_iff in h as [a b]. rewrite IH by exact a. now apply (mixed_deep cell T). }
  rewrite same_k, ek, ro. unfold index, coh_rows. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite full, acc, h3, h4, mD', (proj1 mixed_dual A goodA).
  destruct (eqb_refl K same name_refl) as (q1 & _ & q2 & q3 & _). now rewrite q1, q2, q3.
Qed.

Lemma fine_part (r s : Sub K) : all_fine fine (compose r s) -> all_fine fine r.
Proof. apply all_fine_before. exact fine_before. Qed.
Lemma accepted_index D A G0 A0 keep r : coh_rows cell same plain_name (index D A G0 A0 keep) = Some r -> pure_ctx G0 = true /\ is_pasting G0 = true.
Proof. intros found. destruct (plain_facts_of cell T _ _ _ _ _ _ found) as [_ _ [a [b _]]]. now split. Qed.
Lemma mixed_index D A G0 A0 keep r : coh_rows cell same plain_name (index D A G0 A0 keep) = Some r -> mixed_ty A = true.
Proof. intros found. now destruct (plain_facts_of cell T _ _ _ _ _ _ found) as [_ [_ [_ a]] _]. Qed.
(* From the premises, and the mapped premises, the dual row's own premise. The
   table's plain rows are read back as the globular ones at a lax or strict test
   of coherence heads ([reads], as in Core/ContractDualSide.v), and the globular
   rows are rows of the table at the deep indices ([writes], as `kernel_globular`
   gives) and at the indices [wide] names, which D keeps ([wide_dual]). *)
Section Wide.
Context (strict : bool).
Hypothesis reads : forall ix r, negb strict || wm_data cell same strict ix = true -> term_rows K T (cell plain_name) ix = Some r -> ok_all K T (given r) -> coh_rows cell same plain_name ix = Some r.
Hypothesis writes : forall c ix r, coh_rows cell same c ix = Some r -> deep_index cell same c ix = true -> term_rows K T (cell c) ix = Some r.
Context (wide : Data K -> bool).
Hypothesis writes_wide : forall ix r, coh_rows cell same plain_name ix = Some r -> wide ix = true -> term_rows K T (cell plain_name) ix = Some r.
Hypothesis wide_dual : forall ix r, coh_rows cell same plain_name ix = Some r -> wide ix = true -> wide (general_dual ix (D_data ix)) = true.
Lemma mixed_dual_ctx_w G : ok_ctx G -> wm_ctx cell same strict G = true -> mixed_ctx (D_ctx G) = true.
Proof.
  induction G as [|G IH A]; intros d h; [reflexivity|]. inversion d; subst. cbn [wm_ctx] in h. apply andb_true_iff in h as [h1 h2]. rewrite step_ctx. cbn [Contract.mixed_ctx]. rewrite IH by assumption. cbn [andb].
  apply mixed_dual. eapply (typed_wm_ty cell T name_refl sides terms strict reads); eassumption.
Qed.
Theorem plain_image_w ix r : strict = true \/ (forall t, width K T t <= 1) -> term_rows K T (cell plain_name) ix = Some r -> negb strict || wm_data cell same strict ix = true -> wide ix = true -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell plain_name) ix (D_data ix) = Some (len (arity r), plain_dual cell T ix (D_data ix))) * ok_tm (D_ctx (arity r)) (plain_dual cell T ix (D_data ix)) (D_ty (result r)).
Proof.
  intros low typed hd wi all all'. pose proof (reads _ _ hd typed all) as found.
  assert (shape : exists D A G0 A0 keep, ix = index D A G0 A0 keep) by (destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate found; repeat eexists).
  assert (wA : ok_ctx (arity r)) by (inversion all as [|? ? one _]; subst; now inversion one).
  assert (good : good_tm cell T (former (cell plain_name) ix (ids (len (arity r))))).
  { refine (typed_wm_tm cell T name_refl sides terms strict reads (arity r) _ (result r) _ _).
    - rewrite <- (proj1 (subst_ids (len (arity r))) (result r)). apply (ok_former K T _ _ _ _ _ typed all). now apply (ids_into K T).
    - change (is_plain cell same (cell plain_name) && (wm_sub cell same strict (ids (len (arity r))) && (negb strict || wm_data cell same strict ix)) = true). unfold is_plain. now rewrite name_refl, wm_ids, hd. }
  assert (get : {D & {A & {G0 & {A0 & {keep | ix = index D A G0 A0 keep}}}}}).
  { destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try (exfalso; destruct shape as (? & ? & ? & ? & ? & e); discriminate e).
    exists D, A, G0, A0, keep. destruct shape as (? & ? & ? & ? & ? & e). unfold index in *. injection e as -> -> -> -> -> -> -> ->. reflexivity. }
  destruct get as [D [A [G0 [A0 [keep e0]]]]]. clear shape.
  assert (goodA0 : good_ty cell T A0 /\ proper A = true) by (rewrite e0 in good; destruct good as [_ [_ [_ [_ [pA [_ [_ [gA0 _]]]]]]]]; now split). destruct goodA0 as [goodA0 pA].
  assert (ar : arity r = D /\ result r = A /\ (exists k, premises r = [is_sub G0 k D]) /\ forall G k l, contraction cell Contract.all D = Some (G, k, l) -> exists k2, premises r = [is_sub G0 (compose k k2) D]).
  { pose proof found as found'. rewrite e0 in found'. destruct (plain_facts_of cell T _ _ _ _ _ _ found') as [(G & k & l & ys & c & el & nd & below & xs & ek & l1 & l2 & inc & eA & er & _) _ _].
    rewrite er. repeat split; [eexists; reflexivity|]. intros G' k' l' c'. rewrite c in c'. injection c' as <- <- <-. eexists. reflexivity. }
  destruct ar as [ar [re [pr pr']]].
  assert (pk : {k | premises r = [is_sub G0 k D]}).
  { destruct (premises r) as [|[| | |G1 k E] [|]]; try (exfalso; destruct pr as [? e]; discriminate e). exists k. destruct pr as [? e]. now injection e as -> _ ->. }
  destruct pk as [k0 ep]. clear pr.
  assert (im : dual_image cell T name_of terms (cell plain_name) ix (D_data ix) = Some (len (arity r), plain_dual cell T ix (D_data ix))).
  { unfold dual_image. rewrite name_of_cell, ar, e0. change (arity_of (D_data (index D A G0 A0 keep))) with (D_ctx D). now rewrite map_len. }
  split; [exact im|]. clear im. rewrite ar, re in *.
  assert (parts_ : ok_ctx (D_ctx D) * ok_ty (D_ctx D) (D_ty A) * ok_ty D A).
  { unfold given in all, all'. cbn [map map_premise] in all'. rewrite ar, re in all, all'. inversion all' as [|? ? one' _]; subst. inversion one'; subst. inversion all as [|? ? one _]; subst. inversion one; subst. repeat split; assumption. }
  destruct parts_ as [[wD' tA'] tA].
  destruct (refl_shape cell T ix) eqn:e1; [|destruct (arrow_shape cell T ix) eqn:e2].
  - unfold plain_dual. rewrite e1.
    assert (get : {H | D = extend (poles H) H /\ A = eqv H (var (len (poles H))) (var (len (poles H)))}).
    { destruct D as [|P H]; [exfalso|exists H]; destruct (refl_shape_spec cell T ix e1) as [H' [ls' [rest [e [g f]]]]]; rewrite e0 in e; unfold index in e; injection e; try discriminate. intros _ -> _ -> ->. now split. }
    destruct get as [H [eD eA]]. rewrite e0, eD. unfold index.
    change (ok_tm (D_ctx (extend (poles H) H)) (refl_ (D_ty H) (var (len (D_ctx (poles H))))) (D_ty A)). rewrite eD in wD', tA'. rewrite eA in *. rewrite map_len.
    set (v := var (len (poles H))) in *. assert (e3 : D_ty (eqv H v v) = eqv (D_ty H) v v) by (rewrite step_eqv; now destruct (back _)). rewrite e3 in *. inversion tA'; subst.
    pose proof (proj2 (proper_dual cell T name_of terms H) pA) as pH. apply (refl_typed cell T); try (apply last_low; rewrite dual_last; exact (proper_last _ pA)); [apply (shape_refl cell T facts)|..]; easy.
  - unfold plain_dual. rewrite e1, e2.
    assert (get : {H | let n := len (poles H) in D = extend (extend (extend (poles H) H) H) (eqv H (var n) (var (S n))) /\ A = arr H (var n) (var (S n))}).
    { destruct D as [|[|[|P H] H1] C]; [exfalso..|exists H]; destruct (arrow_shape_spec cell T ix e2) as [H' [ls' [rest [e [g f]]]]]; rewrite e0 in e; unfold index in e; injection e; try discriminate. intros _ -> _ -> -> -> ->. now split. }
    destruct get as [H [eD eA]]. rewrite e0, eD. unfold index. cbn zeta in eD, eA. set (n := len (poles H)) in *.
    set (C := eqv H (var n) (var (S n))) in *.
    change (ok_tm (D_ctx (extend (extend (extend (poles H) H) H) C)) (turned_arrow cell (D_ty H) (var (len (D_ctx (poles H)))) (var (S (len (D_ctx (poles H))))) (var (S (S (len (D_ctx (poles H))))))) (D_ty A)).
    rewrite eD in wD', tA'. rewrite eA in *. rewrite map_len. fold n. unfold turned_arrow. rewrite (dim_D cell T name_of terms).
    assert (pH : all_arrows (D_ty H) = true) by (apply (proper_dual cell T name_of terms H); exact pA).
    assert (tc : ok_tm (D_ctx (extend (extend (extend (poles H) H) H) C)) (var (S (S n))) (D_ty C)).
    { constructor. apply map_lookup. cbn [lookup len]. fold n. now rewrite Nat.eqb_refl. }
    unfold C in tc at 2. rewrite step_eqv, !D_var in tc. rewrite step_arr, !D_var in *.
    destruct (back (dim H)); inversion tA'; subst; apply (arrow_ok cell T writes name_refl); auto; now apply (shape_refl cell T facts), proper_arrows.
  - assert (kin : ok_ctx G0 * ok_sub G0 k0 D * ok_ctx (D_ctx G0) * ok_sub (D_ctx G0) (D_sub k0) (D_ctx D)).
    { unfold given in all, all'. rewrite ep, ar, re in all, all'. cbn [map map_premise] in all'. inversion all as [|? ? _ two]; subst. inversion two as [|? ? one _]; subst. inversion one; subst. inversion all' as [|? ? _ two']; subst. inversion two' as [|? ? one' _]; subst. inversion one'; subst. repeat split; assumption. }
    destruct kin as [[[w0 dk] w0'] dk']. pose proof found as found'. rewrite e0 in found'.
    assert (kf : forall G k l, contraction cell Contract.all D = Some (G, k, l) -> all_fine fine k).
    { intros G k l c. destruct (pr' _ _ _ c) as [k2 e]. rewrite ep in e. injection e as ->. eapply fine_part, typed_all_fine. eassumption. }
    pose proof (accepted_index _ _ _ _ _ _ found') as [a1 a2].
    pose proof (ty_scope K T _ _ tA') as iA. rewrite map_len in iA. rewrite e0 in hd. destruct (wm_index cell T strict reads _ _ _ _ _ hd (proj1 (pf_mixed cell T _ _ _ _ _ _ (plain_facts_of cell T _ _ _ _ _ _ found'))) (mixed_index _ _ _ _ _ _ found')) as [wmD wmA].
    pose proof (typed_wm_ty cell T name_refl sides terms strict reads _ _ tA wmA) as gA.
    unfold plain_dual. rewrite e1, e2, e0. change (arity_of (D_data (index D A G0 A0 keep))) with (D_ctx D).
    change (general_dual (index D A G0 A0 keep) (D_data (index D A G0 A0 keep))) with (index (D_ctx D) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)).
    assert (row' : coh_rows cell same plain_name (index (D_ctx D) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)) =
      Some {| premises := [is_sub (dual_ctx G0) (compose (D_sub k0) (turned G0)) (D_ctx D)]; arity := D_ctx D; result := D_ty A |}).
    assert (lD : low_ctx D = true) by (destruct low as [es|n]; [exact (strict_low_ctx cell same strict D es wmD)|exact (ctx_low n D wA)]).
    { destruct (dual_row D A G0 A0 keep r w0 w0' goodA0 kf wA lD wD' (mixed_dual_ctx_w D wA wmD) gA iA found') as [k1 [p1 [_ [_ found2]]]]. rewrite ep in p1. now injection p1 as ->. }
    pose proof (deep_ok_ctx T G0 w0 a1) as d0.
    assert (moves : ok_sub (dual_ctx G0) (compose (D_sub k0) (turned G0)) (D_ctx D)).
    { apply (sub_subst K T (D_ctx G0)); [now apply turned_ok|now apply (ctx_scope K T)|assumption|now apply (ctx_scope K T)]. }
    rewrite e0 in wi. eapply (by_row T); [exact (writes_wide _ _ row' (wide_dual _ _ found' wi))|exact tA'|exact wD'| |now apply (ids_into K T)|apply subst_ids].
    repeat constructor; [apply dual_ctx_ok; now apply pasting_of|exact moves].
Qed.
End Wide.
(* At a table whose rows are the globular ones *)
Theorem plain_image (narrow : forall t, width K T t <= 1) ix r : coh_rows cell same plain_name ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell plain_name) ix (D_data ix) = Some (len (arity r), plain_dual cell T ix (D_data ix))) * ok_tm (D_ctx (arity r)) (plain_dual cell T ix (D_data ix)) (D_ty (result r)).
Proof.
  intros found. apply (plain_image_w false (reads_rows cell T rows) (has_rows cell T rows) (fun _ => true)); first [exact (or_intror narrow) | intros ? ? e _; now rewrite rows | now rewrite rows | reflexivity].
Qed.
End Row.
