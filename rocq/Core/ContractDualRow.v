(* The first form of the coherence rule for ≡ under the duality D: the row of
   the dual index is there, and the dual coherence has the dual type. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax TypingWith Pasting PastingCheck GraySupport Duality PasteDual GrayDual GrayDualRaw DualShapes Pure.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.CellsNatural Core.DualCoh Core.Contract Core.ContractInduction Core.ContractInverse Core.ContractNatural Core.ContractDual Core.ContractDualSide.
Import ListNotations.
Module W := CaTTExp.TypingWith.
Local Notation theory := CaTTExp.Pure.pure.
Local Notation gray := GraySupport.gray_side.

(* The variables of substitutions and of a contraction, for any table *)
Section Variables.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Lemma index_nth xs i : NoDup xs -> i < length xs -> index_in (nth i xs 0) xs = i.
Proof.
  revert i. induction xs as [|x xs IH]; cbn [length]; [lia|]. intros i nd below. inversion nd; subst. destruct i as [|i]; cbn [nth index_in]; [now rewrite Nat.eqb_refl|].
  destruct (Nat.eqb_spec x (nth i xs 0)) as [e|_]; [|f_equal; apply IH; [assumption|lia]]. exfalso. apply H1. rewrite e. apply nth_In. lia.
Qed.
Lemma reordering_vars ys xs : reordering (arguments (map (var (K := K)) ys)) (arguments (map var xs)) = arguments (map (fun y => var (index_in y xs)) ys).
Proof. unfold reordering. now rewrite !vars_arguments. Qed.
Lemma compose_arguments ts (s : Sub K) : compose (arguments ts) s = arguments (map (fun t => subst_tm t s) ts).
Proof. induction ts as [|t ts IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite !arguments_snoc. cbn [compose]. now rewrite IH. Qed.
Lemma vars_below : (forall A n, ty_in n A = true <-> Forall (fun i => i < n) (@ty_vars K A)) /\ (forall t n, tm_in n t = true <-> Forall (fun i => i < n) (@tm_vars K t)) /\ (forall s n, sub_in n s = true <-> Forall (fun i => i < n) (@sub_vars K s)).
Proof.
  apply syntax_ind; intros; cbn [ty_in tm_in sub_in ty_vars tm_vars sub_vars]; rewrite ?andb_true_iff, ?Forall_app, ?H, ?H0, ?H1; try tauto; try (split; auto; fail).
  rewrite Nat.ltb_lt. split; [auto|]. intros h. now inversion h.
Qed.
Lemma vars_through : (forall A (s : Sub K) x, In x (ty_vars (subst_ty A s)) -> exists i, In i (ty_vars A) /\ In x (tm_vars (sub_lookup s i))) /\
  (forall t (s : Sub K) x, In x (tm_vars (subst_tm t s)) -> exists i, In i (tm_vars t) /\ In x (tm_vars (sub_lookup s i))) /\
  (forall r (s : Sub K) x, In x (sub_vars (compose r s)) -> exists i, In i (sub_vars r) /\ In x (tm_vars (sub_lookup s i))).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_vars tm_vars sub_vars] in *; rewrite ?in_app_iff in *;
    repeat match goal with h : _ \/ _ |- _ => destruct h end; try contradiction;
    try match goal with IH : forall s x, In x _ -> _, h : In _ _ |- _ => destruct (IH _ _ h) as [j [? ?]]; exists j; rewrite ?in_app_iff; tauto end.
  exists i. split; [now left|assumption].
Qed.
Lemma lookup_set n y u i : y < n -> sub_lookup (set_var (K := K) n y u) i = if Nat.eqb i y then u else var i.
Proof.
  intros lt. unfold set_var. induction n as [|n IH]; [lia|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. cbn [sub_lookup]. rewrite arguments_length, length_map, length_seq.
  destruct (Nat.eqb_spec i n) as [->|ne]; [reflexivity|]. destruct (Nat.eq_dec y n) as [->|ne']; [|apply IH; lia].
  destruct (Nat.eqb_spec i n) as [|_]; [contradiction|]. clear IH lt. assert (all : forall m, m <= n -> sub_lookup (arguments (map (fun i => if Nat.eqb i n then u else var i) (seq 0 m))) i = var i); [|now apply all].
  induction m as [|m IH]; intros le; [reflexivity|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. cbn [sub_lookup]. rewrite arguments_length, length_map, length_seq.
  destruct (Nat.eqb_spec i m) as [->|_]; [destruct (Nat.eqb_spec m n); [contradiction|reflexivity]|apply IH; lia].
Qed.
Lemma boundary_vars (B : Ty K) : incl (sub_vars (boundary B)) (ty_vars B).
Proof.
  induction B as [|B IH t u|B IH t u|]; try (intros x []; fail).
  - destruct (sphere_arr B t u) as [_ [_ ->]]. cbn [sub_vars ty_vars]. intros x. rewrite !in_app_iff. intros [[h|h]|h]; auto.
  - destruct (sphere_eqv B t u) as [_ [_ ->]]. cbn [sub_vars ty_vars]. intros x. rewrite !in_app_iff. intros [[h|h]|h]; auto.
Qed.
Lemma refl_vars (B : Ty K) u : incl (tm_vars (refl_ B u)) (ty_vars B ++ tm_vars u).
Proof.
  unfold Contract.refl_. cbn [refl_at]. match goal with |- context [coherence cell ?r ?D ?A ?s] => destruct (coherence_form cell r D A s) as [[? [? [? [_ ->]]]]| ->] end; cbn [tm_vars sub_vars];
    apply incl_app; [apply incl_appl, boundary_vars|apply incl_appr, incl_refl|apply incl_appl, boundary_vars|apply incl_appr, incl_refl].
Qed.
(* κ uses only the entries that are left. *)
Lemma run_vars D ls : ctx_in D = true -> forall st, run refl_ D ls = Some st -> sub_len (image st) = len D /\ incl (sub_vars (image st)) (map fst (kept st)).
Proof.
  induction D as [|D IH A]; cbn [run ctx_in]; [intros _ st [= <-]; split; [reflexivity|intros x []]|]. intros inside st h. apply andb_true_iff in inside as [iD iA].
  destruct (run refl_ D ls) as [s0|] eqn:ran; [|discriminate]. destruct (IH iD s0 eq_refl) as [L sub_]. destruct (run_names cell D ls s0 ran) as [nd below].
  assert (vT : incl (ty_vars (subst_ty A (image s0))) (map fst (kept s0))).
  { intros x here. apply sub_. destruct (proj1 vars_through _ _ _ here) as [i [i1 i2]]. pose proof (proj1 (proj1 vars_below A (len D)) iA) as b. rewrite Forall_forall in b. specialize (b i i1).
    clear -i2 b L. rewrite <- L in b. clear L. induction (image s0) as [|s IH t]; cbn [sub_len] in b; [lia|]. cbn [sub_lookup sub_vars] in *. rewrite in_app_iff. destruct (Nat.eqb_spec i (sub_len s)); [now right|left; apply IH; [exact i2|lia]]. }
  set (T0 := subst_ty A (image s0)) in *. clearbody T0.
  assert (leaves : forall T, leave s0 (len D) T = st -> sub_len (image st) = S (len D) /\ incl (sub_vars (image st)) (map fst (kept st))).
  { intros T' <-. cbn [leave image kept sub_len sub_vars tm_vars]. rewrite L. split; [reflexivity|]. rewrite map_app. apply incl_app; [now apply incl_appl|apply incl_appr, incl_refl]. }
  assert (removes : forall y u B, incl (tm_vars u) (map fst (kept s0)) -> incl (ty_vars B) (map fst (kept s0)) -> (if is_kept s0 y && negb (is_in y (tm_vars u)) then Some (remove refl_ s0 (len D) y u B) else None) = Some st ->
    sub_len (image st) = S (len D) /\ incl (sub_vars (image st)) (map fst (kept st))).
  { intros y u B vu vB. destruct (is_kept s0 y) eqn:ky; [|discriminate]. destruct (is_in y (tm_vars u)) eqn:no; [discriminate|]. intros [= <-]. cbn [remove image kept sub_len sub_vars]. rewrite compose_len, L. split; [reflexivity|].
    assert (yD : y < len D).
    { unfold is_kept in ky. apply existsb_exists in ky as [e [ine e']]. apply Nat.eqb_eq in e' as ->. rewrite Forall_forall in below. exact (below e ine). }
    assert (vu' : ~ In y (tm_vars u)) by (intros i; apply not_true_iff_false in no; apply no; unfold is_in; apply existsb_exists; exists y; split; [exact i|apply Nat.eqb_refl]).
    rewrite map_map. cbn [fst].
    assert (still : forall x, In x (map fst (kept s0)) -> x <> y -> In x (map fst (filter (fun e => negb (Nat.eqb y (fst e))) (kept s0)))).
    { intros x i ne. apply in_map_iff in i as [e [<- ine]]. apply in_map. apply filter_In. split; [exact ine|]. destruct (Nat.eqb_spec y (fst e)); [congruence|reflexivity]. }
    assert (one : forall i x, In i (map fst (kept s0)) -> In x (tm_vars (sub_lookup (set_var (len D) y u) i)) -> In x (map fst (filter (fun e => negb (Nat.eqb y (fst e))) (kept s0)))).
    { intros i x ki. rewrite lookup_set by exact yD. destruct (Nat.eqb_spec i y) as [->|ne].
      - intros ix. apply still; [now apply vu|]. intros ->. contradiction.
      - intros [<-|[]]. now apply still. }
    apply incl_app.
    - intros x here. destruct (proj2 (proj2 vars_through) _ _ _ here) as [i [i1 i2]]. apply (one i); auto.
    - intros x here. apply refl_vars in here. apply in_app_iff in here as [here|here]; [|apply still; [now apply vu|intros ->; contradiction]].
      destruct (proj1 vars_through _ _ _ here) as [i [i1 i2]]. apply (one i); auto. }
  unfold take_entry in h. cbn [len].
  destruct (label_at ls (len D)) as [[| | |[|]]|]; try discriminate; destruct T0 as [|B t u|B t u|]; try discriminate; try (injection h as h; exact (leaves _ h)); cbn [ty_vars] in vT.
  - destruct u as [y| |]; try discriminate. apply (removes _ _ _) in h; [exact h|..]; intros x i; apply vT; rewrite !in_app_iff; auto.
  - destruct t as [y| |]; try discriminate. apply (removes _ _ _) in h; [exact h|..]; intros x i; apply vT; rewrite !in_app_iff; auto.
Qed.
Lemma contraction_scope D ls G k l : ctx_in D = true -> contraction cell D ls = Some (G, k, l) -> sub_in (sub_len l) k = true.
Proof.
  intros inside c. destruct (contraction_parts cell _ _ _ _ _ c) as [st [ran [_ [-> ->]]]]. destruct (run_vars D ls inside st ran) as [L v]. destruct (run_names cell D ls st ran) as [nd below].
  rewrite arguments_length, length_map. apply (proj2 (proj2 vars_below)). apply Forall_forall. intros x here. destruct (proj2 (proj2 vars_through) _ _ _ here) as [i [i1 i2]]. apply v in i1.
  assert (iD : i < len D) by (apply in_map_iff in i1 as [e [<- ine]]; rewrite Forall_forall in below; exact (below e ine)).
  assert (at_ : sub_lookup (arguments (map (fun i => var (K := K) (place i (kept st))) (seq 0 (len D)))) i = var (place i (kept st))).
  { rewrite <- (map_map (fun i => place i (kept st)) var), lookup_arguments by (now rewrite length_map, length_seq). f_equal. rewrite (nth_indep _ 0 (place 0 (kept st))) by (now rewrite length_map, length_seq).
    rewrite (map_nth (fun i => place i (kept st))). now rewrite seq_nth. }
  rewrite at_ in i2. destruct i2 as [<-|[]]. clear -i1. induction (kept st) as [|[x A] es IH]; [destruct i1|]. cbn [place length]. destruct (Nat.eqb_spec x i) as [_|ne]; [lia|]. destruct i1 as [e|i1]; [contradiction|]. specialize (IH i1). lia.
Qed.
End Variables.

Section Row.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Context (facts : shapes_good cell T).
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (name_of_sound : forall k c, name_of k = Some c -> k = cell c).
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)) (types_ : K -> Data K -> option (nat * Ty K)).
Hypothesis type_image : forall k ix n A, types_ k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation arrow_of := (arrow_of cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation dual := (dual cell T name_of terms types_).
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
Theorem contraction_dual D ls G k l : contraction cell D ls = Some (G, k, l) -> all_fine fine k ->
  contraction cell (D_ctx D) (turn_labels back D ls) = Some (D_ctx G, D_sub k, l).
Proof.
  apply (contraction_commutes cell dual (proj1 dual_vars) fine fine_before). intros B u. apply dual_refl; auto.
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
  intros dG gA h. unfold globular_accept in *. apply andb_true_iff in h as [_ h]. apply andb_true_iff in h as [ps h]. pose proof (pasting_of G dG ps) as p.
  rewrite !andb_true_iff. split; [apply up_pure|]. split.
  { unfold is_pasting, dual_ctx. rewrite (proj1 (proj2 (proj2 plain_up))). apply PastingCheck.check_pasting_complete, PasteDual.pcd_pasting. }
  pose proof (proj1 (reads_dual cell T rows name_refl sides facts name_of name_of_cell terms types_ type_image) A gA _ _ (turned_names G p) (GrayDual.sg_inj _)) as rel.
  unfold side in *. rewrite (proj1 (proj2 (proj2 read_plain)) G dG) in h. rewrite dual_reading_ctx.
  destruct A as [|B t u|B t u|]; try discriminate.
  - rewrite step_arr in *. destruct (back (dim B)); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_side_raw.
  - destruct B as [|C a b|C a b|]; [|..|destruct gA as [[] _]].
    + cbn. unfold dual_ctx. now rewrite up_len, (PasteDual.pcd_len _ p), plain_len.
    + rewrite !step_eqv, ?step_arr in *. destruct (back (dim (arr C a b))), (back (dim C)); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_coherence_raw.
    + rewrite !step_eqv in *. destruct (back (dim (eqv C a b))), (back (dim C)); cbn [subst_ty read_ty] in *; rewrite <- h; now apply GrayDualRaw.gray_coherence_raw.
Qed.

(* D of variables and coherences is made of variables and coherences. *)
Lemma mixed_generic A : proper A = true -> mixed_ty (D_ty (generic A)) = true.
Proof.
  induction A as [|B IH t u|B IH t u|]; try discriminate; intros h; [reflexivity|..].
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
  - intros A IA t It u Iu [a [b c]]. rewrite step_arr. destruct (back _); cbn [Contract.mixed_ty]; now rewrite IA, It, Iu.
  - intros A IA t It u Iu [a [b c]]. rewrite step_eqv. destruct (back _); cbn [Contract.mixed_ty]; now rewrite IA, It, Iu.
  - intros k ix s _ [].
  - reflexivity.
  - intros D A s Is [_ [_ [_ [_ [_ g]]]]]. change (mixed_sub (reorder (pcq (plain_ctx D)) (D_sub s)) = true). apply mixed_reorder. auto.
  - intros k ix s Is good. destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try (now destruct good).
    destruct good as [-> [-> [-> [pA [[row pf] [dc [gA0 [L gq]]]]]]]]. specialize (Is gq). change (d_ctx D ls (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) with (index D ls A G0 A0 keep) in *. set (ix := index D ls A G0 A0 keep) in *.
    destruct (refl_shape cell T ix) eqn:e1; [|destruct (arrow_shape cell T ix) eqn:e2].
    + destruct (refl_shape_spec cell T ix e1) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : proper H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1 |- *. rewrite eD in L. rewrite (refl_image cell T name_of name_of_cell terms types_ type_image H ls' _ s e1 g L).
      apply (proj1 (proj2 (mixed_subst cell same))); [|exact Is]. apply (mixed_refl cell same name_refl); [|reflexivity]. rewrite <- g. now apply mixed_generic.
    + destruct (arrow_shape_spec cell T ix e2) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : all_arrows H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1, e2 |- *. rewrite eD in L. rewrite (arrow_image cell T name_of name_of_cell terms types_ type_image H _ ls' _ s e1 e2 g L).
      apply (proj1 (proj2 (mixed_subst cell same))); [|exact Is]. assert (mH : mixed_ty (D_ty H) = true) by (rewrite <- g; now apply mixed_generic, proper_arrows).
      unfold turned_arrow. destruct (back _); unfold Contract.arrow_of, coh_; apply (mixed_coherence cell same name_refl); rewrite !mixed_snoc, (mixed_boundary cell same) by exact mH; reflexivity.
    + pose proof (general_image cell T name_of name_of_cell terms types_ _ _ _ _ _ _ _ e1 e2 L) as im. fold ix in im. rewrite im. cbn. unfold is_plain. now rewrite name_refl.
  - reflexivity.
  - intros s Is t It [a b]. rewrite step_snoc, mixed_snoc. now rewrite Is, It.
Qed.
Lemma mixed_dual_ctx G : ok_ctx G -> mixed_ctx G = true -> mixed_ctx (D_ctx G) = true.
Proof.
  induction G as [|G IH A]; intros d h; [reflexivity|]. inversion d; subst. cbn [Contract.mixed_ctx] in h. apply andb_true_iff in h as [h1 h2]. rewrite step_ctx. cbn [Contract.mixed_ctx]. rewrite IH by assumption. cbn [andb].
  apply mixed_dual. eapply (typed_good_ty cell T); eassumption.
Qed.

(* The renaming from the dual pasting context *)
Lemma dual_ctx_ok G : inhabited (Pasting.pasting (plain_ctx G)) -> ok_ctx (dual_ctx G).
Proof. intros p. destruct sides as [s1 [s2 s3]]. unfold dual_ctx. apply (up_ok_ctx T s1 s2 s3). apply DerivedWithBase.pasting_wf; [intros []|intros []|]. apply PasteDual.pcd_pasting. Qed.
Lemma turned_ok G : is_pasting G = true -> ok_ctx G -> pure_ctx G = true -> ok_ctx (D_ctx G) -> ok_sub (dual_ctx G) (turned G) (D_ctx G).
Proof.
  intros ps wG pu wD. pose proof (deep_ok_ctx T G wG pu) as dG. destruct sides as [s1 [s2 s3]]. pose proof (pasting_of G dG ps) as p. pose proof (proj1 (proj2 (proj2 (dual_deep (dual_image cell T name_of terms) types_))) G dG) as e. change (map_ctx (dual_map (dual_image cell T name_of terms) types_) G) with (D_ctx G) in e.
  assert (pG : pure_ctx (D_ctx G) = true) by (rewrite e; apply up_pure). pose proof (plain_ok_ctx T s1 s2 s3 _ wD pG) as w. rewrite e, (proj1 (proj2 (proj2 plain_up))) in w.
  rewrite e, turned_up. unfold dual_ctx. apply (up_ok_sub T s1 s2 s3); [|now apply dual_ctx_ok].
  assert (pg : Pasting.pasting (plain_ctx G)) by (apply PastingCheck.check_pasting_sound in ps; [exact ps|intros []]).
  apply PasteDual.pasting_turn; [intros []|intros []|exact pg|apply (plain_ok_ctx T s1 s2 s3 _ wG pu)|exact w].
Qed.


(* The row of the dual index *)
Lemma dual_row D ls A G0 A0 keep r (w0 : ok_ctx G0) (goodA0 : good_ty cell T A0) (kfine : forall G k l, contraction cell D ls = Some (G, k, l) -> all_fine fine k) (wD : ok_ctx D) (goodA : good_ty cell T A) (goodIn : ty_in (len D) (D_ty A) = true) :
  coh_rows cell same plain_name (index D ls A G0 A0 keep) = Some r ->
  exists k, premises r = [is_sub G0 k D] /\ arity r = D /\ result r = A /\
  coh_rows cell same plain_name (index (D_ctx D) (turn_labels back D ls) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)) =
    Some {| premises := [is_sub (dual_ctx G0) (compose (D_sub k) (turned G0)) (D_ctx D)]; arity := D_ctx D; result := D_ty A |}.
Proof.
  intros found. pose proof (plain_facts_of cell T _ _ _ _ _ _ _ found) as pf. destruct pf as [(G & k & l & ys & c & el & nd & below & xs & ek & l1 & l2 & inc & eA & er) [m1 [m2 m3]] [a1 [a2 a3]]].
  pose proof (deep_ok_ctx T G0 w0 a1) as d0. pose proof (pasting_of G0 d0 a2) as p.
  assert (ndx : NoDup xs) by (apply (NoDup_incl_NoDup nd); [lia|exact inc]).
  destruct (turned_order G0 ys xs p ndx l2 inc) as [ro [lx' [inc' [nd' whole]]]]. cbn zeta in ro. set (xs' := map (fun j => nth (pcq (plain_ctx G0) j) xs 0) (seq 0 (length xs))) in *.
  exists (compose k (reordering l keep)). subst r. do 3 (split; [reflexivity|]).
  assert (acc : globular_accept (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) = true) by (apply accepted; [exact d0|exact goodA0|]; unfold globular_accept; now rewrite a1, a2, a3).
  unfold index, coh_rows. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite (contraction_dual _ _ _ _ _ c (kfine _ _ _ c)). rewrite acc.
  assert (same_k : compose (D_sub (compose k (reordering l keep))) (turned G0) = compose (D_sub k) (reordering l (reorder (pcq (plain_ctx G0)) keep))).
  { rewrite map_compose.
    assert (dual_scope_ : sub_in (sub_len l) (D_sub k) = true).
    { pose proof (contraction_scope cell D ls G k l (ctx_scope K T _ wD) c) as sc. apply (proj2 (proj2 vars_below)) in sc. apply (proj2 (proj2 vars_below)). rewrite Forall_forall in *. intros x i. apply sc, (proj2 dual_vars), i. }
    rewrite (proj2 (proj2 assoc)) by (rewrite map_sub_len, ek, el; unfold reordering; rewrite arguments_length, length_map, vars_arguments; rewrite el, arguments_length, length_map in dual_scope_; exact dual_scope_).
    f_equal. rewrite ek, el, ro, <- whole. f_equal. rewrite !reordering_vars, map_arguments, map_map. reflexivity. }
  rewrite same_k.
  assert (h1 : reordered same l (reorder (pcq (plain_ctx G0)) keep) = true).
  { rewrite ek, ro. unfold reordered. rewrite vars_arguments, (proj1 (proj2 (proj2 (proj2 (eqb_refl K same name_refl))))). cbn [andb]. rewrite el, !arguments_length, !length_map, lx', l1, Nat.eqb_refl. cbn [andb]. rewrite vars_arguments.
    apply forallb_forall. intros y here. unfold is_in. apply existsb_exists. exists y. split; [apply inc', inc, here|apply Nat.eqb_refl]. }
  rewrite h1. cbn [andb].
  assert (h2 : Nat.eqb (len (dual_ctx G0)) (sub_len (reorder (pcq (plain_ctx G0)) keep)) = true).
  { rewrite reorder_len, ek, arguments_length, length_map, l2. unfold dual_ctx. rewrite up_len, (PasteDual.pcd_len _ p), plain_len. apply Nat.eqb_refl. }
  rewrite h2. cbn [andb].
  assert (h3 : subst_ty (D_ty A) (compose (D_sub k) (reordering l (reorder (pcq (plain_ctx G0)) keep))) = subst_ty (D_ty A0) (turned G0)).
  { rewrite <- same_k, eA, map_subst. symmetry. apply assoc. rewrite map_sub_len. rewrite compose_len.
    destruct (contraction_parts cell _ _ _ _ _ c) as [st [ran [_ [e _]]]]. rewrite e, compose_len, (proj1 (run_vars cell D ls (ctx_scope K T _ wD) st ran)). exact goodIn. }
  rewrite h3, (proj1 (eqb_refl K same name_refl)), (mixed_dual_ctx D wD m1), (proj1 mixed_dual A goodA). cbn [andb].
  assert (h4 : mixed_ctx (dual_ctx G0) = true).
  { assert (dd : deep_ctx (dual_ctx G0) = true) by apply up_deep. revert dd. clear -name_refl. induction (dual_ctx G0) as [|G IH B]; [reflexivity|]. cbn [deep_ctx Contract.mixed_ctx]. intros h. apply andb_true_iff in h as [a b]. rewrite IH by exact a. now apply (mixed_deep cell T). }
  rewrite h4. reflexivity.
Qed.

Lemma fine_part (r s : Sub K) : all_fine fine (compose r s) -> all_fine fine r.
Proof. apply all_fine_before. exact fine_before. Qed.
Lemma proper_cells (A : Ty K) : proper A = true -> of_cells A = true. Proof. now destruct A. Qed.
Lemma accepted_index D ls A G0 A0 keep r : coh_rows cell same plain_name (index D ls A G0 A0 keep) = Some r -> pure_ctx G0 = true /\ is_pasting G0 = true.
Proof. intros found. destruct (plain_facts_of cell T _ _ _ _ _ _ _ found) as [_ _ [a [b _]]]. now split. Qed.
Lemma mixed_index D ls A G0 A0 keep r : coh_rows cell same plain_name (index D ls A G0 A0 keep) = Some r -> mixed_ty A = true.
Proof. intros found. now destruct (plain_facts_of cell T _ _ _ _ _ _ _ found) as [_ [_ [_ a]] _]. Qed.
(* From the premises, and the mapped premises, the dual row's own premise *)
Theorem plain_image ix r : coh_rows cell same plain_name ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell plain_name) ix (D_data ix) = Some (len (arity r), plain_dual cell T ix (D_data ix))) * ok_tm (D_ctx (arity r)) (plain_dual cell T ix (D_data ix)) (D_ty (result r)).
Proof.
  intros found all all'.
  assert (shape : exists D ls A G0 A0 keep, ix = index D ls A G0 A0 keep) by (destruct ix as [|D ls [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate found; repeat eexists).
  assert (wA : ok_ctx (arity r)) by (inversion all as [|? ? one _]; subst; now inversion one).
  assert (good : good_tm cell T (former (cell plain_name) ix (ids (len (arity r))))).
  { refine (typed_good_tm cell T rows name_refl sides terms (arity r) _ (result r) _ _).
    - rewrite <- (proj1 (subst_ids (len (arity r))) (result r)). apply (ok_former K T _ _ _ _ _ (eq_trans (rows _ _) found) all). now apply (ids_into K T).
    - change (is_plain cell same (cell plain_name) && mixed_sub (ids (len (arity r))) = true). unfold is_plain. rewrite name_refl. cbn [andb]. generalize (len (arity r)) as n. induction n as [|n IH]; [reflexivity|]. cbn [ids]. now rewrite mixed_snoc, IH. }
  assert (get : {D & {ls & {A & {G0 & {A0 & {keep | ix = index D ls A G0 A0 keep}}}}}}).
  { destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try (exfalso; destruct shape as (? & ? & ? & ? & ? & ? & e); discriminate e).
    exists D, ls, A, G0, A0, keep. destruct shape as (? & ? & ? & ? & ? & ? & e). unfold index in *. injection e as -> -> -> -> -> -> -> ->. reflexivity. }
  destruct get as [D [ls [A [G0 [A0 [keep e0]]]]]]. clear shape.
  assert (goodA0 : good_ty cell T A0 /\ proper A = true) by (rewrite e0 in good; destruct good as [_ [_ [_ [pA [_ [_ [gA0 _]]]]]]]; now split). destruct goodA0 as [goodA0 pA].
  assert (ar : arity r = D /\ result r = A /\ (exists k, premises r = [is_sub G0 k D]) /\ forall G k l, contraction cell D ls = Some (G, k, l) -> exists k2, premises r = [is_sub G0 (compose k k2) D]).
  { pose proof found as found'. rewrite e0 in found'. destruct (plain_facts_of cell T _ _ _ _ _ _ _ found') as [(G & k & l & ys & c & el & nd & below & xs & ek & l1 & l2 & inc & eA & er) _ _].
    rewrite er. repeat split; [eexists; reflexivity|]. intros G' k' l' c'. rewrite c in c'. injection c' as <- <- <-. eexists. reflexivity. }
  destruct ar as [ar [re [pr pr']]].
  assert (pk : {k | premises r = [is_sub G0 k D]}).
  { destruct (premises r) as [|[| | |G1 k E] [|]]; try (exfalso; destruct pr as [? e]; discriminate e). exists k. destruct pr as [? e]. now injection e as -> _ ->. }
  destruct pk as [k0 ep]. clear pr.
  assert (im : dual_image cell T name_of terms (cell plain_name) ix (D_data ix) = Some (len (arity r), plain_dual cell T ix (D_data ix))).
  { unfold dual_image. rewrite name_of_cell, ar, e0. change (arity_of (D_data (index D ls A G0 A0 keep))) with (D_ctx D). now rewrite map_len. }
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
    pose proof (proj2 (proper_dual cell T name_of terms types_ H) pA) as pH. now apply (refl_typed cell T); [apply proper_cells|apply (shape_refl cell T facts)|..].
  - unfold plain_dual. rewrite e1, e2. 
    assert (get : {H | let n := len (poles H) in D = extend (extend (extend (poles H) H) H) (eqv H (var n) (var (S n))) /\ A = arr H (var n) (var (S n))}).
    { destruct D as [|[|[|P H] H1] C]; [exfalso..|exists H]; destruct (arrow_shape_spec cell T ix e2) as [H' [ls' [rest [e [g f]]]]]; rewrite e0 in e; unfold index in e; injection e; try discriminate. intros _ -> _ -> -> -> ->. now split. }
    destruct get as [H [eD eA]]. rewrite e0, eD. unfold index. cbn zeta in eD, eA. set (n := len (poles H)) in *.
    set (C := eqv H (var n) (var (S n))) in *.
    change (ok_tm (D_ctx (extend (extend (extend (poles H) H) H) C)) (turned_arrow cell (D_ty H) (var (len (D_ctx (poles H)))) (var (S (len (D_ctx (poles H))))) (var (S (S (len (D_ctx (poles H))))))) (D_ty A)).
    rewrite eD in wD', tA'. rewrite eA in *. rewrite map_len. fold n. unfold turned_arrow. rewrite (dim_D cell T name_of terms types_ type_image).
    assert (pH : all_arrows (D_ty H) = true) by (apply (proper_dual cell T name_of terms types_ H); exact pA).
    assert (tc : ok_tm (D_ctx (extend (extend (extend (poles H) H) H) C)) (var (S (S n))) (D_ty C)).
    { constructor. apply map_lookup. cbn [lookup len]. fold n. now rewrite Nat.eqb_refl. }
    unfold C in tc at 2. rewrite step_eqv, !D_var in tc. rewrite step_arr, !D_var in *.
    destruct (back (dim H)); inversion tA'; subst; apply (arrow_ok cell T rows name_refl); auto; now apply (shape_refl cell T facts), proper_arrows.
  - assert (kin : ok_ctx G0 * ok_sub G0 k0 D * ok_ctx (D_ctx G0) * ok_sub (D_ctx G0) (D_sub k0) (D_ctx D)).
    { unfold given in all, all'. rewrite ep, ar, re in all, all'. cbn [map map_premise] in all'. inversion all as [|? ? _ two]; subst. inversion two as [|? ? one _]; subst. inversion one; subst. inversion all' as [|? ? _ two']; subst. inversion two' as [|? ? one' _]; subst. inversion one'; subst. repeat split; assumption. }
    destruct kin as [[[w0 dk] w0'] dk']. pose proof found as found'. rewrite e0 in found'.
    assert (kf : forall G k l, contraction cell D ls = Some (G, k, l) -> all_fine fine k).
    { intros G k l c. destruct (pr' _ _ _ c) as [k2 e]. rewrite ep in e. injection e as ->. eapply fine_part, typed_all_fine. eassumption. }
    pose proof (accepted_index _ _ _ _ _ _ _ found') as [a1 a2].
    pose proof (ty_scope K T _ _ tA') as iA. rewrite map_len in iA. pose proof (typed_good_ty cell T rows name_refl sides terms _ _ tA (mixed_index _ _ _ _ _ _ _ found')) as gA.
    unfold plain_dual. rewrite e1, e2, e0. change (arity_of (D_data (index D ls A G0 A0 keep))) with (D_ctx D).
    change (general_dual (index D ls A G0 A0 keep) (D_data (index D ls A G0 A0 keep))) with (index (D_ctx D) (turn_labels back D ls) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)).
    assert (row' : coh_rows cell same plain_name (index (D_ctx D) (turn_labels back D ls) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)) =
      Some {| premises := [is_sub (dual_ctx G0) (compose (D_sub k0) (turned G0)) (D_ctx D)]; arity := D_ctx D; result := D_ty A |}).
    { destruct (dual_row D ls A G0 A0 keep r w0 goodA0 kf wA gA iA found') as [k1 [p1 [_ [_ found2]]]]. rewrite ep in p1. now injection p1 as ->. }
    pose proof (deep_ok_ctx T G0 w0 a1) as d0.
    assert (moves : ok_sub (dual_ctx G0) (compose (D_sub k0) (turned G0)) (D_ctx D)).
    { apply (sub_subst K T (D_ctx G0)); [now apply turned_ok|now apply (ctx_scope K T)|assumption|now apply (ctx_scope K T)]. }
    eapply (by_row T); [rewrite rows; exact row'|exact tA'|exact wD'| |now apply (ids_into K T)|apply subst_ids].
    repeat constructor; [apply dual_ctx_ok; now apply pasting_of|exact moves].
Qed.
End Row.
