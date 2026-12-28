(* The images under the duality D of cells from inverse data and of the second
   form, with (coh-β). D exchanges the two ends of t ≡ u from dimension 1 on,
   so where a comparison cell is needed the other way round it is turned by
   induction (Core/InductionEvery.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.CellsNatural Core.DualCoh Core.Contract Core.Variables Core.ContractPoint Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.ContractNatural Core.ContractStrict Core.ContractDeep Core.ContractShapes Core.InductionEvery Core.ContractDual Core.ContractDualSide Core.ContractDualRow Core.ContractDualCells.
Import ListNotations.

Ltac subs L := cbn [subst_ty subst_tm sub_lookup sub_len]; rewrite ?L; decide_eqs.
Ltac by_lookup := constructor; cbn [lookup len disk]; decide_eqs; reflexivity.

Section Images.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Context (facts : shapes_good cell T).
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (name_of_sound : forall k c, name_of k = Some c -> k = cell c).
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Hypothesis solid_terms : forall k ix0 ix n t, terms k ix0 ix = Some (n, t) -> is_var t = false.
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation arrow_of := (arrow_of cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation dual := (dual cell T name_of terms).
Local Notation D_ty := (map_ty dual). Local Notation D_tm := (map_tm dual). Local Notation D_ctx := (map_ctx dual).
Local Notation D_sub := (map_sub dual). Local Notation D_data := (map_data dual).

Local Notation mixed_ty := (mixed_ty cell same). Local Notation mixed_tm := (mixed_tm cell same). Local Notation mixed_ctx := (mixed_ctx cell same). Local Notation mixed_sub := (mixed_sub cell same).

(* The tables these images are proved at: the plain rows are read back as the
   globular ones at a lax or strict test of heads ([reads], as in
   Core/ContractDualSide.v), the globular rows are rows of the table at the deep
   indices ([writes], as `kernel_globular` gives), and the row of a plain former
   has the Δ and A of its index ([row_parts]). *)
Section Read.
Context (strict : bool).
Hypothesis reads : forall ix r, negb strict || wm_data cell same strict ix = true -> term_rows K T (cell plain_name) ix = Some r -> ok_all K T (given r) -> coh_rows cell same plain_name ix = Some r.
Hypothesis writes : forall c ix r, coh_rows cell same c ix = Some r -> deep_index cell same c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis row_parts : forall ix r, term_rows K T (cell plain_name) ix = Some r -> arity r = arity_of ix /\ result r = result_of ix.


(* c : a ≡ b gives b ≡ a. *)
Lemma turn_ok G A a b c : ok_ctx G -> ok_ty G A -> last_gaps A = true -> ok_tm G a A -> ok_tm G b A -> ok_tm G c (eqv A a b) -> ok_tm G (turn_cell cell A a b c) (eqv A b a).
Proof.
  intros wG dA lA da db dc. destruct (sphere_ok T G A dA (last_low A lA)) as [[[wP tP] args] back_]. pose proof (sub_length T _ _ _ args) as L. set (n := len (poles A)) in *.
  assert (wd : ok_ctx (disk A)) by now constructor. assert (th : ok_ty (disk A) (generic A)) by now apply wk_ty. assert (inH : ty_in n (generic A) = true) by exact (ty_scope K T _ _ tP).
  assert (tv : ok_tm (disk A) (var n) (generic A)) by apply last_ok.
  set (P := disk A) in *. set (H := generic A) in *. assert (LP : len P = S n) by reflexivity.
  assert (wM : ok_ctx (motive_ctx P H (var n))) by now apply motive_ok.
  assert (w1 : ok_ctx (extend P H)) by now constructor.
  assert (dM : ok_ty (motive_ctx P H (var n)) (eqv H (var (S n)) (var n))).
  { unfold motive_ctx in *. assert (e1 : ok_ty (extend P H) (eqv H (var n) (var (len P)))) by (now inversion wM). apply eqv_ok; [exact wM|..].
    - apply wk_tm; [exact w1|]. rewrite <- LP. apply last_ok.
    - apply wk_tm; [exact w1|]. now apply wk_tm. }
  assert (into : ok_sub G (sub_extend (boundary A) a) P) by (constructor; [exact args|fold H; now rewrite back_]).
  assert (sH : subst_ty H (sub_extend (boundary A) a) = A) by (rewrite (proj1 unused) by (now rewrite L); exact back_).
  assert (sv : subst_tm (var n) (sub_extend (boundary A) a) = a) by (cbn [subst_tm]; now apply sub_last).
  pose proof (J_ok cell T writes name_refl P H (var n) (eqv H (var (S n)) (var n)) wd th tv eq_refl dM (eq_trans (last_generic A) lA) (eq_trans (last_generic A) lA) G (sub_extend (boundary A) a) (refl_ A a) b c into) as j.
  rewrite sH, sv in j. unfold J in j.
  assert (base : subst_ty (at_refl cell P H (var n) (eqv H (var (S n)) (var n))) (sub_extend (boundary A) a) = eqv A a a).
  { assert (inH' : ty_in (S n) H = true) by (refine (proj1 (in_more n _ _) _ inH); lia). assert (inH2 : ty_in (S (S n)) H = true) by (refine (proj1 (in_more n _ _) _ inH); lia).
    assert (e : at_refl cell P H (var n) (eqv H (var (S n)) (var n)) = eqv H (var n) (var n)).
    { unfold at_refl. rewrite LP. set (i := ids (S n)). assert (li : sub_len i = S n) by apply ids_len. cbn [subst_ty]. rewrite !(proj1 unused) by (cbn [sub_len]; rewrite li; assumption). unfold i at 1. rewrite (proj1 (subst_ids _)).
      f_equal; cbn [subst_tm]; [rewrite sub_before by (cbn [sub_len]; lia); now apply sub_last|]. rewrite !sub_before by (cbn [sub_len]; lia). unfold i. cbn [ids]. apply sub_last, ids_len. }
    rewrite e. cbn [subst_ty]. now rewrite sH, sv. }
  rewrite base in j. specialize (j (refl_ok cell T writes name_refl G A a wG dA lA da) db dc).
  assert (res : subst_ty (eqv H (var (S n)) (var n)) (sub_extend (sub_extend (sub_extend (boundary A) a) b) c) = eqv A b a).
  { cbn [subst_ty subst_tm]. rewrite !(proj1 unused H) by (cbn [sub_len]; rewrite L; first [exact inH|refine (proj1 (in_more n _ _) _ inH); lia]). rewrite back_. subs L. reflexivity. }
  rewrite res in j. exact j.
Qed.

Lemma turned_cell_ok G A a b c : ok_ctx G -> last_gaps A = true -> ok_tm G c (eqv A a b) -> ok_tm G (turn_cell cell A a b c) (eqv A b a).
Proof. intros wG lA dc. pose proof (typed_type K T _ _ _ wG dc) as d. inversion d; subst. now apply turn_ok. Qed.

(* Inverse data of t is inverse data of D t, with the two inverses exchanged. *)
Lemma unit_shape_ : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (extend (poles A) (generic A)) = true /\
  coherence_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) || operation_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Proof. destruct sides as [-> [-> ->]]. exact Side.unit_shape. Qed.
Lemma then_shape_ : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (then_ctx A) = true /\
  coherence_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) || operation_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) = true.
Proof. destruct sides as [-> [-> ->]]. exact Side.then_shape. Qed.
Lemma ty_arr_dual A t u : D_ty (arr A t u) = if back (dim A) then arr (D_ty A) (D_tm u) (D_tm t) else arr (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Definition swapped (G : Ty K) (co : bool) : Tm K := eqv_dual cell co G (D_ty G).
Theorem eqv_image_w co G r : coh_rows cell same (eqv_name co) (d_ty G d_nil) = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell (eqv_name co)) (d_ty G d_nil) (D_data (d_ty G d_nil)) = Some (len (arity r), swapped G co)) * ok_tm (D_ctx (arity r)) (swapped G co) (D_ty (result r)).
Proof.
  intros found all all'. unfold coh_rows in found. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found. set (n := len (poles G)) in *. destruct (eqb_ty K same (generic G) G && has_arrows G) eqn:e; [|discriminate]. apply andb_true_iff in e as [g shape].
  apply (eqb_sound K same (same_name_sound K T)) in g. injection found as er.
  assert (parts_ : ok_ctx (D_ctx (inverse_ctx G)) * ok_ty (D_ctx (inverse_ctx G)) (D_ty (result r)) * ok_ty (poles G) G * (arity r = inverse_ctx G) * ok_ty (arity r) (result r)).
  { assert (ar : arity r = inverse_ctx G) by (now rewrite <- er). assert (pr : premises r = [is_ty (poles G) G]) by (now rewrite <- er). unfold given in all, all'. rewrite pr in all. cbn [map map_premise] in all'. inversion all as [|? ? one two]; subst. inversion two as [|? ? one2 _]; subst. inversion one; subst. inversion one2; subst. inversion all' as [|? ? one' _]; subst. inversion one'; subst. repeat split; try assumption; cbn; assumption. }
  destruct parts_ as [[[[wX tR] tG] ar] tr].
  assert (res : result r = if co then eqv (arr G (var n) (var (n + 1))) (arrow_of G (var n) (var (n + 1)) (former (cell (eqv_name false)) (d_ty G d_nil) (ids (n + 7)))) (var (n + 2)) else eqv G (var n) (var (n + 1))) by (rewrite <- er; now destruct co). clear er.
  rewrite ar in *. assert (len_ : len (inverse_ctx G) = n + 7) by (unfold inverse_ctx, data_ctx; cbn [len]; fold n; lia).
  assert (im : forall co, dual_image cell T name_of terms (cell (eqv_name co)) (d_ty G d_nil) (D_data (d_ty G d_nil)) = Some (n + 7, swapped G co)).
  { intros c. unfold dual_image. rewrite name_of_cell. change (D_data (d_ty G d_nil)) with (d_ty (D_ty G) d_nil). unfold swapped. do 2 f_equal.
    pose proof (arrows_below T _ _ shape tG) as below. destruct (dual_same cell T name_of terms G below) as [_ [-> _]]. reflexivity. }
  split; [rewrite len_; apply im|].
  pose proof (arrows_below T _ _ shape tG) as below. destruct (dual_same cell T name_of terms G below) as [below' [eP eG]].
  assert (shape' : has_arrows (D_ty G) = true) by now apply map_arrows.
  set (X := D_ctx (inverse_ctx G)) in *. set (DG := D_ty G) in *.
  assert (look : forall i A, lookup (inverse_ctx G) i = Some A -> ok_tm X (var i) (D_ty A)) by (intros i A f; constructor; now apply map_lookup).
  assert (v0 := look n G ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  assert (v1 := look (n + 1) G ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  assert (v2 := look (n + 2) (arr G (var n) (var (n + 1))) ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  assert (v3 := look (n + 3) (arr G (var (n + 1)) (var n)) ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  assert (v4 := look (n + 4) (arr G (var (n + 1)) (var n)) ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  assert (v5 := look (n + 5) (eqv (arr G (var (n + 1)) (var (n + 1))) (then_ G (var (n + 1)) (var n) (var (n + 1)) (var (n + 3)) (var (n + 2))) (unit_ G (var (n + 1)))) ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  assert (v6 := look (n + 6) (eqv (arr G (var n) (var n)) (then_ G (var n) (var (n + 1)) (var n) (var (n + 2)) (var (n + 4))) (unit_ G (var n))) ltac:(unfold inverse_ctx, data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity)).
  rewrite step_eqv in v5, v6. cbn [dim back Nat.eqb negb] in v5, v6. change (back (S (dim G))) with true in v5, v6. cbn iota in v5, v6.
  rewrite !(dual_unit cell T name_of terms), !(dual_then cell T name_of terms), !ty_arr_dual, !D_var in v5, v6 by exact below. rewrite !ty_arr_dual, !D_var in v2, v3, v4.
  assert (tDG : ok_ty X DG) by exact (typed_type K T _ _ _ wX v0).
  assert (lDG : last_gaps DG = true) by (unfold DG; rewrite ?dual_last; solve_last).
  set (x := if back (dim G) then var (n + 1) else var n : Tm K). set (y := if back (dim G) then var n else var (n + 1) : Tm K).
  assert (data : {s1 & {s2 & {l & {r0 & ((forall co, swapped G co = (let args := data_sub DG x y (var (n + 2)) s1 s2 l r0 in if co then turn_cell cell (arr DG x y) (arrow_of DG x y (eqv_of cell DG args)) (var (n + 2)) (eqv_arrow cell DG args) else eqv_of cell DG args)) *
    ok_tm X s1 (arr DG y x) * ok_tm X s2 (arr DG y x) * ok_tm X l (eqv (arr DG y y) (then_ DG y x y s1 (var (n + 2))) (unit_ DG y)) * ok_tm X r0 (eqv (arr DG x x) (then_ DG x y x (var (n + 2)) s2) (unit_ DG x)))%type }}}}).
  { unfold swapped, eqv_dual. fold DG. rewrite eP. fold n. rewrite !Nat.add_0_r. unfold x, y. destruct (back (dim G)).
    - eexists. eexists. eexists. eexists. split; [split; [split; [split|]|]|]; [reflexivity|exact v4|exact v3|(apply turned_cell_ok; [assumption|try (fold DG); unfold DG; rewrite ?last_subst, ?dual_last; solve_last|easy])..].
    - eexists. eexists. eexists. eexists. split; [split; [split; [split|]|]|]; [reflexivity|exact v3|exact v4|(apply turned_cell_ok; [assumption|try (fold DG); unfold DG; rewrite ?last_subst, ?dual_last; solve_last|easy])..]. }
  destruct data as [s1 [s2 [l [r0 [[[[e d1] d2] d3] d4]]]]]. cbn zeta in e. rewrite (e co). set (args := data_sub DG x y (var (n + 2)) s1 s2 l r0) in *.
  assert (dx : ok_tm X x DG) by (unfold x; now destruct (back _)). assert (dy : ok_tm X y DG) by (unfold y; now destruct (back _)).
  assert (dt : ok_tm X (var (n + 2)) (arr DG x y)) by (unfold x, y; now destruct (back _)).
  assert (main := eqv_of_ok cell T writes name_refl unit_shape_ then_shape_ X DG x y (var (n + 2)) s1 s2 l r0 shape' tDG dx dy dt d1 d2 d3 d4). fold args in main.
  destruct co.
  - pose proof (eqv_arrow_ok cell T writes name_refl unit_shape_ then_shape_ X DG x y (var (n + 2)) s1 s2 l r0 shape' tDG dx dy dt d1 d2 d3 d4 (refl_any cell T writes name_refl X DG tDG lDG)) as comp. fold args in comp.
    assert (settled : fine (arrow_of G (var n) (var (n + 1)) (former (cell (eqv_name false)) (d_ty G d_nil) (ids (n + 7))))) by (rewrite res in tr; inversion tr; subst; eapply (typed_fine T sides); eassumption).
    assert (image : D_tm (former (cell (eqv_name false)) (d_ty G d_nil) (ids (n + 7))) = eqv_of cell DG args).
    { rewrite step_former, im, map_ids. cbn [put_tm]. rewrite ids_len, Nat.eqb_refl. cbn [andb]. rewrite (proj1 (proj2 (subst_ids _))), (e false). pose proof (tm_scope K T _ _ _ main) as inside. unfold X in inside. rewrite map_len, len_ in inside. now rewrite inside. }
    assert (cell_type : D_ty (result r) = eqv (arr DG x y) (var (n + 2)) (arrow_of DG x y (eqv_of cell DG args))).
    { rewrite res, step_eqv, D_var, (dual_arrow cell T name_refl name_of name_of_cell terms _ _ _ _ (low_of_arrows T _ _ shape tG) settled). rewrite image, step_arr, !D_var. fold DG. unfold x, y. now destruct (back (dim G)). }
    rewrite cell_type. apply turned_cell_ok; [assumption|unfold DG; rewrite ?last_subst, ?dual_last; solve_last|easy].
  - rewrite res, step_eqv, !D_var. unfold x, y in main. fold DG. now destruct (back (dim G)).
Qed.

(* The second form: the dual of the pattern is a coherence, and it is the pattern of the image. *)
Lemma pattern_form P b B : ok_tm P b B -> is_pattern cell same P b = true -> wm_tm cell same strict b = true -> {ix & {s | D_tm b = former (cell plain_name) ix s}}.
Proof.
  intros d pat wb.
  assert (there : exists ix s, D_tm b = former (cell plain_name) ix s).
  { destruct b as [| |k ix s]; try discriminate pat. cbn [is_pattern] in pat. apply andb_true_iff in pat as [k1 s1]. apply (eqb_sound K same (same_name_sound K T)) in s1.
    pose proof (typed_wm_tm cell T name_refl sides terms strict reads _ _ _ d wb) as good. clear d.
    destruct ix as [|D ls [| |A [|G0 ms [| |A0 [| | | |keep d]| |]| | |]| |]| | |]; try (now destruct good).
    destruct good as [-> [-> [-> [-> [pA [[row pf] [dc [gA0 [L gq]]]]]]]]]. change (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) with (index D A G0 A0 keep) in *. set (ix := index D A G0 A0 keep) in *.
    destruct (refl_shape cell T ix) eqn:e1; [|destruct (arrow_shape cell T ix) eqn:e2].
    - destruct (refl_shape_spec cell T ix e1) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : proper H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1 |- *. rewrite eD in L. rewrite (refl_image cell T name_of name_of_cell terms H ls' _ s (proper_low H pH) e1 g L).
      destruct (refl_former cell T facts (D_ty H) (var (len (poles H))) (proj2 (proper_dual cell T name_of terms H) pH)) as [ix' [q' [e3 _]]]. rewrite e3. eexists. eexists. reflexivity.
    - destruct (arrow_shape_spec cell T ix e2) as [H [ls' [rest [e [g f]]]]]. pose proof e as e'. unfold ix, index in e'. injection e' as eD _ eA _. assert (pH : all_arrows H = true) by (rewrite eA in pA; exact pA).
      rewrite e in e1, e2 |- *. rewrite eD in L. rewrite (arrow_image cell T name_of name_of_cell terms H _ ls' _ s (last_low _ (all_last H pH)) e1 e2 g L).
      pose proof (proj1 (proper_dual cell T name_of terms H) pH) as pH'. unfold turned_arrow.
      destruct (back (dim (D_ty H))); match goal with |- context [arrow_of _ ?a ?b ?c] => destruct (arrow_former cell T facts (D_ty H) a b c pH') as [ix' [q' [e3 _]]] end; rewrite e3; eexists; eexists; reflexivity.
    - pose proof (general_image cell T name_of name_of_cell terms _ _ _ _ _ _ e1 e2 L) as im. fold ix in im. rewrite im. eexists. eexists. reflexivity. }
  destruct (D_tm b) as [i|D A s|k ix s]; [exfalso; destruct there as [? [? e]]; discriminate e..|]. exists ix, s. destruct there as [? [? e]]. now injection e as -> -> ->.
Qed.
Lemma plain_row_parts ix r : coh_rows cell same plain_name ix = Some r -> arity r = arity_of ix /\ result r = result_of ix.
Proof.
  intros found. unfold coh_rows in found. destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate found. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found.
  destruct (full_contraction cell D) as [[[G k] l]|]; [|discriminate]. destruct (_ && _); [|discriminate]. injection found as <-. now split.
Qed.
(* A pattern of this table is a coherence of the globular rule, whose types are in the last gap *)
Lemma pattern_last P b B : ok_tm P b B -> is_pattern cell same P b = true -> wm_tm cell same strict b = true -> last_gaps B = true.
Proof.
  intros d pat wb. destruct b as [| |c ix s]; try discriminate pat. change (is_plain cell same c && (wm_sub cell same strict s && (negb strict || wm_data cell same strict ix)) = true) in wb. apply andb_true_iff in wb as [_ wb]. apply andb_true_iff in wb as [_ hd]. unfold is_pattern, is_plain in pat. apply andb_true_iff in pat as [pat _]. apply (same_name_sound K T) in pat. subst c.
  inversion d as [| |? ? ? r ? found all _]; subst. apply (reads _ _ hd) in found; [|exact all]. rewrite last_subst. unfold coh_rows in found.
  destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate found. cbn [coh_rows_with] in found. destruct (full_contraction cell D) as [[[G k] l]|]; [|discriminate]. destruct (_ && _) eqn:tests; [|discriminate]. injection found as <-. cbn [result].
  apply andb_true_iff in tests as [_ tests]. apply andb_true_iff in tests as [_ tests]. apply andb_true_iff in tests as [e tests]. apply (eqb_sound K same (same_name_sound K T)) in e.
  do 5 (apply andb_true_iff in tests as [_ tests]). unfold side in tests. apply andb_true_iff in tests as [l_ _]. now rewrite <- e, last_subst in l_.
Qed.
Lemma via_row co D ls A G0 k l P B b r : contraction cell (marked ls) D = Some (G0, k, l) -> subst_ty A k = subst_ty B r -> is_star A = false -> listed D ls = true -> is_pattern cell same P b = true ->
  coh_rows cell same (via_name co) (via_ix D ls A G0 P B b r) = Some (let given := [is_ty D A; is_sub G0 k D; is_sub G0 r P; is_tm P b B] in
    if co then {| premises := given; arity := G0; result := eqv (subst_ty A k) (former (cell (via_name false)) (via_ix D ls A G0 P B b r) k) (subst_tm b r) |} else {| premises := given; arity := D; result := A |}).
Proof.
  intros c e sA lA pat. unfold via_ix, coh_rows. cbn [coh_rows_with]; rewrite ?mixed_none_ctx, ?mixed_none_ty. rewrite c, e, (proj1 (proj2 (proj2 (eqb_refl K same name_refl)))), (proj1 (eqb_refl K same name_refl)), pat.
  assert (not_star : eqb_ty K same A star = false) by (now destruct A). now rewrite not_star, lA.
Qed.

(* The pattern of an index of the second form *)
Definition via_pattern (ix : Data K) : Tm K := match ix with d_ctx _ _ (d_ty _ (d_ctx _ _ (d_ctx _ _ (d_ty _ (d_tm b _))))) => b | _ => var 0 end.
Lemma pattern_mixed P b : is_pattern cell same P b = true -> mixed_tm b = true.
Proof.
  destruct b as [| |k ix s]; try discriminate. cbn [is_pattern]. intros pat. apply andb_true_iff in pat as [k1 s1]. apply (eqb_sound K same (same_name_sound K T)) in s1.
  change (is_plain cell same k && mixed_sub s = true). rewrite k1, s1. apply (ContractShapes.mixed_ids cell T).
Qed.
(* The cells of Δ that the second form contracts have their types in the first and
   last gaps: D reads refl at them through the sphere (ContractDual.v, dual_sphere) *)
Definition via_low (ix : Data K) : Prop := match ix with d_ctx D ls _ => low_at (marked ls) D | _ => True end.
(* D of the contraction of Δ *)
Theorem via_image_w co ix r : via_low ix \/ (forall t, width K T t <= 1) -> coh_rows cell same (via_name co) ix = Some r -> negb strict || wm_tm cell same strict (via_pattern ix) = true -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell (via_name co)) ix (D_data ix) = Some (len (arity r), via_dual cell co ix (D_data ix))) * ok_tm (D_ctx (arity r)) (via_dual cell co ix (D_data ix)) (D_ty (result r)).
Proof.
  intros low found hb all all'.
  assert (get : {D & {ls & {A & {G0 & {P & {B & {b & {q | ix = via_ix D ls A G0 P B b q}}}}}}}}).
  { destruct ix as [|D ls [| |A [|G0 [|? ?] [|P [|? ?] [| |B [| | |b [| | | |q [| | | |]]|]| |]| | |]| | |]| |]| | |]; try (exfalso; discriminate found). now exists D, ls, A, G0, P, B, b, q. }
  destruct get as [D [ls [A [G0 [P [B [b [q ->]]]]]]]].
  unfold coh_rows, via_ix in found. cbn [coh_rows_with] in found; rewrite ?mixed_none_ctx, ?mixed_none_ty in found. destruct (contraction cell (marked ls) D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (_ && _) eqn:tests; [|discriminate].
  apply andb_true_iff in tests as [t1 tests]. apply andb_true_iff in tests as [t2 tests]. apply andb_true_iff in tests as [sA pat]. apply andb_true_iff in pat as [lC pat].
  apply (eqb_sound K same (same_name_sound K T)) in t1, t2. subst G. assert (sA' : is_star A = false) by (now destruct A). clear sA.
  set (ix := via_ix D ls A G0 P B b q). change (d_ctx D ls (d_ty A (d_ctx G0 [] (d_ctx P [] (d_ty B (d_tm b (d_sub q d_nil))))))) with ix in found.
  injection found as er. assert (pr : premises r = [is_ty D A; is_sub G0 k D; is_sub G0 q P; is_tm P b B]) by (rewrite <- er; now destruct co).
  assert (parts_ : ok_ctx (D_ctx D) * ok_ty (D_ctx D) (D_ty A) * ok_ctx (D_ctx G0) * ok_sub G0 k D * ok_sub (D_ctx G0) (D_sub k) (D_ctx D) * ok_sub (D_ctx G0) (D_sub q) (D_ctx P) * ok_ctx (D_ctx P) * ok_tm (D_ctx P) (D_tm b) (D_ty B) * ok_tm P b B * ok_ty D A * ok_ctx G0 * ok_sub G0 q P).
  { unfold given in all, all'. rewrite pr in all, all'. cbn [map map_premise] in all'. clear er pr.
    inversion all as [|? ? _ a2]; subst. inversion a2 as [|? ? p1 a3]; subst. inversion a3 as [|? ? p2 a4]; subst. inversion a4 as [|? ? p3 a5]; subst. inversion a5 as [|? ? p4 _]; subst. inversion p1; subst. inversion p2; subst. inversion p3; subst. inversion p4; subst.
    inversion all' as [|? ? _ b2]; subst. inversion b2 as [|? ? q1 b3]; subst. inversion b3 as [|? ? q2 b4]; subst. inversion b4 as [|? ? q3 b5]; subst. inversion b5 as [|? ? q4 _]; subst. inversion q1; subst. inversion q2; subst. inversion q3; subst. inversion q4; subst. repeat split; assumption. }
  destruct parts_ as [[[[[[[[[[[wD' tA'] wG'] dk] dk'] dq'] wP'] db'] db] tA] wG] dq].
  assert (wD : ok_ctx D) by (unfold given in all; rewrite pr in all; inversion all as [|? ? _ a2]; subst; inversion a2 as [|? ? p1 _]; subst; inversion p1; assumption).
  pose proof (contraction_dual cell T name_refl sides name_of name_of_cell terms solid_terms _ D G0 k l ltac:(destruct low as [l0|n]; [exact l0|exact (low_ctx_at _ D (ctx_low T n D wD))]) c (typed_all_fine T sides _ _ _ dk)) as c'.
  assert (wb : wm_tm cell same strict b = true) by (destruct strict; [exact hb|rewrite (proj1 (proj2 (wm_lax cell same false eq_refl))); now apply (pattern_mixed P)]).
  assert (lA : last_gaps A = true) by (rewrite <- (last_subst A k), t2, last_subst; exact (pattern_last P b B db pat wb)).
  destruct (pattern_form P b B db pat wb) as [ixb [s eb]]. rewrite eb in db'.
  set (P1 := arity_of ixb). set (B1 := result_of ixb). set (q1 := compose s (D_sub q)). set (b1 := former (cell plain_name) ixb (ids (len P1))).
  assert (pat1 : (ok_ctx P1 * ok_tm P1 b1 B1 * ok_sub (D_ctx P) s P1 * (D_ty B = subst_ty B1 s))%type).
  { inversion db' as [| |? ? ? rb ? fb allb argb]; subst. destruct (row_parts _ _ fb) as [ea eR]. unfold P1, B1. rewrite <- ea, <- eR.
    assert (w : ok_ctx (arity rb)) by (inversion allb as [|? ? one _]; subst; now inversion one). split; [split; [split|]|]; [exact w| |exact argb|reflexivity].
    unfold b1, P1. rewrite <- ea. rewrite <- (proj1 (subst_ids (len (arity rb))) (result rb)). apply (ok_former K T _ _ _ _ _ fb allb). now apply (ids_into K T). }
  destruct pat1 as [[[wP1 db1] ds] eB].
  assert (dq1 : ok_sub (D_ctx G0) q1 P1) by (apply (sub_subst K T (D_ctx P)); [exact dq'|now apply (ctx_scope K T)|exact ds|now apply (ctx_scope K T)]).
  assert (types_eq : subst_ty (D_ty A) (D_sub k) = subst_ty B1 q1).
  { rewrite <- map_subst, t2, map_subst, eB. apply assoc. rewrite (sub_length T _ _ _ ds). apply (ty_scope K T _ _ (typed_type K T _ _ _ wP1 db1)). }
  assert (sA1 : is_star (D_ty A) = false) by (destruct A as [|? ? ? []|]; try discriminate; rewrite ?step_arr, ?step_gap, ?step_eqv; now destruct (back _)).
  assert (lA1 : listed (D_ctx D) ls = true).
  { rewrite <- lC. apply listed_same; [apply map_len|]. intros x. unfold eqv_entry. rewrite map_lookup_all. destruct (lookup D x) as [[|? ? ? [|]|]|]; cbn [option_map]; rewrite ?step_arr, ?step_gap, ?step_eqv; try reflexivity; now destruct (back _). }
  assert (pat1 : is_pattern cell same P1 b1 = true).
  { unfold is_pattern, b1. unfold is_plain. rewrite name_refl. cbn [andb]. apply (eqb_refl K same name_refl). }
  set (iv := via_ix (D_ctx D) ls (D_ty A) (D_ctx G0) P1 B1 b1 q1).
  pose proof (fun co => via_row co _ _ _ _ _ _ _ _ _ _ c' types_eq sA1 lA1 pat1) as row'. fold iv in row'.
  assert (good : ok_all K T [is_ty (D_ctx D) (D_ty A); is_sub (D_ctx G0) (D_sub k) (D_ctx D); is_sub (D_ctx G0) q1 P1; is_tm P1 b1 B1]) by (repeat constructor; assumption).
  assert (first_ : ok_tm (D_ctx D) (former (cell (via_name false)) iv (ids (len (D_ctx D)))) (D_ty A)).
  { eapply (by_row T); [exact (writes _ _ _ (row' false) eq_refl)|exact tA'|exact wD'|exact good|now apply (ids_into K T)|apply subst_ids]. }
  assert (data : D_data ix = d_ctx (D_ctx D) ls (d_ty (D_ty A) (d_ctx (D_ctx G0) [] (d_ctx (D_ctx P) [] (d_ty (D_ty B) (d_tm (former (cell plain_name) ixb s) (d_sub (D_sub q) d_nil))))))) by (rewrite <- eb; reflexivity).
  assert (value : forall co, via_dual cell co ix (D_data ix) = if co then turn_cell cell (subst_ty (D_ty A) (D_sub k)) (former (cell (via_name false)) iv (D_sub k)) (subst_tm b1 q1) (former (cell (via_name true)) iv (ids (len (D_ctx G0)))) else former (cell (via_name false)) iv (ids (len (D_ctx D)))).
  { intros co'. rewrite data. unfold ix, via_ix, via_dual. rewrite c'. reflexivity. }
  assert (im : forall co, dual_image cell T name_of terms (cell (via_name co)) ix (D_data ix) = Some (if co then len G0 else len D, via_dual cell co ix (D_data ix))).
  { intros co'. unfold dual_image. rewrite name_of_cell, data. cbn [arity_of]. rewrite !map_len. now destruct co'. }
  assert (ar : arity r = if co then G0 else D) by (rewrite <- er; now destruct co).
  split; [rewrite im, ar; now destruct co|]. rewrite value, ar.
  destruct co; [|rewrite <- er; exact first_].
  assert (dk2 : ok_ty (D_ctx G0) (subst_ty (D_ty A) (D_sub k))) by (apply (ty_subst K T (D_ctx D)); [exact dk'|now apply (ctx_scope K T)|exact tA']).
  assert (one_ : ok_tm (D_ctx G0) (former (cell (via_name false)) iv (D_sub k)) (subst_ty (D_ty A) (D_sub k))).
  { eapply (by_row T); [exact (writes _ _ _ (row' false) eq_refl)|exact tA'|exact wD'|exact good|exact dk'|reflexivity]. }
  assert (two_ : ok_tm (D_ctx G0) (subst_tm b1 q1) (subst_ty (D_ty A) (D_sub k))) by (rewrite types_eq; apply (tm_subst K T P1); [exact dq1|now apply (ctx_scope K T)|exact db1]).
  assert (comp : ok_tm (D_ctx G0) (former (cell (via_name true)) iv (ids (len (D_ctx G0)))) (eqv (subst_ty (D_ty A) (D_sub k)) (former (cell (via_name false)) iv (D_sub k)) (subst_tm b1 q1))).
  { eapply (by_row T); [exact (writes _ _ _ (row' true) eq_refl)| |exact wG'|exact good|now apply (ids_into K T)|apply subst_ids]. cbn [arity result]. apply eqv_ok; [exact wG'|exact one_|exact two_]. }
  assert (goal_ : D_ty (result r) = eqv (subst_ty (D_ty A) (D_sub k)) (subst_tm b1 q1) (former (cell (via_name false)) iv (D_sub k))).
  { rewrite <- er. cbn [result]. rewrite step_eqv, map_subst. assert (up : back (dim (subst_ty A k)) = true) by (rewrite dim_subst; now destruct A). rewrite up. f_equal.
    - rewrite map_subst_tm, eb. unfold b1, q1. cbn [subst_tm]. f_equal. rewrite <- (sub_length T _ _ _ dq1). unfold q1. symmetry. apply compose_ids.
    - rewrite step_former, im, value. cbn [put_tm]. rewrite map_sub_len, (sub_length T _ _ _ dk), Nat.eqb_refl. cbn [andb].
      pose proof (tm_scope K T _ _ _ first_) as inside. rewrite !map_len in inside. rewrite !map_len, inside. cbn [subst_tm]. f_equal. rewrite <- (sub_length T _ _ _ dk), <- (map_sub_len dual). apply compose_ids. }
  rewrite goal_. apply turned_cell_ok; [assumption|rewrite ?last_subst, ?dual_last; solve_last|easy].
Qed.

Lemma image_not_star A : is_star A = false -> is_star (D_ty A) = false.
Proof. destruct A as [|? ? ? []|]; try discriminate; intros _; rewrite ?step_arr, ?step_gap, ?step_eqv; now destruct (back _). Qed.
(* (con). D reads refl at B through the sphere, so B is in the first and last gaps. The
   image of (con-β) turns it round, so refl has to be typed at the type of p, which may
   be in any gap (it is at the last gap, and at the middle ones by MiddleTowersKernel.refl_middle). *)
Definition con_low (ix : Data K) : Prop := match ix with d_ctx (extend (extend _ B) _) _ _ => low_gaps B = true | _ => True end.
Theorem con_image_w co ix r : con_low ix -> coh_rows cell same (con_name co) ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (co = true -> forall A p a, D_ty (result r) = eqv A p a -> ok_tm (D_ctx (arity r)) a A -> ok_tm (D_ctx (arity r)) (refl_ A a) (eqv A a a)) ->
  (dual_image cell T name_of terms (cell (con_name co)) ix (D_data ix) = Some (len (arity r), con_dual cell T co (D_data ix))) * ok_tm (D_ctx (arity r)) (con_dual cell T co (D_data ix)) (D_ty (result r)).
Proof.
  intros low found all all' refls. unfold coh_rows in found. destruct ix as [|D [|] [| |C [| | | |]| |]| | |]; try (exfalso; discriminate found). cbn [coh_rows_with] in found.
  destruct (contractible same D) as [[[P B] u]|] eqn:c; [|discriminate]. destruct (negb (eqb_ty K same C star)) eqn:s; [|discriminate].
  assert (sC : is_star C = false) by (now destruct C). clear s. apply (contractible_sound same (same_name_sound K T)) in c as [inu [d ->]]. cbn [con_low pair_ctx] in low.
  set (n := len P) in *. set (C0 := subst_ty C (start cell P B u)) in *. set (D := pair_ctx d P B u) in *.
  set (P' := D_ctx P) in *. set (B' := D_ty B) in *. set (u' := D_tm u) in *. set (C' := D_ty C) in *. set (d' := if back (dim B) then negb d else d).
  assert (nP : len P' = n) by apply map_len.
  assert (iu : tm_in (len P') u' = true).
  { rewrite nP. apply (proj1 (proj2 vars_below)). apply (proj1 (proj2 vars_below)) in inu. rewrite Forall_forall in *. intros x hx. apply inu. exact (proj1 (dual_vars cell T name_of terms) u x hx). }
  assert (eD : D_ctx D = pair_ctx d' P' B' u').
  { unfold D, pair_ctx. rewrite !step_ctx, nP. f_equal. unfold towards, d'. fold n. destruct d; rewrite step_eqv; now destruct (back (dim B)). }
  assert (pr : ok_sub P (start cell P B u) D * ok_ctx (D_ctx D) * ok_ty (D_ctx D) C' * ok_sub P' (D_sub (start cell P B u)) (D_ctx D)).
  { assert (e : premises r = [is_ty D C; is_sub P (start cell P B u) D]) by (destruct co; now injection found as <-). unfold given in all, all'. rewrite e in all, all'. cbn [map map_premise] in all'. clear found refls e.
    inversion all as [|? ? _ a1]; subst. inversion a1 as [|? ? _ a2]; subst. inversion a2 as [|? ? a3 _]; subst. inversion all' as [|? ? _ b1]; subst. inversion b1 as [|? ? b0 b2]; subst. inversion b2 as [|? ? b3 _]; subst.
    inversion a3; subst. inversion b0; subst. inversion b3; subst. repeat split; assumption. }
  destruct pr as [[[ds wD'] dC'] ds']. apply (typed_all_fine T sides) in ds as [_ fr].
  assert (es : D_sub (start cell P B u) = start cell P' B' u').
  { unfold start in *. rewrite !step_snoc, (dual_refl cell T name_refl name_of name_of_cell terms B u low fr), nP. fold n. now rewrite Maps.map_ids. }
  rewrite es, eD in ds'. rewrite eD in wD', dC'. assert (w2 := wD'). unfold pair_ctx in w2. inversion w2 as [|? ? w1 dc]; subst. inversion w1 as [|? ? wP' dB']; subst.
  assert (du' : ok_tm P' u' B').
  { inversion ds' as [|? ? ? ? ? h0 h1]; subst. inversion h0 as [|? ? ? ? ? h2 h3]; subst. now rewrite (proj1 (subst_ids _)) in h3. }
  assert (dr' : ok_tm P' (refl_ B' u') (eqv B' u' u')).
  { inversion ds' as [|? ? ? ? ? h0 h1]; subst. rewrite (towards_subst d' (len P') B' u' (ids (len P')) u' iu (ty_scope K T _ _ dB') (ids_len _)), (proj1 (subst_ids _)), (proj1 (proj2 (subst_ids _))) in h1. now destruct d'. }
  assert (sC' : is_star C' = false) by exact (image_not_star C sC).
  assert (rows' : forall co ix r, coh_rows cell same (con_name co) ix = Some r -> term_rows K T (cell (con_name co)) ix = Some r) by (intros; now apply writes).
  set (C1 := point_ty cell P' B' u' C'). assert (eC : D_ty C0 = C1) by (unfold C0, C1, point_ty; now rewrite map_subst, es).
  assert (data : D_data (d_ctx D [] (d_ty C d_nil)) = con_ix (pair_ctx d' P' B' u') C') by (rewrite <- eD; reflexivity).
  assert (value : forall co, con_dual cell T co (D_data (d_ctx D [] (d_ty C d_nil))) = if co then
      turn_at cell (extend P' C1) C1 (con cell false (pair_ctx d' P' B' u') C' (sub_extend (start cell P' B' u') (var n))) (var n) (con cell true (pair_ctx d' P' B' u') C' (ids (S n)))
      else con cell false (pair_ctx d' P' B' u') C' (ids (S (len D)))).
  { intros co'. rewrite data. unfold con_dual, con_ix. rewrite (contractible_pair same name_refl _ _ _ _ iu), nP. replace (len (pair_ctx d' P' B' u')) with (len D) by (rewrite <- eD; symmetry; apply map_len). reflexivity. }
  assert (im : forall co, dual_image cell T name_of terms (cell (con_name co)) (d_ctx D [] (d_ty C d_nil)) (D_data (d_ctx D [] (d_ty C d_nil))) = Some (if co then S n else S (len D), con_dual cell T co (D_data (d_ctx D [] (d_ty C d_nil))))).
  { intros co'. unfold dual_image. rewrite name_of_cell, data. cbn [arity_of con_ix]. rewrite <- eD, map_len. now destruct co'. }
  assert (al : len (arity r) = if co then S n else S (len D)) by (destruct co; injection found as <-; reflexivity).
  split; [now rewrite im, al|]. rewrite value.
  assert (ec : extend (pair_ctx d' P' B' u') C1 = D_ctx (extend D C0)) by (now rewrite step_ctx, eC, eD).
  assert (eg : extend P' C1 = D_ctx (extend P C0)) by (now rewrite step_ctx, eC).
  pose proof (con_ctx_ok cell T d' P' B' u' wP' dB' du' dr' C' dC') as wc. pose proof (point_ctx_ok cell T d' P' B' u' wP' dB' du' dr' C' dC') as wp. fold C1 in wc, wp.
  destruct co; injection found as <-; cbn [arity result] in *.
  - rewrite <- eg in *. assert (up : back (dim C0) = true) by (unfold C0; rewrite dim_subst; now destruct C).
    assert (image : D_ty (eqv C0 (former (cell (con_name false)) (d_ctx D [] (d_ty C d_nil)) (sub_extend (start cell P B u) (var n))) (var n)) =
      eqv C1 (var n) (con cell false (pair_ctx d' P' B' u') C' (sub_extend (start cell P' B' u') (var n)))).
    { rewrite step_eqv, up, eC. f_equal. rewrite step_former, im, value. cbn [put_tm]. rewrite step_snoc, es. cbn [sub_len]. rewrite start_len, nP. change (len D) with (S (S n)). rewrite Nat.eqb_refl.
      unfold con. cbn [tm_in andb subst_tm]. rewrite ids_in by lia. f_equal. change (D_tm (var n)) with (@var K n). replace (S (S (S n))) with (sub_len (sub_extend (start cell P' B' u') (var n))) by (cbn [sub_len]; now rewrite start_len, nP). apply compose_ids. }
    rewrite image in *. pose proof (con_beta_ok cell T rows' name_refl d' P' B' u' wP' dB' du' dr' C' sC' dC' (extend P' C1) (ids (S n)) ltac:(rewrite <- nP; exact (ids_into K T (extend P' C1) _ (fun _ _ h => h) wp))) as beta.
    rewrite (proj1 (subst_ids _)), nP in beta. fold C1 in beta. apply (turn_at_ok cell T writes name_refl); [exact wp|exact beta|].
    apply (refls eq_refl C1 (var n)); [reflexivity|]. pose proof (typed_type K T _ _ _ wp beta) as h. now inversion h.
  - rewrite <- ec. assert (all_ : ok_sub (extend (pair_ctx d' P' B' u') C1) (ids (S (len D))) (extend (pair_ctx d' P' B' u') C1)).
    { replace (S (len D)) with (len (extend (pair_ctx d' P' B' u') C1)) by (rewrite ec, map_len; reflexivity). exact (ids_into K T _ _ (fun _ _ h => h) wc). }
    pose proof (con_ok cell T rows' name_refl d' P' B' u' wP' dB' du' dr' C' sC' dC' _ _ all_) as k. rewrite (proj1 (subst_ids _)) in k. exact k.
Qed.
End Read.
(* At a table whose rows are the globular ones *)
Lemma plain_parts_at_rows ix r : term_rows K T (cell plain_name) ix = Some r -> arity r = arity_of ix /\ result r = result_of ix.
Proof. rewrite rows. apply plain_row_parts. Qed.
Theorem eqv_image co G r : coh_rows cell same (eqv_name co) (d_ty G d_nil) = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell (eqv_name co)) (d_ty G d_nil) (D_data (d_ty G d_nil)) = Some (len (arity r), swapped G co)) * ok_tm (D_ctx (arity r)) (swapped G co) (D_ty (result r)).
Proof. exact (eqv_image_w (has_rows cell T rows) co G r). Qed.
Theorem via_image (narrow : forall t, width K T t <= 1) co ix r : coh_rows cell same (via_name co) ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell (via_name co)) ix (D_data ix) = Some (len (arity r), via_dual cell co ix (D_data ix))) * ok_tm (D_ctx (arity r)) (via_dual cell co ix (D_data ix)) (D_ty (result r)).
Proof. intros found. exact (via_image_w false (reads_rows cell T rows) (has_rows cell T rows) plain_parts_at_rows co ix r (or_intror narrow) found eq_refl). Qed.
Theorem con_image (narrow : forall t, width K T t <= 1) co ix r : (co = true -> last_gaps (result_of ix) = true) -> coh_rows cell same (con_name co) ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise dual) (given r)) ->
  (dual_image cell T name_of terms (cell (con_name co)) ix (D_data ix) = Some (len (arity r), con_dual cell T co (D_data ix))) * ok_tm (D_ctx (arity r)) (con_dual cell T co (D_data ix)) (D_ty (result r)).
Proof.
  intros last found all all'. apply (con_image_w (has_rows cell T rows)); [|exact found|exact all|exact all'|].
  - unfold coh_rows in found. destruct ix as [|D [|] [| |C [| | | |]| |]| | |]; try exact I; try discriminate found. cbn [coh_rows_with] in found. destruct D as [|[|P B] E]; try exact I. cbn [con_low].
    destruct (contractible same _) as [[[P0 B0] u]|]; [|discriminate]. destruct (negb _); [|discriminate]. assert (d : ok_ctx (extend (extend P B) E)) by (destruct co; injection found as <-; inversion all as [|? ? _ a1]; inversion a1 as [|? ? a2 _]; inversion a2; assumption).
    inversion d as [|? ? d1 _]; subst. inversion d1 as [|? ? _ d2]; subst. exact (typed_low T narrow _ _ d2).
  - intros -> A p a e da. apply (refl_ok cell T (has_rows cell T rows) name_refl); [| | |exact da].
    + unfold given in all'. cbn [map map_premise] in all'. inversion all' as [|? ? d _]; subst. now inversion d.
    + unfold given in all'. cbn [map map_premise] in all'. inversion all' as [|? ? d _]; subst. rewrite e in d. inversion d; subst. match goal with h : Typing.ok_ty _ _ _ (eqv _ _ _) |- _ => now inversion h | _ => assumption end.
    + rewrite <- (last_subst A (ids 0)), last_subst. specialize (last eq_refl). unfold coh_rows in found. destruct ix as [|D [|] [| |C [| | | |]| |]| | |]; try discriminate found. cbn [coh_rows_with] in found.
      destruct (contractible same D) as [[[P0 B0] u]|]; [|discriminate]. destruct (negb _); [|discriminate]. injection found as <-. cbn [result] in e. cbn [result_of] in last.
      assert (h : last_gaps (D_ty (eqv (subst_ty C (start cell P0 B0 u)) (con cell false D C (sub_extend (start cell P0 B0 u) (var (len P0)))) (var (len P0)))) = true) by (rewrite dual_last; cbn [last_gaps]; now rewrite last_subst).
      unfold con, con_ix in h. now rewrite e in h.
Qed.
End Images.
