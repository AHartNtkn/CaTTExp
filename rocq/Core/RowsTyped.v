(* The kernel's rows for first and last structures are well typed, for every signature without list sources.

   A row of a table can be used only when its arity is a context and its result is a type over it: this is among the premises of
   every row (Core/Typing.v, [given]). For the rows of Core/Structures.v it is a theorem here, so nothing is left to check when a
   signature is used, except that E is well formed, the premises of the frame, and that the displayed type C is a type:
     [form_rows_typed]  (form), (gen), (lift) at a carrier and at any other entry;
     [unit_rows_typed]  (unit) and (unit-β), first and last;
     [nat_rows_typed]   (nat) and (nat-β).
   For (unit) and (nat), C is any type that the row accepts (for (nat) it is covariant), over the context of the generic
   morphism, moved along any frame g : G → E|r that the row accepts. The two facts behind each pair are that this context is well formed and that [τ], or (σ, 1_σ), is a point of it:
   [ucx_ok], [lift_point] here, and [nat_facts] of Core/MorphismTyped.v. Section Frame moves both along the frame, and sections
   Recursion and Framed get the row and its β from them.

   These theorems are for any table, under [all_act] of Core/MorphismTyped.v. For the kernel's table
     [kernel_form_typed], [kernel_unit_typed], [kernel_nat_typed]
   have in its place the test [no_lists]: no entry of E has as its source a list ⟪T₁ … Tₙ⟫ that uses a carrier or another entry
   of E. A list of parameters only passes. These three are stated for the table [kernel]. With definitions ([with_definitions])
   the general theorems apply in the same way, when no name of a structure or coherence is defined. An index that shows data
   (Core/StructuresGrpd.v) has other rows: Core/RowsTypedData.v. Examples: Core/RowsTypedExamples.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax GraySupport PastingCheck.
From CaTTExp Require Core.StructuresNatural Core.BrepNatural Core.Desc.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.ContractInduction Core.Contract Core.ContractDeep Core.Brep Core.Telescope Core.Multimap Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.StructuresSubst Core.StructuresPrefix Core.WhiskerTyped Core.Kernel Core.KernelDual Core.GrpdNatural Core.MorphismTyped.
Import ListNotations.
Module N := Core.StructuresNatural.
Module TS := CaTTExp.Core.Subst.

(* 1. A context M over E with a point L : E → M, moved along a frame g : G → the first r entries of E *)
Section Frame.
Context {K : Type} (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K).
Definition exts (E M : Ctx K) := exists l, M = fold_left extend l E.
Lemma exts_grows E M : exts E M -> grows E M.
Proof. intros [l ->]. intros i A h. revert E h. induction l as [|B l IH]; intros E h; [exact h|]. cbn [fold_left]. now apply IH, lookup_wk. Qed.
Lemma exts_len E M : exts E M -> len E <= len M.
Proof. intros [l ->]. revert E. induction l as [|B l IH]; intros E; [reflexivity|]. cbn [fold_left]. specialize (IH (extend E B)). cbn [len] in IH. lia. Qed.
Lemma exts_take E M r : exts E M -> r <= len E -> Brep.take r M = Brep.take r E.
Proof. intros [l ->] le. exact (take_grown _ E r l le eq_refl). Qed.
Lemma exts_inst G r (g : Sub K) E M : exts E M -> r <= len E -> exts (instantiate G r g E) (instantiate G r g M).
Proof.
  intros [l ->]. revert E. induction l as [|B l IH]; intros E le; [now exists []|]. cbn [fold_left]. destruct (IH (extend E B) ltac:(cbn [len]; lia)) as [l' e].
  rewrite e, instantiate_snoc by exact le. now exists (subst_ty B (model G r g E) :: l').
Qed.
Lemma onto_along X s P r g F : ok_sub X s P -> r <= len F -> ok_ctx F -> sub_len g = r -> sub_in (len P) g = true -> forall t, ok_sub X t F -> (forall i, i < r -> sub_lookup t i = sub_lookup (compose g s) i) ->
  ok_sub X (fold_left (fun a k => sub_extend a (sub_lookup t k)) (seq r (len F - r)) s) (instantiate P r g F).
Proof.
  intros ds rF wF lg ig. induction wF as [|F A wF IH dA]; intros t dt low.
  - cbn [len] in rF |- *. cbn. exact ds.
  - destruct (Nat.eq_dec r (S (len F))) as [e|ne]; [rewrite instantiate_nothing by (cbn [len]; lia); cbn [len]; replace (S (len F) - r) with 0 by lia; exact ds|]. cbn [len] in rF |- *.
    inversion dt as [|? t' ? x ? dt' dx]; subst. pose proof (sub_length _ _ _ _ dt') as lt'. set (r := sub_len g) in *.
    rewrite instantiate_snoc by lia. replace (S (len F) - r) with (S (len F - r)) by lia. rewrite seq_S, fold_left_app. cbn [fold_left].
    replace (r + (len F - r)) with (len F) by lia.
    rewrite (fold_same _ (fun k => sub_lookup t' k)) by (intros k i; apply in_seq in i; apply snoc_old; lia).
    assert (low' : forall i, i < r -> sub_lookup t' i = sub_lookup (compose g s) i) by (intros i l; rewrite <- low by exact l; symmetry; apply snoc_old; lia).
    specialize (IH ltac:(lia) t' dt' low'). constructor; [exact IH|]. rewrite snoc_last by lia.
    set (s' := fold_left _ _ _) in *. replace (subst_ty (subst_ty A (model P r g F)) s') with (subst_ty A t'); [exact dx|].
    pose proof (sub_length _ _ _ _ ds) as ls. assert (lm : sub_len (model P r g F) = len F) by (unfold model; rewrite extend_sub_len; fold r; lia).
    assert (ag : forall i, i < len F -> sub_lookup (compose (model P r g F) s') i = sub_lookup t' i).
    { intros i l. rewrite lookup_compose by lia. unfold model. destruct (Nat.ltb_spec i r) as [ir|ir].
      - rewrite N.extend_sub_lookup_low by exact ir. rewrite low' by exact ir. rewrite lookup_compose by exact ir. apply (proj2 (agree_in (len P) _ _ (fun j lj => look_old _ _ _ j (eq_ind_r (fun n => j < n) lj ls)))).
        now apply lookup_scope.
      - rewrite N.extend_sub_lookup_high by (fold r; lia). cbn [subst_tm]. fold r. rewrite <- ls. unfold s'. rewrite look_new by lia. f_equal. lia. }
    rewrite (proj1 assoc) by (rewrite lm; exact (TS.ty_scope _ _ _ _ dA)). symmetry. exact (proj1 (agree_in (len F) _ _ ag) A (TS.ty_scope _ _ _ _ dA)).
Qed.
Context (E M : Ctx K) (L : Sub K).
Hypothesis wE : ok_ctx E. Hypothesis wM : ok_ctx M. Hypothesis ext : exts E M. Hypothesis point : ok_sub E L M. Hypothesis low : forall i, i < len E -> sub_lookup L i = v i.
Context (G : Ctx K) (g : Sub K).
Hypothesis wG : ok_ctx G. Hypothesis gE : sub_len g <= len E. Hypothesis dg : ok_sub G g (Brep.take (sub_len g) E).
Local Notation r := (sub_len g). Local Notation E' := (instantiate G r g E). Local Notation M' := (instantiate G r g M).
Lemma fE : ok_ctx E' * ok_sub E' (model G r g E) E. Proof. exact (instantiate_ok K T G r g E wG wE gE dg). Qed.
Lemma fM : ok_ctx M'. Proof. pose proof (exts_len _ _ ext). apply instantiate_ok; [exact wG|exact wM|lia|]. now rewrite (exts_take _ _ _ ext gE). Qed.
Lemma f_ext : exts E' M'. Proof. now apply exts_inst. Qed.
Lemma f_low i : i < len E' -> sub_lookup (place E G g L) i = v i.
Proof. intros l. rewrite instantiate_len in l. unfold place. cbv zeta. rewrite look_old by (rewrite ids_len; exact l). apply ids_lookup. Qed.
Lemma f_point : ok_sub E' (place E G g L) M'.
Proof.
  pose proof (exts_len _ _ ext) as le. pose proof (sub_length _ _ _ _ point) as lL. set (m := model G r g E).
  assert (dt : ok_sub E' (compose L m) M) by (apply (sub_subst K T E); [exact (snd fE)|apply ctx_scope with (T := T), wE|exact point|apply ctx_scope with (T := T), wM]).
  assert (dG : ok_sub E' (ids (len G)) G) by (apply ids_into; [apply grows_inst|exact wG]).
  pose proof (proj1 (TS.sub_scope _ _ _ _ _ dg)) as ig.
  assert (lm : sub_len m = len E) by (unfold m, model; rewrite extend_sub_len; lia).
  pose proof (onto_along E' (ids (len G)) G r g M dG ltac:(lia) wM eq_refl ig (compose L m) dt) as h.
  assert (e : place E G g L = fold_left (fun a k => sub_extend a (sub_lookup (compose L m) k)) (seq r (len M - r)) (ids (len G))).
  { unfold place. cbv zeta. replace (len M - r) with ((len E - r) + (len M - len E)) by lia. rewrite seq_app, fold_left_app. replace (r + (len E - r)) with (len E) by lia. rewrite lL.
    replace (fold_left (fun a k => sub_extend a (sub_lookup (compose L m) k)) (seq r (len E - r)) (ids (len G))) with (@ids K (len G + (len E - r))).
    - apply fold_same. intros j i. apply in_seq in i. now rewrite lookup_compose by lia.
    - apply sub_ext; [rewrite N.fold_sub_len, !ids_len, length_seq; reflexivity|]. intros i il. rewrite N.fold_sub_len, ids_len, length_seq in il. rewrite ids_lookup.
      destruct (Nat.ltb_spec i (len G)) as [iG|iG]; [now rewrite look_old, ids_lookup by (rewrite ids_len; lia)|].
      replace i with (sub_len (@ids K (len G)) + (i - len G)) at 2 by (rewrite ids_len; lia). rewrite look_new by lia. rewrite lookup_compose by lia. rewrite low by lia.
      cbn [subst_tm]. unfold m, model. rewrite N.extend_sub_lookup_high by lia. f_equal. lia. }
  rewrite e. apply h. intros i ir. rewrite lookup_compose, low by lia. cbn [subst_tm]. unfold m, model. rewrite N.extend_sub_lookup_low by exact ir.
  rewrite lookup_compose by exact ir. symmetry. transitivity (subst_tm (sub_lookup g i) (ids (len G))); [reflexivity|apply (proj1 (proj2 (subst_ids _)))].
Qed.
End Frame.

(* 2. A row of the recursion rule over a context M with a point L : E → M, and its β *)
Section Recursion.
Context {K : Type} (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K).
Context (E M : Ctx K) (L : Sub K) (C : Ty K) (k : K) (ix : Data K) (prem : list (premise K)).
Hypothesis wE : ok_ctx E. Hypothesis wM : ok_ctx M. Hypothesis more : grows E M. Hypothesis point : ok_sub E L M. Hypothesis low : forall i, i < len E -> sub_lookup L i = v i.
Hypothesis dC : ok_ty M C. Hypothesis dp : ok_all K T prem.
Definition typed_row (r : row K) : Type := (ok_ctx (arity r) * ok_ty (arity r) (result r))%type.
Let C1 := subst_ty C L.
Lemma rC1 : ok_ty E C1. Proof. exact (ty_subst K T _ _ _ point (ctx_scope K T _ wM) _ dC). Qed.
Theorem rec_typed : typed_row (mk_row prem (extend M C1) C).
Proof. split; cbn [arity result]; [constructor; [exact wM|exact (grown_ty T _ _ _ wE more rC1)]|now apply wk_ty]. Qed.
Theorem rec_beta_typed : term_rows K T k ix = Some (mk_row prem (extend M C1) C) ->
  typed_row (mk_row prem (extend E C1) (eqv C1 (former k ix (sub_extend L (v (len E)))) (v (len E)))).
Proof.
  intros row. assert (wF : ok_ctx (extend E C1)) by (constructor; [exact wE|exact rC1]). split; [exact wF|]. cbn [arity result].
  pose proof (sub_length _ _ _ _ point) as lL. pose proof (TS.ty_scope _ _ _ _ dC) as iC. pose proof (last_ok T E C1) as last_.
  apply eqv_ok; [exact wF| |exact last_]. assert (h : ok_tm (extend E C1) (former k ix (sub_extend L (v (len E)))) (subst_ty C (sub_extend L (v (len E))))); [|rewrite (proj1 unused) in h by (rewrite lL; exact iC); exact h].
  apply (ok_former K T _ _ _ _ _ row); [constructor; [destruct rec_typed; now constructor|exact dp]|]. constructor; [now apply wk_sub_any|].
  replace (subst_ty C1 L) with C1; [exact last_|]. symmetry. rewrite <- (proj1 (subst_ids (len E)) C1) at 2. apply (proj1 (agree_in (len E) _ _ ltac:(intros i l; now rewrite low, ids_lookup))).
  exact (TS.ty_scope _ _ _ _ rC1).
Qed.
End Recursion.

(* 3. A row of the recursion rule whose type C is displayed over a frame g : G → the first r entries of E *)
Section Framed.
Context {K : Type} (T : table K) (q : nat) (E : Ctx K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K). Local Notation E_ j := (Brep.take j E). Local Notation n := (len E).
Hypothesis wE : ok_ctx E. Hypothesis qn : q <= n.
(* the frame of C, and C over it, when the row's own premises hold *)
Definition frame_data G (g : Sub K) : Type := (ok_ctx G * ok_sub G g (E_ (sub_len g)) * (q <= sub_len g <= n))%type.
Lemma framed_data rest G g prem C : framed q E rest = Some (G, g, prem, C) -> ok_all K T prem -> frame_data G g.
Proof.
  unfold framed. destruct rest as [|D ls d|C' d|t d|s d]; try discriminate.
  - destruct ls; [|discriminate]. destruct d as [| | | |s d]; try discriminate. destruct d as [| |C' d| |]; try discriminate. destruct d; try discriminate.
    destruct (Nat.leb q (sub_len s) && Nat.leb (sub_len s) n) eqn:b; [|discriminate]. apply andb_true_iff in b as [b1 b2]. apply Nat.leb_le in b1, b2.
    intros [= <- <- <- <-] h. inversion h as [|? ? p ps]; subst. inversion p; subst. repeat split; auto.
  - destruct d; try discriminate. intros [= <- <- <- <-] _. unfold frame_data. rewrite ids_len. repeat split; try lia; [exact (wEj T E wE q)|].
    apply (more_entries T E wE); lia.
Qed.
Section Rule.
(* M over E with a point L that starts with the entries of E: Γ, σ, τ, h with (σ, 1_σ), or Γ, τ, h with [τ] *)
Context (M : Ctx K) (L : Sub K) (b : K).
Hypothesis wM : ok_ctx M. Hypothesis ext : exts E M. Hypothesis point : ok_sub E L M. Hypothesis low : forall i, i < n -> sub_lookup L i = v i.
Context (rest : Data K) (G : Ctx K) (g : Sub K) (prem : list (premise K)) (C : Ty K).
Hypothesis fr : framed q E rest = Some (G, g, prem, C). Hypothesis dp : ok_all K T prem.
Local Notation M' := (instantiate G (sub_len g) g M). Local Notation L' := (place E G g L). Local Notation E' := (instantiate G (sub_len g) g E).
Context (ix : Data K).
Hypothesis dC : ok_ty M' C.
Let m := len G + (n - sub_len g).
Theorem rule_typed : typed_row T (mk_row (is_ctx E :: prem) (extend M' (subst_ty C L')) C).
Proof.
  destruct (framed_data _ _ _ _ _ fr dp) as [[wG dg] l]. eapply (rec_typed T E'); [exact (fst (fE T E wE G g wG ltac:(lia) dg))|exact (fM T E M wM ext G g wG ltac:(lia) dg)
    |apply exts_grows, f_ext; [exact ext|lia]|exact (f_point T E M L wE wM ext point low G g wG ltac:(lia) dg)|exact dC].
Qed.
Theorem rule_beta_typed : term_rows K T b ix = Some (mk_row (is_ctx E :: prem) (extend M' (subst_ty C L')) C) ->
  typed_row T (mk_row (is_ctx E :: prem) (extend E' (subst_ty C L')) (eqv (subst_ty C L') (former b ix (sub_extend L' (v m))) (v m))).
Proof.
  intros row. destruct (framed_data _ _ _ _ _ fr dp) as [[wG dg] l]. replace m with (len E') by (rewrite instantiate_len; reflexivity).
  eapply (rec_beta_typed T E' M'); [exact (fst (fE T E wE G g wG ltac:(lia) dg))|exact (fM T E M wM ext G g wG ltac:(lia) dg)
    |apply exts_grows, f_ext; [exact ext|lia]|exact (f_point T E M L wE wM ext point low G g wG ltac:(lia) dg)|exact (f_low E L G g)|exact dC|constructor; [now constructor|exact dp]|exact row].
Qed.
End Rule.
End Framed.

(* 4. The rows of first and last structures *)
Section Rows.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (mm : Multimap.mm_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Local Notation same := (same_name K T).
Hypothesis rule : forall b ix r, st_rows st cell same mm b ix = Some r -> term_rows K T (st b) ix = Some r.
Let sound := same_name_sound K T.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation v := (@var K).
Lemma nat_rule k E C r : k = s_nat \/ k = s_nat_beta -> forall q,
  st_rows st cell same mm (mk_st k true q 0) (d_ctx E [] (d_ty C d_nil)) = Some r -> term_rows K T (st (mk_st k true q 0)) (d_ctx E [] (d_ty C d_nil)) = Some r.
Proof. intros _ q. apply rule. Qed.
Context (q : nat) (E : Ctx K).
Hypothesis wE : ok_ctx E. Hypothesis sg : any_signature st same mm q E = true.
Local Notation E_ j := (Brep.take j E). Local Notation n := (len E).
Local Notation Ty_ := (comp_ty st cell same mm q E).
Local Notation mor := (mor st cell mm T q E).
Local Notation all_act := (all_act st cell mm T q E).
Hypothesis act : all_act.
Lemma qn : q <= n. Proof. unfold any_signature in sg. apply andb_true_iff in sg as [l _]. now apply Nat.leb_le. Qed.
Lemma all_E : E_ n = E. Proof. now apply N.take_all. Qed.
Lemma good_at j : q <= j <= n -> good st cell mm T q E j. Proof. exact (good_all st cell mm T sides nat_rule q E wE sg act j). Qed.
Lemma exts_fold {B : Type} (f : B -> Ty K) l : forall F F' : Ctx K, exts F F' -> exts F (fold_left (fun G k => extend G (f k)) l F').
Proof.
  induction l as [|b l IH]; intros F F' h; [exact h|]. cbn [fold_left]. apply IH. destruct h as [l' ->]. exists (l' ++ [f b]). now rewrite fold_left_app.
Qed.
Lemma exts_own (P : Ctx K) r s F : exts P (instantiate P r s F).
Proof. induction F as [|F IH A]; cbn [instantiate]; [now exists []|]. destruct (Nat.leb _ r); [now exists []|]. destruct IH as [l ->]. exists (l ++ [subst_ty A (extend_sub s (len P) (len F - r))]). now rewrite fold_left_app. Qed.

(* (nat) and (nat-β), with a frame or without *)
Local Notation Mn := (ncx st cell same mm q E n). Local Notation Ln := (one_sub st cell same mm q E n).
Lemma nat_ctx : ok_ctx Mn. Proof. exact (fst (nat_facts st cell mm T sides nat_rule q E wE sg act qn)). Qed.
Lemma nat_point : ok_sub E Ln Mn. Proof. exact (snd (nat_facts st cell mm T sides nat_rule q E wE sg act qn)). Qed.
Lemma nat_ext : exts E Mn. Proof. unfold ncx. rewrite all_E. apply exts_fold, exts_own. Qed.
Lemma nat_low i : i < n -> sub_lookup Ln i = v i.
Proof. intros l. unfold one_sub. rewrite !look_old by (rewrite ?N.fold_sub_len, ids_len; lia). apply ids_lookup. Qed.
Theorem nat_rows_typed k rest r : k = s_nat \/ k = s_nat_beta -> st_rows st cell same mm (mk_st k true q 0) (d_ctx E [] rest) = Some r ->
  (forall G g prem C, framed q E rest = Some (G, g, prem, C) -> ok_all K T prem * ok_ty (instantiate G (sub_len g) g Mn) C) -> typed_row T r.
Proof.
  intros kk found dC. assert (e : exists G g prem C, framed q E rest = Some (G, g, prem, C)).
  { unfold st_rows in found. destruct kk as [->| ->]; cbn [s_kind s_first s_q s_i] in found; (destruct (framed q E rest) as [[[[G g] prem] C]|]; [now exists G, g, prem, C|discriminate]). }
  assert (all : forall G g prem C, framed q E rest = Some (G, g, prem, C) -> typed_row T r); [|clear -e all; destruct (framed q E rest) as [[[[G g] prem] C]|]; [exact (all G g prem C eq_refl)|exfalso; destruct e as (? & ? & ? & ? & e); discriminate]].
  intros G g prem C fr. destruct (dC G g prem C fr) as [dp dC'].
  assert (rn : forall z, st_rows st cell same mm (mk_st z true q 0) (d_ctx E [] rest) = Some r -> z = s_nat \/ z = s_nat_beta -> any_signature st same mm q E && (c_covariant st same mm (len G) (sub_len g) q E C && (Nat.eqb 0 0 && true)) = true).
  { intros z f zz. unfold st_rows in f. destruct zz as [->| ->]; cbn [s_kind s_first s_q s_i] in f; rewrite fr in f; destruct (any_signature st same mm q E && _); auto; discriminate. }
  specialize (rn k found kk).
  assert (row : st_rows st cell same mm (mk_st s_nat true q 0) (d_ctx E [] rest) = Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g Mn) (subst_ty C (place E G g Ln))) C)).
  { unfold st_rows. cbn [s_kind s_first s_q s_i]. now rewrite fr, rn. }
  assert (kk' : {k = s_nat} + {k = s_nat_beta}) by (clear -kk; destruct k; first [now left|now right|exfalso; destruct kk; discriminate]). destruct kk' as [->| ->].
  - rewrite row in found. injection found as <-. exact (rule_typed T q E wE qn Mn Ln nat_ctx nat_ext nat_point nat_low rest G g prem C fr dp dC').
  - unfold st_rows in found. cbn [s_kind s_first s_q s_i] in found. rewrite fr, rn in found. injection found as <-.
    exact (rule_beta_typed T q E wE qn Mn Ln (st (mk_st s_nat true q 0)) nat_ctx nat_ext nat_point nat_low rest G g prem C fr dp _ dC' (rule _ _ _ row)).
Qed.

(* The universal structure υ over the parameters, the generic morphism from or to it, and the lift *)
Lemma grows_take j : grows (E_ j) E.
Proof. intros i A h. pose proof (lookup_below _ _ _ h) as b. rewrite N.take_len_min in b. now rewrite N.lookup_take in h by lia. Qed.
Section Unit.
Context (first : bool).
Hypothesis sig : signature st cell same mm first q E = true.
Let sx : Data K := d_ctx E [] d_nil.
Local Notation gs := (gen_sub st first q sx E). Local Notation gen := (gen_term st first q sx E).
Local Notation src := (if first then gs else ids n). Local Notation tgt := (if first then ids n else gs).
Local Notation lift := (fun k => at_head st s_lift first q k sx (ids n)). Local Notation lcell := (fun k => at_head st s_lift_cell first q k sx (ids n)).
Local Notation u := (@uh K E q).
Lemma star_dec (A : Ty K) : {A = star} + {A <> star}. Proof. destruct A; [now left|right; discriminate..]. Qed.
Lemma own_index : structure_sig st cell same mm first q sx = Some E. Proof. unfold structure_sig, sx. now rewrite sig. Qed.
Lemma gen_look k : q <= k < n -> sub_lookup gs k = gen k.
Proof. intros l. unfold gen_sub. replace k with (sub_len (@ids K q) + (k - q)) at 1 by (rewrite ids_len; lia). rewrite look_new by lia. f_equal. lia. Qed.
Lemma gen_low k : k < q -> sub_lookup gs k = v k.
Proof. intros l. unfold gen_sub. rewrite look_old by (rewrite ids_len; lia). apply ids_lookup. Qed.
Lemma gen_part m : m <= n - q -> ok_sub (E_ q) (fold_left (fun s j => sub_extend s (gen j)) (seq q m) (ids q)) (E_ (q + m)).
Proof.
  pose proof qn as qE. induction m as [|m IH]; intros l; [rewrite Nat.add_0_r; apply (more_entries T E wE); lia|]. specialize (IH ltac:(lia)). rewrite seq_S, fold_left_app. cbn [fold_left].
  set (p := fold_left _ (seq q m) (ids q)) in *. set (k := q + m) in *. replace (q + S m) with (S k) by (unfold k; lia).
  destruct (lookup E k) as [A|] eqn:lk; [|exfalso; exact (lookup_some E k ltac:(unfold k; lia) lk)]. rewrite (Core.Desc.take_next _ _ _ lk). constructor; [exact IH|].
  pose proof (entry_ty T E wE k A lk) as dA. pose proof (ty_subst K T _ _ _ IH (ctx_scope K T _ (wEj T E wE k)) _ dA) as dB.
  assert (qk : Nat.leb q k = true) by (apply Nat.leb_le; unfold k; lia).
  destruct (star_dec A) as [->|ns].
  - unfold gen_term. rewrite lk. cbn [subst_ty]. unfold at_head. change star with (subst_ty (@star K) (ids q)).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] (E_ q) star)).
    + apply rule. unfold st_rows. cbn [s_kind s_first s_q s_i]. rewrite own_index. unfold sort_entry. now rewrite lk, qk.
    + constructor; [constructor; [apply (wEj T E wE)|constructor]|constructor; [now constructor|constructor]].
    + apply (more_entries T E wE); lia.
  - assert (e : subst_ty A p = subst_ty A gs).
    { assert (low_ : forall i, i < k -> sub_lookup p i = sub_lookup gs i).
      { intros i il. unfold gen_sub. replace (n - q) with (m + (n - q - m)) by lia. rewrite seq_app, fold_left_app. fold p. rewrite look_old; [reflexivity|].
        unfold p. rewrite N.fold_sub_len, ids_len, length_seq. exact il. }
      exact (proj1 (agree_in k _ _ low_) A (entry_in T E wE k A lk)). }
    replace (gen k) with (at_head st s_gen first q k sx (ids q)) by (unfold gen_term; rewrite lk; now destruct A). unfold at_head. rewrite <- (proj1 (subst_ids q) (subst_ty A p)).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] (E_ q) (subst_ty A p))).
    + apply rule. unfold st_rows. cbn [s_kind s_first s_q s_i]. rewrite own_index, lk. unfold op_entry. rewrite lk, qk, <- e. now destruct A.
    + constructor; [constructor; [apply (wEj T E wE)|exact dB]|constructor; [now constructor|constructor]].
    + apply (more_entries T E wE); lia.
Qed.
Lemma gen_point : ok_sub (E_ q) gs E.
Proof. pose proof (gen_part (n - q) (le_n _)) as h. pose proof qn. replace (q + (n - q)) with n in h by lia. now rewrite all_E in h. Qed.
Lemma E_id : ok_sub E (ids n) E. Proof. apply ids_into; [intros i A h; exact h|exact wE]. Qed.
Lemma gen_in_E : ok_sub E gs E.
Proof. eapply sub_grown; [exact (wEj T E wE q)| |exact gen_point|exact wE]. intros i A h. pose proof (lookup_below _ _ _ h) as b. rewrite N.take_len_min in b. now rewrite N.lookup_take in h by lia. Qed.
Lemma src_point : ok_sub E src E. Proof. pose proof gen_in_E as h. destruct first; [exact h|exact E_id]. Qed.
Lemma tgt_point : ok_sub E tgt E. Proof. pose proof gen_in_E as h. destruct first; [exact E_id|exact h]. Qed.
Lemma src_low i : i < q -> sub_lookup src i = v i. Proof. intros l. pose proof (gen_low i l) as h. destruct first; [exact h|apply ids_lookup]. Qed.
Lemma tgt_low i : i < q -> sub_lookup tgt i = v i. Proof. intros l. pose proof (gen_low i l) as h. destruct first; [apply ids_lookup|exact h]. Qed.
Lemma ends_over F j hm hc : ok_ctx F -> grows E F -> q <= j <= n ->
  (forall k, q <= k < j -> lookup E k = Some star -> ok_tm F (hm k) (arr star (sub_lookup src k) (sub_lookup tgt k))) ->
  (forall k A, q <= k < j -> lookup E k = Some A -> A <> star -> ok_tm F (hc k) (Ty_ k A src tgt hm hc)) -> mor F n j src tgt hm hc.
Proof.
  intros wF gF l a b. constructor; auto; try lia; try (rewrite all_E; apply (sub_grown T E F); auto using src_point, tgt_point); auto using src_low, tgt_low.
Qed.
Lemma step_typed F k A hm hc : ok_ctx F -> q <= k -> lookup E k = Some A -> A <> star -> mor F n k src tgt hm hc -> ok_ty F (Ty_ k A src tgt hm hc).
Proof.
  intros wF qk lk ns m. pose proof (lookup_below _ _ _ lk). apply (comp_typed st cell mm T sides nat_rule q E wE sg F n k A src tgt hm hc wF lk ns); auto.
  - apply good_at. lia. - apply act; auto. intros j l. apply good_at. lia.
Qed.
(* the lift, entry by entry *)
Lemma star_type k : lookup E k = Some star -> q <= k -> arr star (sub_lookup src k) (sub_lookup tgt k) = (if first then arr star (at_head st s_form first q k sx (ids q)) (v k) else arr star (v k) (at_head st s_form first q k sx (ids q))).
Proof. intros lk qk. pose proof (lookup_below _ _ _ lk). assert (h : sub_lookup gs k = at_head st s_form first q k sx (ids q)) by (rewrite gen_look by lia; unfold gen_term; now rewrite lk). rewrite <- h. clear h. destruct first; now rewrite ids_lookup. Qed.
Lemma star_ty_ok F k : ok_ctx F -> grows E F -> lookup E k = Some star -> ok_ty F (arr star (sub_lookup src k) (sub_lookup tgt k)).
Proof.
  intros wF gF lk. constructor; [reflexivity|constructor| |]; [pose proof src_point as d|pose proof tgt_point as d]; apply (sub_grown T E F) in d; auto; exact (var_subst K T E F _ d (ctx_scope K T _ wE) k star lk).
Qed.
Lemma lift_mor j : q <= j <= n -> mor E n j src tgt lift lcell.
Proof.
  assert (h : forall i, i <= n - q -> mor E n (q + i) src tgt lift lcell); [|intros l; specialize (h (j - q) ltac:(lia)); now replace (q + (j - q)) with j in h by lia].
  pose proof qn as qE. induction i as [|i IH]; intros l; [apply ends_over; auto; try lia; [intros ? ? x; exact x|intros; exfalso; lia..]|]. specialize (IH ltac:(lia)). set (k := q + i) in *.
  replace (q + S i) with (S k) by (unfold k; lia). apply ends_over; auto; try (unfold k in *; lia); [intros ? ? x; exact x| |].
  - intros k' kl lk. destruct (Nat.eq_dec k' k) as [->|ne]; [|apply (m_hm _ _ _ _ _ _ _ _ _ _ _ _ _ IH); [lia|exact lk]].
    pose proof (star_ty_ok E k wE (fun _ _ x => x) lk) as d. rewrite star_type in d |- * by (auto; unfold k; lia). set (R := if first then arr star _ _ else arr star _ _) in *. change (ok_tm E (former (st (mk_st s_lift first q k)) sx (ids n)) R). rewrite <- (proj1 (subst_ids n) R).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] E R)); [|constructor; [constructor; [exact wE|exact d]|constructor; [now constructor|constructor]]|exact E_id].
    apply rule. unfold st_rows. cbn [s_kind s_first s_q s_i]. rewrite own_index. unfold sort_entry. rewrite lk, (proj2 (Nat.leb_le q k)) by (unfold k; lia). reflexivity.
  - intros k' A kl lk ns. destruct (Nat.eq_dec k' k) as [->|ne]; [|apply (m_hc _ _ _ _ _ _ _ _ _ _ _ _ _ IH); [lia|exact lk|exact ns]].
    pose proof (step_typed E k A lift lcell wE ltac:(unfold k; lia) lk ns IH) as d. set (R := Ty_ k A src tgt lift lcell) in *. change (ok_tm E (former (st (mk_st s_lift_cell first q k)) sx (ids n)) R). rewrite <- (proj1 (subst_ids n) R).
    apply (ok_former K T _ _ _ (mk_row [is_ctx E] E R)); [|constructor; [constructor; [exact wE|exact d]|constructor; [now constructor|constructor]]|exact E_id].
    apply rule. unfold st_rows. cbn [s_kind s_first s_q s_i]. rewrite own_index, lk. unfold op_entry. rewrite lk, (proj2 (Nat.leb_le q k)) by (unfold k; lia). unfold R. destruct A; [contradiction|destruct first; reflexivity..].
Qed.
Lemma entry_at_ k : k < n -> {A & lookup E k = Some A}.
Proof. intros l. destruct (lookup E k) as [A|] eqn:e; [now exists A|exfalso; exact (lookup_some E k l e)]. Qed.
(* (form), (gen) and (lift) *)
Theorem form_rows_typed k i r : (k = s_form \/ k = s_gen \/ k = s_lift \/ k = s_lift_cell) -> st_rows st cell same mm (mk_st k first q i) sx = Some r -> typed_row T r.
Proof.
  intros kk found. unfold st_rows in found. cbn [s_kind s_first s_q s_i] in found. cbv zeta in found. rewrite own_index in found.
  assert (en : forall b : bool, Nat.leb q i && b = true -> q <= i) by (intros b h; apply andb_true_iff in h as [h _]; now apply Nat.leb_le).
  destruct k; try (exfalso; destruct kk as [kk|[kk|[kk|kk]]]; discriminate).
  - destruct (sort_entry q E i); [|discriminate]. injection found as <-. split; [apply (wEj T E wE)|constructor].
  - destruct (lookup E i) as [A|] eqn:lk; [|discriminate]. destruct (op_entry q E i); [|discriminate]. injection found as <-. split; [apply (wEj T E wE)|]. cbn [arity result].
    pose proof (lookup_below _ _ _ lk) as b. pose proof (entry_ty T E wE i A lk) as dA. pose proof (grown_ty T _ _ _ (wEj T E wE i) (grows_take i) dA) as dA'. exact (ty_subst K T _ _ _ gen_point (ctx_scope K T _ wE) _ dA').
  - destruct (sort_entry q E i) eqn:se; [|discriminate]. injection found as <-. unfold sort_entry in se. destruct (lookup E i) as [[| |]|] eqn:lk; rewrite ?andb_false_r in se; try discriminate.
    split; [exact wE|]. cbn [arity result]. rewrite <- star_type by (first [exact lk|exact (en _ se)]). now apply star_ty_ok.
  - destruct (lookup E i) as [A|] eqn:lk; [|discriminate]. destruct (op_entry q E i) eqn:se; [|discriminate]. injection found as <-. split; [exact wE|]. cbn [arity result].
    unfold op_entry in se. rewrite lk in se. pose proof (en _ se) as qi. pose proof (lookup_below _ _ _ lk) as b.
    assert (ns : A <> star) by (intros ->; rewrite andb_false_r in se; discriminate).
    pose proof (step_typed E i A lift lcell wE qi lk ns (lift_mor i ltac:(lia))) as h. destruct first; exact h.
Qed.
(* Γ, τ, h, entry by entry *)
Definition ent k : Ty K := match lookup E k with
    | Some star => let U := at_head st s_form first q k sx (ids q) in if first then arr star U (var k) else arr star (var k) U
    | Some A => if first then Ty_ k A gs (ids n) u u else Ty_ k A (ids n) gs u u
    | None => star end.
Definition uctx_part m : Ctx K := fold_left (fun G k => extend G (ent k)) (seq q m) E.
Lemma ucx_all : ucx st cell same mm first q sx E = uctx_part (n - q). Proof. reflexivity. Qed.
Lemma part_exts m : exts E (uctx_part m). Proof. apply exts_fold. now exists []. Qed.
Lemma ent_look m i : i < m -> lookup (uctx_part m) (n + i) = Some (ent (q + i)). Proof. intros l. unfold uctx_part. now rewrite ctx_new. Qed.
Lemma ent_star k : q <= k -> lookup E k = Some star -> ent k = arr star (sub_lookup src k) (sub_lookup tgt k).
Proof. intros qk lk. rewrite star_type by assumption. unfold ent. now rewrite lk. Qed.
Lemma ent_cell k A : lookup E k = Some A -> A <> star -> ent k = Ty_ k A src tgt u u.
Proof. intros lk ns. unfold ent. rewrite lk. destruct A; [contradiction|destruct first; reflexivity..]. Qed.
Lemma part_ok m : m <= n - q -> ok_ctx (uctx_part m) * mor (uctx_part m) n (q + m) src tgt u u.
Proof.
  pose proof qn as qE. assert (mo : forall m, m <= n - q -> ok_ctx (uctx_part m) -> mor (uctx_part m) n (q + m) src tgt u u).
  { intros i l w. apply ends_over; auto; try lia; [apply exts_grows, part_exts|..].
    - intros k kl lk. constructor. rewrite ent_look by lia. f_equal. replace (q + (k - q)) with k by lia. apply ent_star; [lia|exact lk].
    - intros k A kl lk ns. constructor. rewrite ent_look by lia. f_equal. replace (q + (k - q)) with k by lia. now apply ent_cell. }
  intros l. assert (w : ok_ctx (uctx_part m)); [|split; [exact w|now apply mo]]. induction m as [|m IH]; [exact wE|]. specialize (IH ltac:(lia)). pose proof (mo m ltac:(lia) IH) as gm.
  replace (uctx_part (S m)) with (extend (uctx_part m) (ent (q + m))) by (unfold uctx_part; now rewrite seq_S, fold_left_app). constructor; [exact IH|].
  set (k := q + m) in *. destruct (entry_at_ k ltac:(unfold k; lia)) as [A lk]. destruct (star_dec A) as [->|ns].
  - change (ok_ty (uctx_part m) (ent k)). rewrite ent_star by (first [exact lk|unfold k; lia]). apply star_ty_ok; [exact IH|apply exts_grows, part_exts|exact lk].
  - change (ok_ty (uctx_part m) (ent k)). rewrite (ent_cell k A lk ns). apply step_typed; auto. unfold k. lia.
Qed.
Lemma ucx_ok : ok_ctx (ucx st cell same mm first q sx E). Proof. exact (fst (part_ok (n - q) (le_n _))). Qed.
Lemma lift_low i : i < n -> sub_lookup (lift_sub st first q sx E) i = v i.
Proof. intros l. unfold lift_sub. cbv zeta. rewrite look_old by (rewrite ids_len; exact l). apply ids_lookup. Qed.
Theorem lift_point : ok_sub E (lift_sub st first q sx E) (ucx st cell same mm first q sx E).
Proof.
  rewrite ucx_all. unfold lift_sub. cbv zeta. set (f := fun k => match lookup E k with Some star => lift k | _ => lcell k end).
  assert (h : forall m, m <= n - q -> ok_sub E (fold_left (fun s k => sub_extend s (f k)) (seq q m) (ids n)) (uctx_part m)); [|exact (h _ (le_n _))].
  pose proof qn as qE. pose proof (lift_mor n ltac:(lia)) as lm. induction m as [|m IH]; intros l; [exact E_id|]. specialize (IH ltac:(lia)).
  replace (uctx_part (S m)) with (extend (uctx_part m) (ent (q + m))) by (unfold uctx_part; now rewrite seq_S, fold_left_app). rewrite seq_S, fold_left_app. cbn [fold_left].
  set (p := fold_left _ (seq q m) (ids n)) in *. constructor; [exact IH|]. set (k := q + m) in *.
  assert (pl : forall i, i < n -> sub_lookup p i = v i) by (intros i il; unfold p; rewrite look_old by (rewrite ids_len; exact il); apply ids_lookup).
  assert (pu : forall i, q <= i < k -> subst_tm (u i) p = f i).
  { intros i il. unfold uh. cbn [subst_tm]. replace n with (sub_len (@ids K n)) at 1 by apply ids_len. unfold p. rewrite look_new by (unfold k in il; lia). f_equal. lia. }
  assert (fix_ : forall s, ok_sub E s E -> forall i, i < n -> sub_lookup (compose s p) i = sub_lookup s i).
  { intros s ds i il. pose proof (TS.sub_scope _ _ _ _ _ ds) as [si ls]. rewrite lookup_compose by lia. apply (proj1 (proj2 fixes)). intros j ij. apply pl.
    pose proof (lookup_scope s n i si ltac:(lia)) as h. apply (proj1 (proj2 (vars_below (K := K)))) in h. rewrite Forall_forall in h. now apply h. }
  destruct (entry_at_ k ltac:(unfold k; lia)) as [A lk]. change (ok_tm E (f k) (subst_ty (ent k) p)). destruct (star_dec A) as [->|ns].
  - assert (kn : k < n) by (unfold k; lia). rewrite ent_star by (first [exact lk|unfold k; lia]). cbn [subst_ty].
    rewrite <- !lookup_compose by (rewrite ?(sub_length _ _ _ _ src_point), ?(sub_length _ _ _ _ tgt_point); exact kn). rewrite !fix_ by auto using src_point, tgt_point.
    unfold f. rewrite lk. apply (m_hm _ _ _ _ _ _ _ _ _ _ _ _ _ lm); [unfold k; lia|exact lk].
  - assert (kn : k < n) by (unfold k; lia). assert (qk : q <= k) by (unfold k; lia). rewrite (ent_cell k A lk ns). replace (f k) with (lcell k) by (unfold f; rewrite lk; now destruct A).
    rewrite (comp_ty_subst st cell same mm sound q k E A src tgt u u (ctx_scope K T _ wE) qk (entry_in T E wE k A lk) ltac:(rewrite (sub_length _ _ _ _ src_point); exact kn) ltac:(rewrite (sub_length _ _ _ _ tgt_point); exact kn)
      p f f (fun i il => pl i (Nat.lt_trans _ _ _ (Nat.lt_le_trans _ _ _ il qk) kn)) pu pu).
    rewrite (Ty_agree st cell mm T q E wE k A (compose src p) src (compose tgt p) tgt f lift f lcell qk lk); [apply (m_hc _ _ _ _ _ _ _ _ _ _ _ _ _ lm); [lia|exact lk|exact ns]|..].
    + intros i il. apply fix_; [exact src_point|lia].
    + intros i il. apply fix_; [exact tgt_point|lia].
    + intros i il e. unfold f. now rewrite e.
    + intros i il e. unfold f. destruct (lookup E i) as [[| |]|]; congruence.
Qed.
Theorem unit_rows_typed k rest r : k = s_unit \/ k = s_unit_beta -> st_rows st cell same mm (mk_st k first q 0) (d_ctx E [] rest) = Some r ->
  (forall G g prem C, framed q E rest = Some (G, g, prem, C) -> ok_all K T prem * ok_ty (instantiate G (sub_len g) g (ucx st cell same mm first q sx E)) C) -> typed_row T r.
Proof.
  intros kk found dC. pose proof own_index as ow. unfold sx in ow.
  assert (e : exists G g prem C, framed q E rest = Some (G, g, prem, C)).
  { unfold st_rows in found. destruct kk as [->| ->]; cbn [s_kind s_first s_q s_i] in found; cbv zeta in found; rewrite ow in found; (destruct (framed q E rest) as [[[[G g] prem] C]|]; [now exists G, g, prem, C|discriminate]). }
  assert (all : forall G g prem C, framed q E rest = Some (G, g, prem, C) -> typed_row T r); [|clear -e all; destruct (framed q E rest) as [[[[G g] prem] C]|]; [exact (all G g prem C eq_refl)|exfalso; destruct e as (? & ? & ? & ? & e); discriminate]].
  intros G g prem C fr. destruct (dC G g prem C fr) as [dp dC'].
  assert (row : st_rows st cell same mm (mk_st s_unit first q 0) (d_ctx E [] rest) = Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ucx st cell same mm first q sx E)) (subst_ty C (place E G g (lift_sub st first q sx E)))) C)).
  { unfold st_rows. cbn [s_kind s_first s_q s_i]. cbv zeta. rewrite ow, fr. reflexivity. }
  assert (kk' : {k = s_unit} + {k = s_unit_beta}) by (clear -kk; destruct k; first [now left|now right|exfalso; destruct kk; discriminate]). destruct kk' as [->| ->].
  - rewrite row in found. injection found as <-. exact (rule_typed T q E wE qn _ _ ucx_ok (part_exts _) lift_point lift_low rest G g prem C fr dp dC').
  - unfold st_rows in found. cbn [s_kind s_first s_q s_i] in found. cbv zeta in found. rewrite ow, fr in found. cbn [Nat.eqb] in found. injection found as <-.
    exact (rule_beta_typed T q E wE qn _ _ (st (mk_st s_unit first q 0)) ucx_ok (part_exts _) lift_point lift_low rest G g prem C fr dp _ dC' (rule _ _ _ row)).
Qed.
End Unit.
End Rows.

(* 5. The kernel. Its rows at an index that shows no data are these (Core/GrpdNatural.v, [grpd_plain]). A source that is a
   list ⟪T₁ … Tₙ⟫ with a carrier or another entry of E in it is left out: [no_lists] is a test on the signature *)
Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation T := (kernel eq_name eq_sound).
Local Abbreviation same := (same_head eq_name).
Local Abbreviation mm := (Kernel.multimap (N := N)).
Lemma kernel_plain b ix r : st_rows structure Kernel.rule same mm b ix = Some r -> term_rows H T (structure b) ix = Some r.
Proof.
  intros h. cbn [term_rows T kernel kernel_rows]. destruct (shows_data ix) eqn:d; [now rewrite (st_with_data eq_name b ix d) in h|]. now rewrite (grpd_plain eq_name b ix d).
Qed.
Definition no_lists q (E : Ctx H) : bool :=
  forallb (fun e => match lookup E e with Some A => match cshape_of A with Some (c_op Sr _) | Some (c_cells _ Sr _) => match classify structure same mm q E Sr with Some _ => true | None => false end | _ => true end | None => true end) (seq q (len E - q)).
Section At.
Context (q : nat) (E : Ctx H).
Hypothesis wE : ok_ctx H T E. Hypothesis nl : no_lists q E = true.
Lemma kernel_act : any_signature structure same mm q E = true -> all_act structure Kernel.rule mm T q E.
Proof.
  intros sg. apply (direct_all structure Kernel.rule mm T (kernel_writes eq_name eq_sound) (kernel_name_refl eq_name eq_sound eq_refl_) (kernel_sides eq_name eq_sound) (nat_rule structure Kernel.rule mm T kernel_plain) q E wE sg).
  intros e A qe lk. unfold direct. unfold no_lists in nl. rewrite forallb_forall in nl. pose proof (lookup_below _ _ _ lk) as b. specialize (nl e ltac:(apply in_seq; lia)). rewrite lk in nl.
  destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; auto; intros c; change (classify structure (same_name H T) mm q E Sr) with (classify structure same mm q E Sr) in c; rewrite c in nl; discriminate.
Qed.
(* a row of (nat) is there only when E passes [any_signature], the other rows only when it passes [signature] *)
Lemma any_of k rest r : k = s_nat \/ k = s_nat_beta -> st_rows structure Kernel.rule same mm (mk_st k true q 0) (d_ctx E [] rest) = Some r -> any_signature structure same mm q E = true.
Proof.
  intros kk h. destruct (any_signature structure same mm q E) eqn:s; [reflexivity|exfalso].
  destruct k; try (exfalso; destruct kk; discriminate); unfold st_rows in h; cbn [s_kind s_first s_q s_i] in h; destruct (framed q E rest) as [[[[? ?] ?] ?]|]; try discriminate; rewrite s in h; discriminate.
Qed.
Lemma sig_of first k i rest r : (k = s_unit \/ k = s_unit_beta) \/ rest = d_nil /\ (k = s_form \/ k = s_gen \/ k = s_lift \/ k = s_lift_cell) ->
  st_rows structure Kernel.rule same mm (mk_st k first q i) (d_ctx E [] rest) = Some r -> signature structure Kernel.rule same mm first q E = true.
Proof.
  intros kk h. destruct (signature structure Kernel.rule same mm first q E) eqn:s; [reflexivity|exfalso].
  destruct k; try (exfalso; intuition discriminate); try (destruct kk as [[e|e]|[-> _]]; try discriminate e);
    unfold st_rows in h; cbn [s_kind s_first s_q s_i] in h; cbv zeta in h; unfold structure_sig in h; rewrite s in h; discriminate.
Qed.
Theorem kernel_nat_typed k rest r : k = s_nat \/ k = s_nat_beta -> st_rows structure Kernel.rule same mm (mk_st k true q 0) (d_ctx E [] rest) = Some r ->
  (forall G g prem C, framed q E rest = Some (G, g, prem, C) -> ok_all H T prem * ok_ty H T (instantiate G (sub_len g) g (ncx structure Kernel.rule same mm q E (len E))) C) -> typed_row T r.
Proof. intros kk h. pose proof (any_of k rest r kk h) as sg. exact (nat_rows_typed structure Kernel.rule mm T (kernel_sides eq_name eq_sound) kernel_plain q E wE sg (kernel_act sg) k rest r kk h). Qed.
Theorem kernel_form_typed first k i r : (k = s_form \/ k = s_gen \/ k = s_lift \/ k = s_lift_cell) ->
  st_rows structure Kernel.rule same mm (mk_st k first q i) (d_ctx E [] d_nil) = Some r -> typed_row T r.
Proof.
  intros kk h. pose proof (sig_of first k i d_nil r (or_intror (conj eq_refl kk)) h) as sig. pose proof (N.signature_any structure Kernel.rule same mm first q E sig) as sg.
  exact (form_rows_typed structure Kernel.rule mm T (kernel_sides eq_name eq_sound) kernel_plain q E wE sg (kernel_act sg) first sig k i r kk h).
Qed.
Theorem kernel_unit_typed first k rest r : k = s_unit \/ k = s_unit_beta -> st_rows structure Kernel.rule same mm (mk_st k first q 0) (d_ctx E [] rest) = Some r ->
  (forall G g prem C, framed q E rest = Some (G, g, prem, C) -> ok_all H T prem * ok_ty H T (instantiate G (sub_len g) g (ucx structure Kernel.rule same mm first q (d_ctx E [] d_nil) E)) C) -> typed_row T r.
Proof.
  intros kk h. pose proof (sig_of first k 0 rest r (or_introl kk) h) as sig. pose proof (N.signature_any structure Kernel.rule same mm first q E sig) as sg.
  exact (unit_rows_typed structure Kernel.rule mm T (kernel_sides eq_name eq_sound) kernel_plain q E wE sg (kernel_act sg) first sig k rest r kk h).
Qed.
End At.
End Kernel.
Print Assumptions kernel_nat_typed. Print Assumptions kernel_form_typed. Print Assumptions kernel_unit_typed.
