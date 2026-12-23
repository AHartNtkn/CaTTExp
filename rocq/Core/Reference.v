(* The rows of Core/Cells.v against the reference rules of Equiv/Rules.v.

   Core/CellsTyped.v shows each reference rule for the terms of the table. Here
   is the other direction: a derivation in the table with exactly these rows
   gives a derivation in Equiv/Rules.v, for any side conditions. The map forgets
   the generic type in refl, the boundary in (path), and the label lists, none of
   which the reference records. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Equiv.Syntax Equiv.Rules Equiv.Subst.
Module E := CaTTExp.Equiv.Syntax.
Module R := CaTTExp.Equiv.Rules.
Module S := CaTTExp.Equiv.Subst.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped.
Import ListNotations.

Local Notation K := cell_name.
(* An index or an argument list of another shape is sent to a closed term. No row accepts one. *)
Definition none : E.Tm := E.coh E.empty E.star E.sub_empty.
Fixpoint f_ty (A : Ty K) : E.Ty := match A with
  | star | tformer _ _ _ => E.star
  | arr B t u => E.arr (f_ty B) (f_tm t) (f_tm u) | eqv B t u => E.eqv (f_ty B) (f_tm t) (f_tm u) end
with f_tm (t : Tm K) : E.Tm := match t with
  | var i => E.var i
  | coh D A s => E.coh (f_ctx D) (f_ty A) (f_sub s)
  | former refl_name _ (sub_extend _ a) => E.refl (f_tm a)
  | former (ind_name false) (d_ctx P _ (d_ty B (d_tm a (d_ty A _)))) (sub_extend (sub_extend (sub_extend s d) b) c) =>
      E.ind (f_ctx P) (f_ty B) (f_tm a) (f_ty A) (f_sub s) (f_tm d) (f_tm b) (f_tm c)
  | former (ind_name true) (d_ctx P _ (d_ty B (d_tm a (d_ty A _)))) (sub_extend s d) =>
      E.ind_comp (f_ctx P) (f_ty B) (f_tm a) (f_ty A) (f_sub s) (f_tm d)
  | former (data_name co) _ (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend _ t) s) s') l) r) =>
      (if co then E.path_co else E.path) (f_tm t) (E.wdata (f_tm s) (f_tm s') (f_tm l) (f_tm r))
  | former (cohs_name co) (d_ctx D _ (d_ty A _)) s =>
      (if co then E.path_co else E.path) (E.coh (f_ctx D) (f_ty A) (f_sub s)) E.wcoh
  | former _ _ _ => none end
with f_ctx (G : Ctx K) : E.Ctx := match G with empty => E.empty | extend G A => E.extend (f_ctx G) (f_ty A) end
with f_sub (s : Sub K) : E.Sub := match s with sub_empty => E.sub_empty | sub_extend s t => E.sub_extend (f_sub s) (f_tm t) end.

Lemma f_len G : E.len (f_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Lemma f_sub_len s : E.sub_len (f_sub s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma f_lookup G i A : lookup G i = Some A -> E.lookup (f_ctx G) i = Some (f_ty A).
Proof. induction G as [|G IH B]; cbn; [discriminate|]. rewrite f_len. destruct (Nat.eqb i (len G)); [now intros [= <-]|exact IH]. Qed.
Lemma f_at s i : f_tm (sub_lookup s i) = E.sub_lookup (f_sub s) i.
Proof. induction s as [|s IH t]; cbn; [reflexivity|]. rewrite f_sub_len. now destruct (Nat.eqb i (sub_len s)). Qed.
Lemma f_ids n : f_sub (ids n) = E.id_sub_n n. Proof. induction n; cbn; congruence. Qed.

(* It respects substitution. *)
Fixpoint f_subst_tm (t : Tm K) s {struct t} : f_tm (subst_tm t s) = E.subst_tm (f_tm t) (f_sub s)
with f_compose (r : Sub K) s {struct r} : f_sub (compose r s) = E.compose (f_sub r) (f_sub s).
Proof.
  - destruct t as [i|D A r|k ix r]; cbn [subst_tm f_tm E.subst_tm].
    + apply f_at.
    + now rewrite f_compose.
    + destruct k as [|[]|co|co].
      * destruct r as [|r a]; cbn; [reflexivity|]. now rewrite f_subst_tm.
      * destruct ix as [|P ms [| |B [| | |a [| |A ?|? ?|? ?]|]|? ?|? ?]|? ?|? ?|? ?]; try reflexivity.
        destruct r as [|r e]; cbn; [reflexivity|]. now rewrite f_subst_tm, f_compose.
      * destruct ix as [|P ms [| |B [| | |a [| |A ?|? ?|? ?]|]|? ?|? ?]|? ?|? ?|? ?]; try reflexivity.
        destruct r as [|[|[|r e] b] c]; cbn; try reflexivity. now rewrite !f_subst_tm, f_compose.
      * destruct r as [|[|[|[|[|r t] u] u'] l] m]; cbn; try reflexivity. destruct co; cbn; now rewrite !f_subst_tm.
      * destruct ix as [|D ms [| |A ?|? ?|? ?]|? ?|? ?|? ?]; try reflexivity. destruct co; cbn; now rewrite f_compose.
  - destruct r as [|r t]; cbn; [reflexivity|]. now rewrite f_subst_tm, f_compose.
Qed.
Lemma f_subst A s : f_ty (subst_ty A s) = E.subst_ty (f_ty A) (f_sub s).
Proof. induction A as [|B IH t u|B IH t u|k ix r]; cbn; rewrite ?IH, ?f_subst_tm; reflexivity. Qed.

(* Spheres, composites, units and |c| at → types *)
Lemma f_sphere A : all_arrows A = true -> R.sphere (f_ty A) = (f_ctx (poles A), f_ty (generic A), f_sub (boundary A)).
Proof.
  unfold poles, generic, boundary. induction A as [|B IH t u|B IH t u|k ix s]; cbn; try discriminate; [reflexivity|].
  intros below. rewrite (IH below). destruct (sphere B) as [[P H] s]. cbn. now rewrite f_len.
Qed.
Lemma f_then A x y z p q : all_arrows A = true ->
  f_tm (then_ A x y z p q) = R.comp (f_ty A) (f_tm x) (f_tm y) (f_tm z) (f_tm p) (f_tm q).
Proof.
  intros below. unfold R.comp, R.comp_ctx. rewrite (f_sphere A below), f_len. unfold then_, then_ctx. cbn.
  now replace (len (poles A) + 3) with (S (S (S (len (poles A))))) by lia.
Qed.
Lemma f_unit A x : all_arrows A = true -> f_tm (unit_ A x) = R.unit (f_ty A) (f_tm x).
Proof. intros below. unfold R.unit, R.unit_ctx. now rewrite (f_sphere A below), f_len. Qed.
Local Notation c_ := (fun c : cell_name => c).
Lemma f_bar A a b c : all_arrows A = true -> f_tm (bar c_ A a b c) = R.bar (f_ty A) (f_tm a) (f_tm b) (f_tm c).
Proof. intros below. unfold R.bar. rewrite (f_sphere A below), f_len, <- f_unit by exact below. reflexivity. Qed.

Lemma f_pure : (forall A, pure_ty A = true -> R.pure_ty (f_ty A) = true) /\ (forall t : Tm K, pure_tm t = true -> R.pure_tm (f_tm t) = true) /\
  (forall G, pure_ctx G = true -> R.pure_ctx (f_ctx G) = true) /\ (forall s : Sub K, pure_sub s = true -> R.pure_sub (f_sub s) = true).
Proof.
  assert (tms : forall t : Tm K, pure_tm t = true -> R.pure_tm (f_tm t) = true).
  { fix one 1. intros [i|D A s|k ix s]; cbn; try discriminate; [reflexivity|]. revert s. fix many 1.
    intros [|s t]; cbn; [reflexivity|]. intros [a b]%andb_true_iff. now rewrite (many s a), (one t b). }
  assert (tys : forall A : Ty K, pure_ty A = true -> R.pure_ty (f_ty A) = true).
  { induction A; cbn; try discriminate; [reflexivity|]. intros h. parts. rewrite IHA, !tms; auto. }
  repeat split; auto.
  - induction G; cbn; [reflexivity|]. intros h. parts. now rewrite IHG, tys.
  - induction s; cbn; [reflexivity|]. intros h. parts. now rewrite IHs, tms.
Qed.

Section Forget.
Context (eqv_coh : bool) (coh_case op_case : E.Ctx -> E.Ty -> E.Tm -> E.Tm -> bool) (pasting : E.Ctx -> bool).
Definition reference_table : table K := {|
  term_rows := cell_rows c_ cell_name_eqb (fun D A t u => coh_case (f_ctx D) (f_ty A) (f_tm t) (f_tm u));
  type_rows := fun _ _ => None; same_name := cell_name_eqb; same_name_sound := cell_name_eqb_sound;
  Typing.pasting := fun D => pasting (f_ctx D);
  coherence_case := fun D A t u => coh_case (f_ctx D) (f_ty A) (f_tm t) (f_tm u);
  operation_case := fun D A t u => op_case (f_ctx D) (f_ty A) (f_tm t) (f_tm u) |}.
Local Notation T := reference_table.
Local Notation wf_ctx := (R.wf_ctx eqv_coh coh_case op_case pasting).
Local Notation wf_ty := (R.wf_ty eqv_coh coh_case op_case pasting).
Local Notation has_ty := (R.has_ty eqv_coh coh_case op_case pasting).
Local Notation wf_sub := (R.wf_sub eqv_coh coh_case op_case pasting).
Definition f_premise (p : premise K) : Prop := match p with
  | is_ctx D => wf_ctx (f_ctx D) | is_ty D A => wf_ctx (f_ctx D) /\ wf_ty (f_ctx D) (f_ty A)
  | is_tm D t A => wf_ctx (f_ctx D) /\ has_ty (f_ctx D) (f_tm t) (f_ty A)
  | is_sub D s E => wf_ctx (f_ctx D) /\ wf_sub (f_ctx D) (f_sub s) (f_ctx E) end.

Lemma f_has_arrows (A : Ty K) : has_arrows A = true -> R.arrow_base (f_ty A) = true. Proof. now destruct A. Qed.
Lemma f_is_star (A : Ty K) : of_cells A = true -> is_star A = false -> R.is_star (f_ty A) = false. Proof. now destruct A. Qed.

Scheme ctx_m := Minimality for ok_ctx Sort Prop with ty_m := Minimality for ok_ty Sort Prop with tm_m := Minimality for ok_tm Sort Prop
with sub_m := Minimality for ok_sub Sort Prop with premise_m := Minimality for ok_premise Sort Prop with all_m := Minimality for ok_all Sort Prop.
Definition arrows (A : Ty K) : Prop := of_cells A = true /\ (has_arrows A = true -> all_arrows A = true).
Lemma has_star A t u : arrows A -> has_arrows A = true -> arrows (arr A t u).
Proof. intros [_ a] h. split; [reflexivity|]. intros _. exact (a h). Qed.

Lemma identity_ok G : wf_ctx (f_ctx G) -> wf_sub (f_ctx G) (f_sub (ids (len G))) (f_ctx G).
Proof. intros wf. rewrite f_ids, <- f_len. exact (S.id_sub_ok _ _ _ _ _ wf). Qed.
Lemma wider G s D A : wf_sub (f_ctx G) (f_sub s) D -> wf_sub (f_ctx (extend G A)) (f_sub s) D.
Proof. intros d. cbn [f_ctx]. now apply (proj2 (proj2 (proj2 (proj2 (S.weakening eqv_coh coh_case op_case pasting))))). Qed.
Ltac by_lookup := constructor; apply f_lookup; cbn [lookup len]; decide_eqs; reflexivity.
Lemma f_motive P B a : f_ctx (motive_ctx P B a) = R.motive_ctx (f_ctx P) (f_ty B) (f_tm a).
Proof. unfold motive_ctx, R.motive_ctx. cbn. now rewrite f_len. Qed.
Lemma f_same A n : f_ty (subst_ty A (ids n)) = f_ty A. Proof. now rewrite (proj1 (subst_ids _)). Qed.

(* A row at the variables of its arity *)
Lemma at_variables k ix r : term_rows K T k ix = Some r -> Forall f_premise (given r) ->
  (forall D A, In (is_ty D A) (premises r) -> arrows A) ->
  has_ty (f_ctx (arity r)) (f_tm (former k ix (ids (len (arity r))))) (f_ty (result r)).
Proof.
  intros found all shapes. unfold given in all. destruct (Forall_inv all) as [wfA wfR]. pose proof (Forall_inv_tail all) as rest.
  destruct k as [|co|co|co]; cbn [term_rows reference_table cell_rows] in found.
  - (* refl *)
    destruct ix as [| |H []| |]; try discriminate. destruct (eqb_ty K cell_name_eqb (generic H) H); [|discriminate]. injection found as <-.
    cbn [arity result len ids f_tm f_ty]. constructor. by_lookup.
  - (* induction and its computation cell *)
    destruct ix as [|P [] [| |B [| | |a [| |A []| |]|]| |]| | |]; try discriminate.
    destruct (is_star A || negb (of_cells B)) eqn:e; [discriminate|]. apply orb_false_iff in e as [proper cellsB].
    assert (same : f_ty (at_base c_ P B a A) = E.subst_ty (f_ty A) (E.sub_extend (E.sub_extend (f_sub (ids (len P)))
      (E.subst_tm (f_tm a) (f_sub (ids (len P))))) (E.refl (E.subst_tm (f_tm a) (f_sub (ids (len P))))))).
    { unfold at_base. rewrite f_subst, <- f_subst_tm, (proj1 (proj2 (subst_ids _))). reflexivity. }
    assert (proper' : of_cells A = true -> R.is_star (f_ty A) = false) by (intros c; now apply f_is_star).
    destruct co.
    + destruct (of_cells A) eqn:cells; [|discriminate]. injection found as <-. cbn [arity result premises] in *.
      destruct (Forall_inv rest) as [wfP wfB]. pose proof (Forall_inv_tail rest) as rest1.
      destruct (Forall_inv rest1) as [_ da]. destruct (Forall_inv (Forall_inv_tail rest1)) as [_ motive].
      rewrite f_motive in motive. pose proof (wider _ _ _ (at_base c_ P B a A) (identity_ok P wfP)) as args.
      cbn [len ids f_tm f_ty]. rewrite same.
      replace (f_tm (ind c_ P B a A (ids (len P)) (var (len P)) a (refl c_ B a))) with
        (E.ind (f_ctx P) (f_ty B) (f_tm a) (f_ty A) (f_sub (ids (len P))) (E.var (len P)) (E.subst_tm (f_tm a) (f_sub (ids (len P))))
          (E.refl (E.subst_tm (f_tm a) (f_sub (ids (len P)))))) by (rewrite <- f_subst_tm, (proj1 (proj2 (subst_ids _))); reflexivity).
      apply R.ty_ind_comp; auto. rewrite <- same. by_lookup.
    + injection found as <-. cbn [arity result premises] in *.
      destruct (Forall_inv rest) as [wfP wfB]. pose proof (Forall_inv_tail rest) as rest1.
      destruct (Forall_inv rest1) as [_ da]. destruct (Forall_inv (Forall_inv_tail rest1)) as [_ motive].
      rewrite f_motive in motive. pose proof (identity_ok P wfP) as args.
      rewrite f_subst. cbn [len ids f_tm f_sub]. replace (len P + 1) with (S (len P)) by lia. replace (len P + 2) with (S (S (len P))) by lia.
      apply R.ty_ind; auto.
      * apply proper'. exact (proj1 (shapes _ _ (or_intror (or_intror (or_introl eq_refl))))).
      * now apply wider, wider, wider.
      * rewrite <- same. by_lookup.
      * rewrite <- f_subst, f_same. by_lookup.
      * rewrite <- f_subst, <- f_subst_tm, f_same, (proj1 (proj2 (subst_ids _))).
        change (E.eqv (f_ty B) (f_tm a) (E.var (S (len P)))) with (f_ty (eqv B a (var (S (len P))))).
        constructor. apply f_lookup. cbn [lookup len]. decide_eqs. now replace (len P + 1) with (S (len P)) by lia.
  - (* inverse data *)
    destruct ix as [| |H []| |]; try discriminate. destruct (eqb_ty K cell_name_eqb (generic H) H && has_arrows H) eqn:e; [|discriminate].
    apply andb_true_iff in e as [_ shape]. injection found as <-. cbn [premises] in *.
    pose proof (proj2 (shapes _ _ (or_introl eq_refl)) shape) as below. set (n := len (poles H)) in *.
    assert (at_ : f_tm (former (data_name co) (d_ty H d_nil) (ids (len (data_ctx H)))) =
      (if co then E.path_co else E.path) (E.var (n + 2)) (E.wdata (E.var (n + 3)) (E.var (n + 4)) (E.var (n + 5)) (E.var (n + 6)))).
    { cbn. fold n. replace (n + 2) with (S (S n)) by lia. replace (n + 3) with (S (S (S n))) by lia.
      replace (n + 4) with (S (S (S (S n)))) by lia. replace (n + 5) with (S (S (S (S (S n))))) by lia.
      now replace (n + 6) with (S (S (S (S (S (S n)))))) by lia. }
    cbn [arity]. rewrite at_.
    assert (t : has_ty (f_ctx (data_ctx H)) (E.var (n + 2)) (E.arr (f_ty H) (E.var n) (E.var (n + 1)))).
    { change (E.arr (f_ty H) (E.var n) (E.var (n + 1))) with (f_ty (arr H (var n) (var (n + 1)))).
      constructor. apply f_lookup. unfold data_ctx. cbn [lookup len]. fold n. decide_eqs. reflexivity. }
    assert (w : R.wit_ok eqv_coh coh_case op_case pasting (f_ctx (data_ctx H)) (E.var (n + 2)) (f_ty H) (E.var n) (E.var (n + 1))
      (E.wdata (E.var (n + 3)) (E.var (n + 4)) (E.var (n + 5)) (E.var (n + 6)))).
    { constructor.
      1,2: change (E.arr (f_ty H) (E.var (n + 1)) (E.var n)) with (f_ty (arr H (var (n + 1)) (var n))).
      3: change (E.var (n + 1)) with (f_tm (var (n + 1))); change (E.var n) with (f_tm (var n)); change (E.var (n + 2)) with (f_tm (var (n + 2)));
         change (E.var (n + 3)) with (f_tm (var (n + 3))); rewrite <- f_then, <- f_unit by exact below;
         match goal with |- has_ty _ _ (E.eqv (E.arr ?X (f_tm ?u) (f_tm ?v)) (f_tm ?p) (f_tm ?q)) =>
           change (E.eqv (E.arr X (f_tm u) (f_tm v)) (f_tm p) (f_tm q)) with (f_ty (eqv (arr H u v) p q)) end.
      4: change (E.var (n + 1)) with (f_tm (var (n + 1))); change (E.var n) with (f_tm (var n)); change (E.var (n + 2)) with (f_tm (var (n + 2)));
         change (E.var (n + 4)) with (f_tm (var (n + 4))); rewrite <- f_then, <- f_unit by exact below;
         match goal with |- has_ty _ _ (E.eqv (E.arr ?X (f_tm ?u) (f_tm ?v)) (f_tm ?p) (f_tm ?q)) =>
           change (E.eqv (E.arr X (f_tm u) (f_tm v)) (f_tm p) (f_tm q)) with (f_ty (eqv (arr H u v) p q)) end.
      all: constructor; apply f_lookup; unfold data_ctx; cbn [lookup len]; fold n; decide_eqs; reflexivity. }
    destruct co; cbn [result f_ty f_tm]; [|now apply R.ty_path].
    rewrite (f_bar H _ _ _ below). replace (f_tm (former (data_name false) (d_ty H d_nil) (ids (n + 7)))) with
      (E.path (E.var (n + 2)) (E.wdata (E.var (n + 3)) (E.var (n + 4)) (E.var (n + 5)) (E.var (n + 6)))); [now apply R.ty_path_co|].
    replace (n + 7) with (S (S (S (S (S (S (S n))))))) by lia. cbn. replace (n + 2) with (S (S n)) by lia. replace (n + 3) with (S (S (S n))) by lia.
    replace (n + 4) with (S (S (S (S n)))) by lia. replace (n + 5) with (S (S (S (S (S n))))) by lia.
    now replace (n + 6) with (S (S (S (S (S (S n)))))) by lia.
  - (* coherences *)
    destruct ix as [|D [] [| |[|B t u| |] []| |]| | |]; try discriminate.
    match type of found with (if ?c then _ else _) = _ => destruct c eqn:case; [|discriminate] end. injection found as <-. cbn [arity result premises] in *.
    destruct (Forall_inv rest) as [wfD wfB]. destruct (Forall_inv (Forall_inv_tail rest)) as [_ dt].
    assert (below : co = true -> all_arrows B = true).
    { intros _. apply (proj2 (shapes _ _ (or_introl eq_refl))). cbn in wfB, wfR.
      inversion dt as [| ? ? ? ? _ _ _ whole _ _| | | | |]; subst. inversion whole as [|? ? ? ? base wfB' _ _|]; subst.
      pose proof (proj1 (shapes _ _ (or_introl eq_refl))) as cells. destruct B; cbn in *; congruence. }
    destruct co; cbn [f_ty]; [rewrite f_bar by (now apply below); apply R.ty_path_co|apply R.ty_path];
      first [exact dt|now constructor].
Qed.
Lemma row_typed k ix r G s : term_rows K T k ix = Some r -> Forall f_premise (given r) ->
  (forall D A, In (is_ty D A) (premises r) -> arrows A) -> wf_sub G (f_sub s) (f_ctx (arity r)) ->
  has_ty G (f_tm (former k ix s)) (f_ty (subst_ty (result r) s)).
Proof.
  intros found all shapes args. pose proof (at_variables k ix r found all shapes) as here. destruct (Forall_inv all) as [wf _].
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (S.typing_scoped _ _ _ _)))) _ _ _ args)) as length. rewrite f_len, f_sub_len in length.
  pose proof (proj1 (proj2 (proj2 (S.substitution _ _ _ _))) _ _ _ here _ _ wf args) as moved.
  replace (former k ix s) with (subst_tm (former k ix (ids (len (arity r)))) s) by (cbn [subst_tm]; now rewrite <- length, compose_ids).
  rewrite f_subst_tm, f_subst. exact moved.
Qed.
Theorem forget :
  (forall G, ok_ctx K T G -> wf_ctx (f_ctx G)) /\ (forall G A, ok_ty K T G A -> wf_ty (f_ctx G) (f_ty A) /\ arrows A) /\
  (forall G t A, ok_tm K T G t A -> has_ty (f_ctx G) (f_tm t) (f_ty A)) /\
  (forall G s D, ok_sub K T G s D -> wf_sub (f_ctx G) (f_sub s) (f_ctx D)).
Proof.
  set (PC := fun G => wf_ctx (f_ctx G)). set (PY := fun G A => wf_ty (f_ctx G) (f_ty A) /\ arrows A).
  set (PT := fun G t A => has_ty (f_ctx G) (f_tm t) (f_ty A)). set (PS := fun G s D => wf_sub (f_ctx G) (f_sub s) (f_ctx D)).
  set (PP := fun p => f_premise p /\ forall D A, p = is_ty D A -> arrows A). set (PA := Forall PP).
  assert (all : (forall G, ok_ctx K T G -> PC G) /\ (forall G A, ok_ty K T G A -> PY G A) /\ (forall G t A, ok_tm K T G t A -> PT G t A) /\
    (forall G s D, ok_sub K T G s D -> PS G s D)); [|exact all].
  assert (h1 : PC empty) by constructor.
  assert (h2 : forall G A, ok_ctx K T G -> PC G -> ok_ty K T G A -> PY G A -> PC (extend G A)) by (intros G A _ a _ [b _]; now constructor).
  assert (h3 : forall G, PY G star) by (intros G; split; [constructor|now split]).
  assert (h4 : forall G A t u, has_arrows A = true -> ok_ty K T G A -> PY G A -> ok_tm K T G t A -> PT G t A -> ok_tm K T G u A -> PT G u A ->
    PY G (arr A t u)).
  { intros G A t u h _ [a b] _ c _ d. split; [constructor; auto; now apply f_has_arrows|now apply has_star]. }
  assert (h5 : forall G A t u, of_cells A = true -> ok_ty K T G A -> PY G A -> ok_tm K T G t A -> PT G t A -> ok_tm K T G u A -> PT G u A ->
    PY G (eqv A t u)) by (intros G A t u _ _ [a _] _ c _ d; split; [now constructor|split; [reflexivity|discriminate]]).
  assert (h6 : forall G k ix r s, type_rows K T k ix = Some r -> ok_all K T (type_given r) -> PA (type_given r) ->
    ok_sub K T G s (type_arity r) -> PS G s (type_arity r) -> PY G (tformer k ix s)) by discriminate.
  assert (h7 : forall G i A, lookup G i = Some A -> PT G (var i) A) by (intros G i A found; constructor; now apply f_lookup).
  assert (h8 : forall G D A t u s, Typing.pasting K T D = true -> pure_ctx D = true -> pure_ty (arr A t u) = true ->
    coherence_case K T D A t u || operation_case K T D A t u = true -> ok_ctx K T D -> PC D -> ok_ty K T D (arr A t u) -> PY D (arr A t u) ->
    ok_sub K T G s D -> PS G s D -> PT G (coh D (arr A t u) s) (subst_ty (arr A t u) s)).
  { intros G D A t u s ps pc pt side _ a _ [b _] _ c. unfold PT. rewrite f_subst. constructor; auto; [now apply f_pure|].
    change (R.pure_ty (f_ty (arr A t u)) && (coh_case (f_ctx D) (f_ty A) (f_tm t) (f_tm u) || op_case (f_ctx D) (f_ty A) (f_tm t) (f_tm u)) = true).
    rewrite (proj1 f_pure _ pt). exact side. }
  assert (h9 : forall G k ix r s, term_rows K T k ix = Some r -> ok_all K T (given r) -> PA (given r) -> ok_sub K T G s (arity r) ->
    PS G s (arity r) -> PT G (former k ix s) (subst_ty (result r) s)).
  { intros G k ix r s found _ all _ args. apply (row_typed _ _ _ _ _ found); [| |exact args].
    - eapply Forall_impl; [|exact all]. now intros p [a _].
    - intros D A here. unfold PA in all. rewrite Forall_forall in all. exact (proj2 (all _ (or_intror here)) D A eq_refl). }
  assert (h10 : forall G, PS G sub_empty empty) by constructor.
  assert (h11 : forall G s D t A, ok_sub K T G s D -> PS G s D -> ok_tm K T G t (subst_ty A s) -> PT G t (subst_ty A s) ->
    PS G (sub_extend s t) (extend D A)) by (intros G s D t A _ a _ b; constructor; [exact a|unfold PT in b; now rewrite f_subst in b]).
  assert (h12 : forall D, ok_ctx K T D -> PC D -> PP (is_ctx D)) by (intros D _ a; split; [exact a|discriminate]).
  assert (h13 : forall D A, ok_ctx K T D -> PC D -> ok_ty K T D A -> PY D A -> PP (is_ty D A))
    by (intros D A _ a _ [b c]; split; [now split|now intros ? ? [= <- <-]]).
  assert (h14 : forall D t A, ok_ctx K T D -> PC D -> ok_tm K T D t A -> PT D t A -> PP (is_tm D t A)) by (intros; split; [now split|discriminate]).
  assert (h15 : forall D s E, ok_ctx K T D -> PC D -> ok_sub K T D s E -> PS D s E -> PP (is_sub D s E)) by (intros; split; [now split|discriminate]).
  assert (h16 : PA []) by constructor.
  assert (h17 : forall h hs, ok_premise K T h -> PP h -> ok_all K T hs -> PA hs -> PA (h :: hs)) by (intros; now constructor).
  split; [|split; [|split]].
  - exact (ctx_m K T PC PY PT PS PP PA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17).
  - exact (ty_m K T PC PY PT PS PP PA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17).
  - exact (tm_m K T PC PY PT PS PP PA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17).
  - exact (sub_m K T PC PY PT PS PP PA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17).
Qed.
End Forget.
