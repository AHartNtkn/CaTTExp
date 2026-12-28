(* The recursion rows of Design/OverSort.v for every type C.

   The rows (unit), (nat) and their β display a type C. Whether C is there does not matter for the typing of the row, except that C itself
   is a type: if
     - the context of a generic morphism, Γ, τ, h for (unit) and Γ, σ, τ, h for (nat), is well formed, and
     - the point of it, that is [τ] or (σ, 1_σ), is a substitution into it,
   then the four rows are well typed at every type C over that context that the row accepts ([unit_typed], [unit_beta_typed],
   [nat_typed], [nat_beta_typed]). So for a signature it is enough to check these two for (unit) and these two for (nat), once.
   They are checked for examples in Design/OverSortEveryTypeExamples.v. That they hold for every accepted signature is not proved.
   Two more hypotheses: the signature E is a well-formed context, which is the row's own premise; and, for the two β theorems only, the
   kernel's own table has no row (unit) or (nat) at this signature and C ([apart], [apart_nat]), since the result of β is typed by the row
   over ⋆. The examples prove the second for every C. The kernel's own rows (unit) and (nat), which also have a form with a frame, are not
   treated here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.Desc Core.StructuresExamples Design.OverSort.
Import ListNotations.
Local Notation v := (@var name).
Local Notation ctx_ := (ok_ctx name star_table). Local Notation ty_ := (ok_ty name star_table). Local Notation tm_ := (ok_tm name star_table). Local Notation sub_ := (ok_sub name star_table).

(* 1. A context with more entries *)
Definition grows (E F : Ctx name) := forall i A, lookup E i = Some A -> lookup F i = Some A.
Lemma grows_all l : forall E F : Ctx name, grows E F -> grows E (fold_left extend l F).
Proof. induction l as [|A l IH]; intros E F g; [exact g|]. cbn [fold_left]. apply IH. intros i B f. apply lookup_wk. now apply g. Qed.
Lemma grows_map {B : Type} (f : B -> Ty name) l : forall E F : Ctx name, grows E F -> grows E (fold_left (fun G k => extend G (f k)) l F).
Proof. induction l as [|A l IH]; intros E F g; [exact g|]. cbn [fold_left]. apply IH. intros i C h. apply lookup_wk. now apply g. Qed.
Lemma grows_instantiate P q s E : grows P (instantiate P q s E).
Proof. induction E as [|E IH A]; cbn [instantiate]; [intros ? ? f; exact f|]. destruct (Nat.leb (len (extend E A)) q); [intros ? ? f; exact f|]. intros i B f. apply lookup_wk. now apply IH. Qed.
Lemma grown_ty E F A : ctx_ E -> grows E F -> ty_ E A -> ty_ F A.
Proof.
  intros w g d. pose proof (ty_subst name star_table E F _ (ids_into name star_table E F g w) (ctx_scope _ _ _ w) A d) as h. now rewrite (proj1 (subst_ids _)) in h.
Qed.

(* a substitution that starts with the entries of E changes nothing over E *)
Definition starts n (L : Sub name) := exists l, L = fold_left (@sub_extend name) l (ids n).
Lemma starts_same n L A : starts n L -> ty_in n A = true -> subst_ty A L = A.
Proof.
  intros [l ->] a. assert (h : forall s, n <= sub_len s -> subst_ty A (fold_left (@sub_extend name) l s) = subst_ty A s).
  { induction l as [|t l IH]; intros s le; [reflexivity|]. cbn [fold_left]. rewrite IH by (cbn [sub_len]; lia). apply (proj1 unused).
    exact (proj1 (in_more n (sub_len s) le) A a). }
  rewrite h by now rewrite ids_len. apply (proj1 (subst_ids n)).
Qed.
Lemma starts_subs n l : starts n (subs (map v (seq 0 n) ++ l)).
Proof.
  exists l. unfold subs. rewrite fold_left_app. f_equal. induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app, fold_left_app, IH. reflexivity.
Qed.

(* 2. A row whose premises are M, a context over E, and C over it, with the point L : E → M *)
Section Row.
Context (E M : Ctx name) (L : Sub name) (C : Ty name).
Hypothesis wE : ctx_ E. Hypothesis wM : ctx_ M. Hypothesis point : sub_ E L M. Hypothesis more : grows E M. Hypothesis dC : ty_ M C. Hypothesis start : starts (len E) L.
Let C1 := subst_ty C L.
Lemma C1_ok : ty_ E C1. Proof. exact (ty_subst name star_table M E L point (ctx_scope _ _ _ wM) C dC). Qed.
Lemma arity_ok : ctx_ (extend M C1). Proof. constructor; [exact wM|exact (grown_ty E M C1 wE more C1_ok)]. Qed.
Lemma result_ok : ty_ (extend M C1) C. Proof. now apply wk_ty. Qed.
Lemma beta_arity_ok : ctx_ (extend E C1). Proof. constructor; [exact wE|exact C1_ok]. Qed.
(* p⦃[τ]⦄ ≡ p, for a name k with the first row *)
Lemma beta_ok k ix : term_rows name star_table k ix = Some (mk_row [is_ctx E] (extend M C1) C) ->
  ty_ (extend E C1) (eqv C1 (former k ix (sub_extend L (v (len E)))) (v (len E))).
Proof.
  intros row. pose proof beta_arity_ok as w. pose proof C1_ok as c. pose proof (wk_ty star_table E C1 C1 wE c) as c'.
  assert (s : sub_ (extend E C1) L M) by now apply wk_sub_any.
  assert (len_L : sub_len L = len M) by exact (sub_length star_table _ _ _ point).
  assert (cM : ty_in (len M) C = true) by exact (ty_scope _ _ _ _ dC).
  constructor; [exact c'| |apply last_ok].
  apply (by_row star_table _ _ _ _ _ _ row); [exact result_ok|exact arity_ok|repeat constructor; exact wE| |].
  - constructor; [exact s|]. cbn [arity]. rewrite (starts_same _ _ C1 start (ty_scope _ _ _ _ C1_ok)). apply last_ok.
  - cbn [result]. rewrite (proj1 unused); [reflexivity|]. now rewrite len_L.
Qed.
End Row.

(* 3. The rows *)
Section Rows.
Context (first : bool) (q : nat) (E : Ctx name) (C : Ty name).
Hypothesis wE : ctx_ E.
Let ix := d_ctx E [] (d_ty C d_nil).
(* the kernel has no row at this signature *)
Hypothesis apart : term_rows name T (n_st (mk_st s_unit first q 0)) ix = None.
Hypothesis apart_nat : term_rows name T (n_st (mk_st s_nat true q 0)) ix = None.
Definition typed_row (r : row name) := (ctx_ (arity r) * ty_ (arity r) (result r))%type.
Lemma ucx_grows : grows E (ucx_x first q E). Proof. unfold ucx_x. apply grows_map. intros i A f; exact f. Qed.
Lemma ncx_grows : grows E (ncx_x q E). Proof. unfold ncx_x. apply grows_map, grows_instantiate. Qed.
Lemma unit_starts : starts (len E) (lift_sub_x first q E). Proof. apply starts_subs. Qed.
Lemma nat_starts : starts (len E) (one_sub_x q E). Proof. unfold one_sub_x. cbv zeta. rewrite map_app, <- app_assoc. apply starts_subs. Qed.
Section Unit.
Hypothesis wM : ctx_ (ucx_x first q E). Hypothesis point : sub_ E (lift_sub_x first q E) (ucx_x first q E). Hypothesis dC : ty_ (ucx_x first q E) C.
Lemma unit_row : any_direction first q E && Nat.eqb 0 0 = true -> term_rows name star_table (n_st (mk_st s_unit first q 0)) ix = Some (mk_row [is_ctx E] (extend (ucx_x first q E) (subst_ty C (lift_sub_x first q E))) C).
Proof. intros e. cbn [term_rows star_table]. rewrite apart. unfold star_rows. cbn [s_kind s_q s_i s_first ix]. cbv zeta. now rewrite e. Qed.
Theorem unit_typed r : star_rows (mk_st s_unit first q 0) ix = Some r -> typed_row r.
Proof.
  unfold star_rows. cbn [s_kind s_q s_i s_first ix]. cbv zeta. destruct (any_direction first q E && Nat.eqb 0 0) eqn:e; [|discriminate]. intros [= <-]. split; cbn [arity result].
  - eapply (arity_ok E (ucx_x first q E) (lift_sub_x first q E) C); first [eassumption|apply ucx_grows|apply ncx_grows].
  - apply result_ok; first [eassumption|apply ucx_grows|apply ncx_grows].
Qed.
Theorem unit_beta_typed r : star_rows (mk_st s_unit_beta first q 0) ix = Some r -> typed_row r.
Proof.
  unfold star_rows. cbn [s_kind s_q s_i s_first ix]. cbv zeta. destruct (any_direction first q E && Nat.eqb 0 0) eqn:e; [|discriminate]. intros [= <-]. split; cbn [arity result].
  - eapply beta_arity_ok; first [eassumption|apply ucx_grows|apply ncx_grows].
  - eapply (beta_ok E (ucx_x first q E) (lift_sub_x first q E) C); first [eassumption|apply ucx_grows|apply ncx_grows|apply unit_starts|now apply unit_row].
Qed.
End Unit.
Section Natural.
Hypothesis wM : ctx_ (ncx_x q E). Hypothesis point : sub_ E (one_sub_x q E) (ncx_x q E). Hypothesis dC : ty_ (ncx_x q E) C.
Lemma nat_row : star_any q E && covariant_x q E C && true && Nat.eqb 0 0 = true -> term_rows name star_table (n_st (mk_st s_nat true q 0)) ix = Some (mk_row [is_ctx E] (extend (ncx_x q E) (subst_ty C (one_sub_x q E))) C).
Proof. intros e. cbn [term_rows star_table]. rewrite apart_nat. unfold star_rows. cbn [s_kind s_q s_i s_first ix]. cbv zeta. now rewrite e. Qed.
Theorem nat_typed r : star_rows (mk_st s_nat true q 0) ix = Some r -> typed_row r.
Proof.
  unfold star_rows. cbn [s_kind s_q s_i s_first ix]. cbv zeta. destruct (star_any q E && covariant_x q E C && true && Nat.eqb 0 0) eqn:e; [|discriminate]. intros [= <-]. split; cbn [arity result].
  - eapply (arity_ok E (ncx_x q E) (one_sub_x q E) C); first [eassumption|apply ucx_grows|apply ncx_grows].
  - apply result_ok; first [eassumption|apply ucx_grows|apply ncx_grows].
Qed.
Theorem nat_beta_typed r : star_rows (mk_st s_nat_beta true q 0) ix = Some r -> typed_row r.
Proof.
  unfold star_rows. cbn [s_kind s_q s_i s_first ix]. cbv zeta. destruct (star_any q E && covariant_x q E C && true && Nat.eqb 0 0) eqn:e; [|discriminate]. intros [= <-]. split; cbn [arity result].
  - eapply beta_arity_ok; first [eassumption|apply ucx_grows|apply ncx_grows].
  - eapply (beta_ok E (ncx_x q E) (one_sub_x q E) C); first [eassumption|apply ucx_grows|apply ncx_grows|apply nat_starts|now apply nat_row].
Qed.
End Natural.
End Rows.
Print Assumptions unit_beta_typed. Print Assumptions nat_beta_typed.

