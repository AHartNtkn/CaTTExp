(* Inv(t) is a property at every level (spec chapter 3 §3.3; Lemma E⁺ of
   notes/invertible-cells-by-coherence.md).

   The kernel has no pair types, so the levels are written out. Let f be an operation from
   terms of E to terms of E′. The elements over z : E′ are the pairs (e : E, h : f e ≡ z). A
   join of (e, h) and (y, h′) is a pair (p : e ≡ y, k : |f p|⁻¹ ; h ≡ h′), with |f p| : f e ≡ f y
   the action of f on p ([act], by induction on p). So the joins of (e, h) and (y, h′)
   are again the elements over h′ of an operation, p ↦ |f p|⁻¹ ; h ([step]). [joined n]
   says that any two elements are joined, that any two of these joins are joined, and so on
   for n levels, in every larger context.

   If f has an inverse on both sides, so do [act] ([act_inverse]) and [step]
   ([step_inverse]). For f = |·|, from x ≡ y to x → y, the action has one by
   Core/ArrowInverse.v, and then every later level follows ([arrow_property]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater Core.ArrowLaws Core.SameArrow Core.ContractPair Core.ArrowProperty Core.ArrowInverse.
From CaTTExp Require Core.ContractDualCells Core.ContractOrder.
Import ListNotations.

Section Levels.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis unit_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (extend (poles A) (generic A)) = true /\
  coherence_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) ||
  operation_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Hypothesis then_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (then_ctx A) = true /\
  coherence_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) || operation_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell). Local Notation div := (ArrowLaws.div cell).
Local Notation above := (above T). Local Notation fixes := (fixes T). Local Notation same := (same T).
Local Notation arrow_cell := (arrow_cell cell).
Local Notation by_ind := (by_ind cell T rows name_refl).


Local Notation inv := (inv cell). Local Notation jn := (jn cell).
Lemma fixes_up M N s : above M N -> fixes N s -> fixes M s.
Proof. intros a f. split; intros; [apply (fst f _ A); now apply a|apply (snd f); now apply a]. Qed.

(* Terms of E′ made from terms of E, in every context above M *)
Record op (M : Ctx K) (E E' : Ty K) (f : Tm K -> Tm K) : Type := {
  op_ty : forall N e, above M N -> ok_tm N e E -> ok_tm N (f e) E';
  op_nat : forall s e, fixes M s -> subst_tm (f e) s = f (subst_tm e s) }.
Arguments op_ty {M E E' f}. Arguments op_nat {M E E' f}.

Ltac up := solve [assumption | eapply (above_trans T); eassumption | apply (above_here T); assumption | eapply (above_trans T); [eassumption|eapply (above_trans T); eassumption]].
Ltac fx := solve [assumption | eapply fixes_up; [|eassumption]; up].
#[local] Hint Extern 2 (last_gaps _ = true) => solve_last : core.
Ltac typ := unfold ArrowProperty.jn, ArrowProperty.inv in *; repeat first [ assumption | reflexivity | match goal with
  | |- last_gaps _ = true => solve_last
  | |- Typing.ok_tm _ _ _ (ArrowLaws.div _ ?W _ _ _ _ _) (eqv ?W _ _) => apply (div_here cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (Contract.refl_ _ ?W _) (eqv ?W _ _) => apply (refl_here cell T rows name_refl)
  | o : op ?M ?E ?E' ?f |- Typing.ok_tm _ _ ?N (?f ?e) ?E' => apply (op_ty o); [up|]
  | |- Typing.ok_ty _ _ _ (eqv _ _ _) => apply eqv_ok
  | a : SameArrow.above _ ?G ?M, d : Typing.ok_tm _ _ ?G ?t ?A |- Typing.ok_tm _ _ ?M ?t ?A => exact (snd (fst a) t A d)
  | a : SameArrow.above _ ?G ?M, d : Typing.ok_ty _ _ ?G ?A |- Typing.ok_ty _ _ ?M ?A => exact (snd a A d)
  | a : SameArrow.above _ _ ?M |- Typing.ok_ctx _ _ ?M => exact (fst (fst a))
  end ].
Ltac push := unfold ArrowProperty.jn, ArrowProperty.inv in *; repeat first [ progress cbn [subst_ty] | match goal with
  | |- context [subst_tm (refl_ ?W ?u) ?s] => rewrite (refl_subst cell W u s) by lists_tac
  | dW : Typing.ok_ty _ _ ?G ?W |- context [subst_tm (div ?W ?x ?y ?z ?p ?q) ?s] => rewrite (div_subst cell T rows name_refl G W dW ltac:(solve_last) x y z p q s)
  | o : op ?M ?E ?E' ?f |- context [subst_tm (?f ?e) ?s] => rewrite (op_nat o s e) by fx
  | d : Typing.ok_tm _ _ ?G ?t ?A |- context [subst_tm ?t ?s] => rewrite (fst (ltac:(fx) : fixes G s) t A d)
  | d : Typing.ok_ty _ _ ?G ?A |- context [subst_ty ?A ?s] => rewrite (snd (ltac:(fx) : fixes G s) A d)
  end ].

(* The action of f on cells of type ≡ from e *)
Definition act (M : Ctx K) (E E' : Ty K) (f : Tm K -> Tm K) (e y p : Tm K) : Tm K :=
  J cell M E e (eqv E' (f e) (f (var (len M)))) (ids (len M)) (refl_ E' (f e)) y p.
Section Act.
Context (M : Ctx K) (E E' : Ty K) (f : Tm K -> Tm K) (e : Tm K) (wM : ok_ctx M) (dE : ok_ty M E) (dE' : ok_ty M E') (o : op M E E' f) (de : ok_tm M e E).
Hypothesis lE : last_gaps E = true. Hypothesis lE' : last_gaps E' = true.
Local Notation A := (eqv E' (f e) (f (var (len M)))).
Lemma act_motive : ok_ty (motive_ctx M E e) A.
Proof. destruct (above_motive T M E e wM dE de) as [[a y] _]. typ. Qed.
Lemma act_at y p s : fixes M s -> subst_ty A (sub_extend (sub_extend (ids (len M)) y) p) = eqv E' (f e) (f y).
Proof. intros _. assert (f2 := fixes_two T M y p). push. do 2 f_equal. cbn [subst_tm sub_lookup sub_len]. rewrite ids_len, Nat.eqb_refl. now destruct (Nat.eqb_spec (len M) (S (len M))); [lia|]. Qed.
Lemma act_ok N y p : above M N -> ok_tm N y E -> ok_tm N p (eqv E e y) -> ok_tm N (act M E E' f e y p) (eqv E' (f e) (f y)).
Proof.
  intros a dy dp. rewrite <- (act_at y p (ids (len M)) (fixes_ids T M)). assert (de' : ok_tm M (f e) E') by typ.
  apply (J_ok cell T rows name_refl M E e A wM dE de eq_refl act_motive lE lE'); rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto.
  - apply (sub_above T M N); [exact a|now apply ids_into].
  - unfold at_refl. rewrite (act_at e (refl_ E e) (ids (len M)) (fixes_ids T M)). typ.
Qed.
Lemma act_refl : same M (eqv E' (f e) (f e)) (act M E E' f e e (refl_ E e)) (refl_ E' (f e)).
Proof.
  assert (de' : ok_tm M (f e) E') by typ.
  assert (k := J_comp_ok cell T rows name_refl M E e A wM dE de eq_refl act_motive lE lE' M (ids (len M)) (refl_ E' (f e)) (ids_into K T M M (fun _ _ h => h) wM)).
  unfold at_refl in k. rewrite (act_at e (refl_ E e) (ids (len M)) (fixes_ids T M)), !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))) in k. eexists. apply k. typ.
Qed.
Lemma act_nat s y p : fixes M s -> subst_tm (act M E E' f e y p) s = act M E E' f e (subst_tm y s) (subst_tm p s).
Proof.
  intros fs. assert (de' : ok_tm M (f e) E') by typ. unfold act, J, ind, via.
  rewrite (contracted cell T M E e A wM dE de act_motive (refl_typed_at cell T M E e (refl_any cell T rows name_refl M E dE lE) (last_low _ lE) dE de)). cbn [subst_tm compose]. rewrite (ids_fixed T M s wM fs). now push.
Qed.
End Act.

(* An operation has an inverse on both sides, up to cells of type ≡ *)
Record inverse (M : Ctx K) (E E' : Ty K) (f : Tm K -> Tm K) : Type := {
  back : Tm K -> Tm K;
  back_op : op M E' E back;
  back_f : forall N e, above M N -> ok_tm N e E -> same N E (back (f e)) e;
  f_back : forall N w, above M N -> ok_tm N w E' -> same N E' (f (back w)) w }.
Arguments back {M E E' f}. Arguments back_op {M E E' f}. Arguments back_f {M E E' f}. Arguments f_back {M E E' f}.

(* Laws of the composites of ≡-cells, by induction on each cell *)
Section Laws.
Context (V : Ty K).
Hypothesis lV : last_gaps V = true.
Local Notation E x y := (eqv V x y).
Ltac at_refl G := apply (t_same cell T rows name_refl G V); typ; repeat first [apply (t_div cell T rows name_refl G V); [typ..| |] | apply (t_refl cell T rows name_refl G V); typ].
(* u⁻¹ ; r ; v for u : x ≡ a, r : x ≡ y, v : y ≡ b, and the way back *)
Definition conj x a y b u v r : Tm K := jn V a y b (div V x a y u r) v.
Definition unconj x a y b u v s : Tm K := conj a x b y (inv V x a u) (inv V y b v) s.
Lemma conj_refl G x a u : ok_ctx G -> ok_ty G V -> ok_tm G x V -> ok_tm G a V -> ok_tm G u (E x a) -> same G (E a a) (conj x a x a u u (refl_ V x)) (refl_ V a).
Proof.
  intros wG dV dx da du. assert (b0 : same G (E x x) (conj x x x x (refl_ V x) (refl_ V x) (refl_ V x)) (refl_ V x)) by (unfold conj, ArrowProperty.jn, ArrowProperty.inv; at_refl G). destruct b0 as [b0 e0].
  apply (by_ind G V x (fun a u => eqv (E a a) (conj x a x a u u (refl_ V x)) (refl_ V a)) b0 a u); auto; [intros; unfold conj; typ|intros; unfold conj; now push].
Qed.
Lemma unconj_conj G x a y b u v r : ok_ctx G -> ok_ty G V -> ok_tm G x V -> ok_tm G a V -> ok_tm G y V -> ok_tm G b V -> ok_tm G u (E x a) -> ok_tm G v (E y b) -> ok_tm G r (E x y) ->
  same G (E x y) (unconj x a y b u v (conj x a y b u v r)) r.
Proof.
  intros wG dV dx da dy db du dv dr. assert (b0 : same G (E x x) (unconj x x x x (refl_ V x) (refl_ V x) (conj x x x x (refl_ V x) (refl_ V x) (refl_ V x))) (refl_ V x)) by (unfold unconj, conj, ArrowProperty.jn, ArrowProperty.inv; at_refl G). destruct b0 as [b0 e0].
  destruct (by_ind G V x (fun a u => eqv (E x x) (unconj x a x x u (refl_ V x) (conj x a x x u (refl_ V x) (refl_ V x))) (refl_ V x)) b0 a u) as [b1 e1]; auto; [intros; unfold unconj, conj; typ|intros; unfold unconj, conj; now push|].
  destruct (by_ind G V x (fun y r => eqv (E x y) (unconj x a y y u (refl_ V y) (conj x a y y u (refl_ V y) r)) r) b1 y r) as [b2 e2]; auto; [intros; unfold unconj, conj; typ|intros; unfold unconj, conj; now push|].
  apply (by_ind G V y (fun b v => eqv (E x y) (unconj x a y b u v (conj x a y b u v r)) r) b2 b v); auto; [intros; unfold unconj, conj; typ|intros; unfold unconj, conj; now push].
Qed.
(* r ↦ r⁻¹ ; h has the inverse s ↦ h ; s⁻¹ *)
Lemma over_back G x y z h r : ok_ctx G -> ok_ty G V -> ok_tm G x V -> ok_tm G y V -> ok_tm G z V -> ok_tm G h (E x z) -> ok_tm G r (E x y) -> same G (E x y) (jn V x z y h (inv V y z (div V x y z r h))) r.
Proof.
  intros wG dV dx dy dz dh dr. assert (b0 : same G (E x x) (jn V x x x (refl_ V x) (inv V x x (div V x x x (refl_ V x) (refl_ V x)))) (refl_ V x)) by (unfold ArrowProperty.jn, ArrowProperty.inv; at_refl G). destruct b0 as [b0 e0].
  destruct (by_ind G V x (fun z h => eqv (E x x) (jn V x z x h (inv V x z (div V x x z (refl_ V x) h))) (refl_ V x)) b0 z h) as [b1 e1]; auto; [intros; typ|intros; now push|].
  apply (by_ind G V x (fun y r => eqv (E x y) (jn V x z y h (inv V y z (div V x y z r h))) r) b1 y r); auto; [intros; typ|intros; now push].
Qed.
Lemma back_over G x y z h s : ok_ctx G -> ok_ty G V -> ok_tm G x V -> ok_tm G y V -> ok_tm G z V -> ok_tm G h (E x z) -> ok_tm G s (E y z) -> same G (E y z) (div V x y z (jn V x z y h (inv V y z s)) h) s.
Proof.
  intros wG dV dx dy dz dh ds. assert (dr : ok_tm G (inv V y z s) (E z y)) by typ. assert (ii := inv_inv cell T rows name_refl G V wG dV ltac:(solve_last) y z s dy dz ds). set (r := inv V y z s) in *.
  assert (b0 : same G (E x x) (div V x x x (jn V x x x (refl_ V x) (inv V x x (inv V x x (refl_ V x)))) (refl_ V x)) (inv V x x (refl_ V x))) by (unfold ArrowProperty.jn, ArrowProperty.inv; at_refl G). destruct b0 as [b0 e0].
  destruct (by_ind G V x (fun z h => eqv (E z z) (div V x z z (jn V x z z h (inv V z z (inv V z z (refl_ V z)))) h) (inv V z z (refl_ V z))) b0 z h) as [b1 e1]; auto; [intros; typ|intros; now push|].
  assert (half : same G (E y z) (div V x y z (jn V x z y h (inv V y z (inv V z y r))) h) (inv V z y r)).
  { apply (by_ind G V z (fun y r => eqv (E y z) (div V x y z (jn V x z y h (inv V y z (inv V z y r))) h) (inv V z y r)) b1 y r); auto; [intros; typ|intros; now push]. }
  destruct half as [w dw]. destruct ii as [j dj]. assert (di : ok_tm G (inv V z y r) (E y z)) by typ.
  apply (by_ind G (E y z) (inv V z y r) (fun s _ => eqv (E y z) (div V x y z (jn V x z y h (inv V y z s)) h) s) w s j); auto; [typ|intros; typ|intros; now push].
Qed.
End Laws.

(* An operation takes joined terms to joined terms *)
Lemma op_same M N E E' f e y : ok_ctx N -> ok_ty M E -> ok_ty M E' -> last_gaps E = true -> last_gaps E' = true -> op M E E' f -> above M N -> ok_tm N e E -> ok_tm N y E -> same N E e y -> same N E' (f e) (f y).
Proof.
  intros wN dE dE' lE lE' o a de dy [p dp]. exists (act N E E' f e y p). apply act_ok; auto; try typ; [|now apply above_here].
  split; [intros; typ|intros; push; reflexivity].
Qed.

Lemma op_up M N E E' f : above M N -> op M E E' f -> op N E E' f.
Proof. intros a o. split; [intros; typ|intros; push; reflexivity]. Qed.
(* A term over a variable e : E is a family over all e *)
Lemma family M E (F : Tm K -> Ty K) t : ok_ctx M -> ok_ty M E -> (forall s e, fixes M s -> subst_ty (F e) s = F (subst_tm e s)) -> ok_tm (extend M E) t (F (var (len M))) ->
  { g : Tm K -> Tm K & (forall N e, above M N -> ok_tm N e E -> ok_tm N (g e) (F e)) * (forall s e, fixes M s -> subst_tm (g e) s = g (subst_tm e s)) }%type.
Proof.
  intros wM dE nat dt. exists (fun e => subst_tm t (sub_extend (ids (len M)) e)). split.
  - intros N e a de. assert (f : fixes M (sub_extend (ids (len M)) e)) by (apply fixes_more; [apply fixes_ids|rewrite ids_len; lia]).
    replace (F e) with (subst_ty (F (var (len M))) (sub_extend (ids (len M)) e)).
    + apply (tm_subst K T (extend M E)); [constructor; [apply (sub_above T M N); [exact a|now apply ids_into]|now rewrite (proj1 (subst_ids _))]| |exact dt]. apply (ctx_scope K T). now constructor.
    + rewrite nat by exact f. f_equal. cbn [subst_tm]. apply sub_last, ids_len.
  - intros s e f. pose proof (tm_scope K T _ _ _ dt) as inside. rewrite (proj1 (proj2 assoc)) by (cbn [sub_len]; rewrite ids_len; exact inside). cbn [compose]. now rewrite (ids_fixed T M s wM f).
Qed.
Lemma family_at M E E' f g : ok_ctx M -> ok_ty M E -> op M E E' f -> op M E' E g -> (forall N e, above M N -> ok_tm N e E -> same N E (g (f e)) e) ->
  { eta : Tm K -> Tm K & (forall N e, above M N -> ok_tm N e E -> ok_tm N (eta e) (eqv E (g (f e)) e)) * (forall s e, fixes M s -> subst_tm (eta e) s = eta (subst_tm e s)) }%type.
Proof.
  intros wM dE o o' h. assert (a : above M (extend M E)) by (apply above_more; [now apply above_here|exact dE]). destruct (h (extend M E) (var (len M)) a (last_ok T M E)) as [t dt].
  apply (family M E (fun e => eqv E (g (f e)) e) t); auto. intros s e fs. now push.
Qed.

(* Let g ∘ f be joined to the identity. Then the action of g after that of f, moved along
   the cells g (f e) ≡ e, is joined to the identity. *)
Section Retract.
Context (M : Ctx K) (E E' : Ty K) (f g : Tm K -> Tm K) (wM : ok_ctx M) (dE : ok_ty M E) (dE' : ok_ty M E') (o : op M E E' f) (o' : op M E' E g).
Context (eta : Tm K -> Tm K) (te : forall N e, above M N -> ok_tm N e E -> ok_tm N (eta e) (eqv E (g (f e)) e)) (ne : forall s e, fixes M s -> subst_tm (eta e) s = eta (subst_tm e s)).
Hypothesis lE : last_gaps E = true. Hypothesis lE' : last_gaps E' = true.
Context (e : Tm K) (de : ok_tm M e E).
Definition lower y q := conj E (g (f e)) e (g (f y)) y (eta e) (eta y) (act M E' E g (f e) (f y) q).
Lemma lower_ok N y q : above M N -> ok_tm N y E -> ok_tm N q (eqv E' (f e) (f y)) -> ok_tm N (lower y q) (eqv E e y).
Proof.
  intros a dy dq. assert (dfe : ok_tm M (f e) E') by typ. assert (dfy : ok_tm N (f y) E') by typ. pose proof (act_ok M E' E g (f e) wM dE' dE o' dfe ltac:(solve_last) ltac:(solve_last) N (f y) q a dfy dq) as d.
  pose proof (te N e a ltac:(typ)). pose proof (te N y a dy). unfold lower, conj. typ.
Qed.
Lemma lower_nat s y q : fixes M s -> subst_tm (lower y q) s = lower (subst_tm y s) (subst_tm q s).
Proof. intros fs. assert (dfe : ok_tm M (f e) E') by typ. unfold lower, conj. push. rewrite !ne, (act_nat M E' E g (f e)) by auto. now push. Qed.
Lemma lower_act N y p : above M N -> ok_tm N y E -> ok_tm N p (eqv E e y) -> same N (eqv E e y) (lower y (act M E E' f e y p)) p.
Proof.
  intros a dy dp. assert (dfe : ok_tm M (f e) E') by typ. assert (wN := fst (fst a)). assert (here := above_here T M wM).
  assert (base : same M (eqv E e e) (lower e (act M E E' f e e (refl_ E e))) (refl_ E e)).
  { pose proof (act_ok M E E' f e wM dE dE' o de ltac:(solve_last) ltac:(solve_last) M e (refl_ E e) here de ltac:(typ)) as d1.
    assert (ol : op M (eqv E' (f e) (f e)) (eqv E e e) (lower e)) by (split; [intros; apply lower_ok; auto; typ|intros s q fs; rewrite lower_nat by exact fs; now push]).
    assert (s1 := op_same M M (eqv E' (f e) (f e)) (eqv E e e) (lower e) (act M E E' f e e (refl_ E e)) (refl_ E' (f e)) wM ltac:(typ) ltac:(typ) ltac:(solve_last) ltac:(solve_last) ol here d1 ltac:(typ) (act_refl M E E' f e wM dE dE' o de ltac:(solve_last) ltac:(solve_last))).
    pose proof (te M e here de) as d2. assert (dge : ok_tm M (g (f e)) E) by typ.
    set (R := eqv E (g (f e)) (g (f e))). assert (oc : op M R (eqv E e e) (conj E (g (f e)) e (g (f e)) e (eta e) (eta e))) by (split; [intros; unfold conj, R in *; typ|intros; unfold conj; push; reflexivity]).
    assert (s2 := op_same M M R (eqv E e e) (conj E (g (f e)) e (g (f e)) e (eta e) (eta e)) (act M E' E g (f e) (f e) (refl_ E' (f e))) (refl_ E (g (f e))) wM ltac:(unfold R; typ) ltac:(typ) ltac:(unfold R; solve_last) ltac:(solve_last) oc here (act_ok M E' E g (f e) wM dE' dE o' dfe ltac:(solve_last) ltac:(solve_last) M (f e) (refl_ E' (f e)) here dfe ltac:(typ)) ltac:(unfold R; typ) (act_refl M E' E g (f e) wM dE' dE o' dfe ltac:(solve_last) ltac:(solve_last))).
    assert (s3 := conj_refl E lE M (g (f e)) e (eta e) wM dE dge de d2).
    apply (s_trans cell T rows name_refl M E wM ltac:(solve_last) e e _ (lower e (refl_ E' (f e)))); try typ.
    apply (s_trans cell T rows name_refl M E wM ltac:(solve_last) e e _ (conj E (g (f e)) e (g (f e)) e (eta e) (eta e) (refl_ E (g (f e))))); unfold R in *; typ. }
  destruct base as [b0 e0]. assert (b0N : ok_tm N b0 (eqv (eqv E e e) (lower e (act M E E' f e e (refl_ E e))) (refl_ E e))) by typ.
  apply (by_ind N E e (fun y p => eqv (eqv E e y) (lower y (act M E E' f e y p)) p) b0 y p); auto; try typ.
  - intros N' y' p' a' dy' dp'. assert (a2 := above_trans T M N N' a a'). typ. apply lower_ok; auto. apply act_ok; auto.
  - intros s y' p' fs. assert (fs' := fixes_up M N s a fs). push. now rewrite lower_nat, act_nat by auto.
Qed.
End Retract.

Lemma act_op M E E' f e y : ok_ctx M -> ok_ty M E -> ok_ty M E' -> last_gaps E = true -> last_gaps E' = true -> op M E E' f -> ok_tm M e E -> ok_tm M y E ->
  op M (eqv E e y) (eqv E' (f e) (f y)) (act M E E' f e y).
Proof.
  intros wM dE dE' lE lE' o de dy. split; [intros; apply act_ok; auto; typ|].
  intros s p fs. rewrite act_nat by auto. now push.
Qed.
(* The action of an operation with an inverse has an inverse *)
Theorem act_inverse M E E' f e y : ok_ctx M -> ok_ty M E -> ok_ty M E' -> last_gaps E = true -> last_gaps E' = true -> op M E E' f -> inverse M E E' f -> ok_tm M e E -> ok_tm M y E ->
  inverse M (eqv E e y) (eqv E' (f e) (f y)) (act M E E' f e y).
Proof.
  intros wM dE dE' lE lE' o [g o' gf fg] de dy.
  destruct (family_at M E E' f g wM dE o o' gf) as [eta [te ne]]. destruct (family_at M E' E g f wM dE' o' o fg) as [eps [tp np]].
  assert (dfe : ok_tm M (f e) E') by typ. assert (dfy : ok_tm M (f y) E') by typ. assert (dge : ok_tm M (g (f e)) E) by typ. assert (dgy : ok_tm M (g (f y)) E) by typ. assert (here := above_here T M wM).
  assert (d1 := te M e here de). assert (d2 := te M y here dy). assert (dC : ok_ty M (eqv E e y)) by typ. assert (dC' : ok_ty M (eqv E' (f e) (f y))) by typ.
  set (L := lower M E E' f g eta e y).
  assert (oL : op M (eqv E' (f e) (f y)) (eqv E e y) L).
  { unfold L. split; [intros; apply lower_ok; auto; typ|intros s q fs]. rewrite lower_nat by auto. now push. }
  exists L; [exact oL|intros N p a dp; unfold L; apply lower_act; auto; typ|].
  intros N q a dq. assert (wN := fst (fst a)). assert (oa := act_op M E E' f e y wM dE dE' ltac:(solve_last) ltac:(solve_last) o de dy). assert (oga := act_op M E' E g (f e) (f y) wM dE' dE ltac:(solve_last) ltac:(solve_last) o' dfe dfy).
  assert (dLq : ok_tm N (L q) (eqv E e y)) by typ. set (x := act M E E' f e y (L q)). assert (dx : ok_tm N x (eqv E' (f e) (f y))) by (unfold x; typ).
  (* L x ≡ L q, so the actions of g at x and q agree *)
  assert (s1 : same N (eqv E e y) (L x) (L q)) by (unfold x, L; apply lower_act; auto; fold L; typ).
  set (ag := act M E' E g (f e) (f y)) in *. set (S := eqv E (g (f e)) (g (f y))) in *.
  assert (dS : ok_ty M S) by (unfold S; typ). assert (dgx : ok_tm N (ag x) S) by typ. assert (dgq : ok_tm N (ag q) S) by typ.
  set (U := unconj E (g (f e)) e (g (f y)) y (eta e) (eta y)).
  assert (oU : op M (eqv E e y) S U) by (unfold U, S; split; [intros; unfold unconj, conj; typ|intros; unfold unconj, conj; push; reflexivity]).
  assert (s2 : same N S (U (L x)) (U (L q))) by (apply (op_same M N (eqv E e y) S U); auto; typ).
  assert (ux : same N S (U (L x)) (ag x)) by (unfold U, L, lower; apply unconj_conj; auto; typ).
  assert (uq : same N S (U (L q)) (ag q)) by (unfold U, L, lower; apply unconj_conj; auto; typ).
  assert (dUx : ok_tm N (U (L x)) S) by typ. assert (dUq : ok_tm N (U (L q)) S) by typ.
  assert (dgeN : ok_tm N (g (f e)) E) by typ. assert (dgyN : ok_tm N (g (f y)) E) by typ. assert (dEN : ok_ty N E) by typ.
  assert (tr := s_trans cell T rows name_refl N E wN ltac:(solve_last) (g (f e)) (g (f y))). assert (sy := s_sym cell T rows name_refl N E wN ltac:(solve_last) (g (f e)) (g (f y))). fold S in tr, sy.
  assert (s3 : same N S (ag x) (ag q)) by (apply (tr _ (U (L x))); auto; apply (tr _ (U (L q))); auto).
  (* and the action of g has a one-sided inverse too *)
  set (R := lower M E' E g f eps (f e) (f y)).
  assert (oR : op M S (eqv E' (f e) (f y)) R) by (unfold R, S; split; [intros; apply lower_ok; auto; typ|intros s r fs; rewrite lower_nat by auto; now push]).
  assert (r1 : same N (eqv E' (f e) (f y)) (R (ag x)) x) by (unfold R, ag; apply lower_act; auto; typ).
  assert (r2 : same N (eqv E' (f e) (f y)) (R (ag q)) q) by (unfold R, ag; apply lower_act; auto; typ).
  assert (r3 : same N (eqv E' (f e) (f y)) (R (ag x)) (R (ag q))) by (apply (op_same M N S (eqv E' (f e) (f y)) R); auto; typ).
  assert (dRx : ok_tm N (R (ag x)) (eqv E' (f e) (f y))) by typ. assert (dRq : ok_tm N (R (ag q)) (eqv E' (f e) (f y))) by typ. assert (feN : ok_tm N (f e) E') by typ. assert (fyN : ok_tm N (f y) E') by typ.
  assert (tr' := s_trans cell T rows name_refl N E' wN ltac:(solve_last) (f e) (f y)). assert (sy' := s_sym cell T rows name_refl N E' wN ltac:(solve_last) (f e) (f y)).
  apply (tr' _ (R (ag x))); auto. apply (tr' _ (R (ag q))); auto.
Qed.

(* p ↦ |f p|⁻¹ ; h, for h : f e ≡ z *)
Definition step (M : Ctx K) (E E' : Ty K) (f : Tm K -> Tm K) (e h y z p : Tm K) : Tm K := div E' (f e) (f y) z (act M E E' f e y p) h.
Lemma step_op M E E' f e h y z : ok_ctx M -> ok_ty M E -> ok_ty M E' -> last_gaps E = true -> last_gaps E' = true -> op M E E' f -> ok_tm M e E -> ok_tm M y E -> ok_tm M z E' -> ok_tm M h (eqv E' (f e) z) ->
  op M (eqv E e y) (eqv E' (f y) z) (step M E E' f e h y z).
Proof.
  intros wM dE dE' lE lE' o de dy dz dh. assert (oa := act_op M E E' f e y wM dE dE' ltac:(solve_last) ltac:(solve_last) o de dy). set (a := act M E E' f e y) in *.
  assert (dfe : ok_tm M (f e) E') by typ. assert (dfy : ok_tm M (f y) E') by typ. unfold step. fold a. split; [intros; typ|intros; now push].
Qed.
Theorem step_inverse M E E' f e h y z : ok_ctx M -> ok_ty M E -> ok_ty M E' -> last_gaps E = true -> last_gaps E' = true -> op M E E' f -> ok_tm M e E -> ok_tm M y E -> ok_tm M z E' -> ok_tm M h (eqv E' (f e) z) ->
  inverse M (eqv E e y) (eqv E' (f e) (f y)) (act M E E' f e y) -> inverse M (eqv E e y) (eqv E' (f y) z) (step M E E' f e h y z).
Proof.
  intros wM dE dE' lE lE' o de dy dz dh [g o' gf fg]. assert (oa := act_op M E E' f e y wM dE dE' ltac:(solve_last) ltac:(solve_last) o de dy). assert (os := step_op M E E' f e h y z wM dE dE' lE lE' o de dy dz dh). unfold step in *. set (a := act M E E' f e y) in *.
  assert (dfe : ok_tm M (f e) E') by typ. assert (dfy : ok_tm M (f y) E') by typ. set (A := eqv E' (f e) (f y)) in *. set (B := eqv E' (f y) z) in *. set (C := eqv E e y) in *.
  assert (tA : ok_ty M A) by (unfold A; typ). assert (tB : ok_ty M B) by (unfold B; typ). assert (tC : ok_ty M C) by (unfold C; typ).
  set (r := fun s => jn E' (f e) z (f y) h (inv E' (f y) z s)). assert (or : op M B A r) by (unfold r, A, B; split; [intros; typ|intros; now push]).
  set (d := fun q => div E' (f e) (f y) z q h). assert (od : op M A B d) by (unfold d, A, B; split; [intros; typ|intros; now push]).
  exists (fun s => g (r s)); [split; [intros; typ|intros; now push]|..].
  - intros N p a' dp. assert (wN := fst (fst a')). assert (dap : ok_tm N (a p) A) by typ. assert (x1 : same N A (r (d (a p))) (a p)) by (unfold r, d, A; apply over_back; auto; typ).
    assert (x2 := op_same M N A C g (r (d (a p))) (a p) wN tA tC ltac:(solve_last) ltac:(solve_last) o' a' ltac:(typ) dap x1). change (div E' (f e) (f y) z (a p) h) with (d (a p)).
    unfold C in *. apply (s_trans cell T rows name_refl N E wN ltac:(solve_last) e y _ (g (a p))); try typ. apply gf; auto.
  - intros N s a' ds. assert (wN := fst (fst a')). assert (drs : ok_tm N (r s) A) by typ. assert (x1 := fg N (r s) a' drs).
    assert (x2 := op_same M N A B d (a (g (r s))) (r s) wN tA tB ltac:(solve_last) ltac:(solve_last) od a' ltac:(typ) drs x1). change (div E' (f e) (f y) z (a (g (r s))) h) with (d (a (g (r s)))).
    assert (x3 : same N B (d (r s)) s) by (unfold r, d, B; apply back_over; auto; typ).
    assert (y1 : ok_tm N (d (a (g (r s)))) B) by typ. assert (y2 : ok_tm N (d (r s)) B) by typ.
    unfold B in *. apply (s_trans cell T rows name_refl N E' wN ltac:(solve_last) (f y) z _ (d (r s))); auto; typ.
Qed.

(* Any two elements over z are joined, any two joins of them are, and so on for n levels *)
Fixpoint joined (n : nat) (M : Ctx K) (E E' : Ty K) (f : Tm K -> Tm K) (z : Tm K) : Type := match n with
  | 0 => unit
  | S n => forall N e h y h', above M N -> ok_tm N e E -> ok_tm N h (eqv E' (f e) z) -> ok_tm N y E -> ok_tm N h' (eqv E' (f y) z) ->
    { p & { k & ok_tm N p (eqv E e y) * ok_tm N k (eqv (eqv E' (f y) z) (step N E E' f e h y z p) h') }%type } *
    joined n N (eqv E e y) (eqv E' (f y) z) (step N E E' f e h y z) h' end.
Theorem all_joined n : forall M E E' f z, ok_ctx M -> ok_ty M E -> ok_ty M E' -> last_gaps E = true -> last_gaps E' = true -> ok_tm M z E' -> op M E E' f ->
  (forall N e y, above M N -> ok_tm N e E -> ok_tm N y E -> inverse N (eqv E e y) (eqv E' (f e) (f y)) (act N E E' f e y)) -> joined n M E E' f z.
Proof.
  induction n as [|n IH]; intros M E E' f z wM dE dE' lE lE' dz o acts; [exact tt|]. intros N e h y h' a de dh dy dh'. assert (wN := fst (fst a)).
  assert (oN := op_up M N E E' f a o). assert (tE : ok_ty N E) by typ. assert (tE' : ok_ty N E') by typ. assert (dzN : ok_tm N z E') by typ. assert (here := above_here T N wN).
  assert (os := step_op N E E' f e h y z wN tE tE' ltac:(solve_last) ltac:(solve_last) oN de dy dzN dh). assert (iv := step_inverse N E E' f e h y z wN tE tE' ltac:(solve_last) ltac:(solve_last) oN de dy dzN dh (acts N e y a de dy)).
  split.
  - destruct (f_back iv N h' here dh') as [k dk]. exists (back iv h'), k. split; [exact (op_ty (back_op iv) N h' here dh')|exact dk].
  - assert (t1 : ok_ty N (eqv E e y)) by typ. assert (t2 : ok_ty N (eqv E' (f y) z)) by typ. apply IH; auto. intros N' p q a' dp dq. assert (wN' := fst (fst a')).
    set (s := step N E E' f e h y z) in *. assert (oN' := op_up N N' _ _ s a' os). assert (t1' : ok_ty N' (eqv E e y)) by exact (snd a' _ t1). assert (t2' : ok_ty N' (eqv E' (f y) z)) by exact (snd a' _ t2).
    apply act_inverse; auto. destruct iv as [g og gf fg]. exists g; [now apply (op_up N N')|intros; apply gf; auto; up|intros; apply fg; auto; up].
Qed.

(* Inv(t), for t : x → y in the cells B: the elements over t of c ↦ |c| *)
Section Arrow.
Context (G : Ctx K) (B : Ty K) (x y : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B) (dy : ok_tm G y B).
Local Notation C := (eqv B x y). Local Notation W := (arr B x y). Local Notation ar := (arrow_of cell B x y). Local Notation im := (arrow_cell B x y).
Lemma arrow_op : op G C W ar.
Proof.
  split.
  - intros N c a dc. apply (arrow_ok cell T rows name_refl); [apply (refl_any cell T rows name_refl N B)|..]; typ.
  - intros s c fs. rewrite (arrow_subst_any cell B x y c s) by lists_tac. now push.
Qed.
Lemma arrow_action N c c' : above G N -> ok_tm N c C -> ok_tm N c' C -> inverse N (eqv C c c') (eqv W (ar c) (ar c')) (act N C W ar c c').
Proof.
  intros a dc dc'. assert (wN := fst (fst a)). assert (tB : ok_ty N B) by typ. assert (xN : ok_tm N x B) by typ. assert (yN : ok_tm N y B) by typ.
  assert (o := arrow_op). assert (oN := op_up G N C W ar a o). assert (dC : ok_ty N C) by typ. assert (dW : ok_ty N W) by now apply arr_ok.
  destruct (arrow_cell_inverse cell T rows name_refl unit_shape then_shape N B x y c wN hB tB xN yN dc) as [g [k [h [[dg dk] dh]]]].
  assert (dac : ok_tm N (ar c) W) by typ. assert (dac' : ok_tm N (ar c') W) by typ. assert (here := above_here T N wN).
  assert (oa := act_op N C W ar c c' wN dC dW ltac:(solve_last) ltac:(solve_last) oN dc dc').
  assert (oi : op N (eqv C c c') (eqv W (ar c) (ar c')) (im c c')).
  { split; [intros; apply (arrow_cell_ok cell T rows name_refl); auto; typ|intros s p fs]. rewrite (arrow_cell_subst cell T rows name_refl N B hB tB x y c c' p s). now push. }
  (* the action is |·| on cells of type ≡ *)
  assert (agree : forall N' p, above N N' -> ok_tm N' p (eqv C c c') -> same N' (eqv W (ar c) (ar c')) (act N C W ar c c' p) (im c c' p)).
  { intros N' p a' dp. assert (wN' := fst (fst a')). assert (cN : ok_tm N' c C) by typ. assert (c'N : ok_tm N' c' C) by typ. assert (tC : ok_ty N' C) by typ.
    assert (b : same N (eqv W (ar c) (ar c)) (act N C W ar c c (refl_ C c)) (im c c (refl_ C c))).
    { assert (q1 := act_refl N C W ar c wN dC dW oN dc ltac:(solve_last) ltac:(solve_last)). assert (q2 := arrow_cell_refl cell T rows name_refl N B hB tB x y c wN xN yN dc).
      assert (dr : ok_tm N (refl_ C c) (eqv C c c)) by typ. assert (t1 := act_ok N C W ar c wN dC dW oN dc ltac:(solve_last) ltac:(solve_last) N c (refl_ C c) here dc dr). assert (t2 := arrow_cell_ok cell T rows name_refl N B hB tB x y c c (refl_ C c) wN xN yN dc dc dr).
      apply (s_trans cell T rows name_refl N W wN ltac:(solve_last) (ar c) (ar c) _ (refl_ W (ar c))); try typ. apply (s_sym cell T rows name_refl N W wN ltac:(solve_last) (ar c) (ar c)); auto; typ. }
    destruct b as [b db]. assert (dbN : ok_tm N' b (eqv (eqv W (ar c) (ar c)) (act N C W ar c c (refl_ C c)) (im c c (refl_ C c)))) by typ.
    apply (by_ind N' C c (fun c' p => eqv (eqv W (ar c) (ar c')) (act N C W ar c c' p) (im c c' p)) b c' p); auto.
    - intros N2 y' p' a2 d1 d2. assert (a3 := above_trans T N N' N2 a' a2). assert (cN2 : ok_tm N2 c C) by typ. typ; [apply act_ok; auto|apply (arrow_cell_ok cell T rows name_refl); auto; typ].
    - intros s y' p' fs. assert (fs' := fixes_up N N' s a' fs). push. rewrite act_nat by auto. rewrite (arrow_cell_subst cell T rows name_refl N B hB tB x y c y' p' s). now push. }
  set (g' := fun q => subst_tm g (put N c' q)).
  assert (og : op N (eqv W (ar c) (ar c')) (eqv C c c') g').
  { unfold g'. split.
    - intros N' q a' dq. pose proof (put_typed cell T rows name_refl N B x y c wN hB tB xN yN dc N' c' q g _ a' ltac:(typ) dq dg) as d. unfold cells_at in d. assert (f := put_fixes T N c' q). revert d. push. rewrite put_var0. auto.
    - intros s q fs. rewrite (put_natural cell T N B x y c wN g _ c' q s dg fs). now push. }
  exists g'; [exact og|..].
  - intros N' p a' dp. assert (wN' := fst (fst a')). assert (t := agree N' p a' dp).
    assert (e1 := op_same N N' (eqv W (ar c) (ar c')) (eqv C c c') g' (act N C W ar c c' p) (im c c' p) wN' ltac:(typ) ltac:(typ) ltac:(solve_last) ltac:(solve_last) og a' ltac:(typ) ltac:(typ) t).
    assert (e2 : same N' (eqv C c c') (g' (im c c' p)) p).
    { assert (into : ok_sub N' (put N c' p) (cells N B x y c)).
      { unfold put, cells, cells_at. constructor; [constructor; [apply (sub_above T N N'); [exact a'|now apply ids_into]|]|].
        - rewrite (proj1 (subst_ids _)). typ.
        - assert (f : fixes N (sub_extend (ids (len N)) c')) by (apply fixes_more; [apply fixes_ids|rewrite ids_len; lia]). push. replace (subst_tm (var (len N)) (sub_extend (ids (len N)) c')) with c'; [exact dp|]. cbn [subst_tm]. symmetry. apply sub_last, ids_len. }
      assert (sd := sides cell T rows name_refl N B x y c wN hB tB xN yN dc). destruct sd as [[[[[aN _] _] _] _] _].
      pose proof (tm_subst K T _ _ _ into (ctx_scope K T _ (fst (fst aN))) _ _ dh) as d. assert (f := put_fixes T N c' p). exists (subst_tm h (put N c' p)). revert d. unfold cells_at. push.
      rewrite (put_natural cell T N B x y c wN g _ _ _ _ dg f), (arrow_cell_subst cell T rows name_refl N B hB tB x y c), put_var0, put_var1. push. auto. }
    apply (s_trans cell T rows name_refl N' C wN' ltac:(solve_last) c c' _ (g' (im c c' p))); auto; typ.
  - intros N' q a' dq. assert (wN' := fst (fst a')). assert (dgq : ok_tm N' (g' q) (eqv C c c')) by typ. assert (t := agree N' (g' q) a' dgq).
    assert (e2 : same N' (eqv W (ar c) (ar c')) (im c c' (g' q)) q).
    { pose proof (put_typed cell T rows name_refl N B x y c wN hB tB xN yN dc N' c' q k _ a' ltac:(typ) dq dk) as d. assert (f := put_fixes T N c' q). exists (subst_tm k (put N c' q)). revert d. unfold images_at. push.
      rewrite (arrow_cell_subst cell T rows name_refl N B hB tB x y c), put_var0, put_var1. push. auto. }
    apply (s_trans cell T rows name_refl N' W wN' ltac:(solve_last) (ar c) (ar c') _ (im c c' (g' q))); auto; typ.
Qed.
Theorem arrow_property t n : ok_tm G t W -> joined n G C W ar t.
Proof.
  intros dt. apply all_joined; auto; [typ|now apply arr_ok|exact arrow_op|exact arrow_action].
Qed.
End Arrow.
End Levels.
Print Assumptions arrow_property.
