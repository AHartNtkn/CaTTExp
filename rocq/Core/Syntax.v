(* Syntax of the kernel without marks, for any table of formers.

   Types are ⋆, t →_A u and t ≡_A u (the invertible cells). No table adds a
   type. Terms are variables, coherences and formers. The
   coherences over contexts with ≡ are formers (Core/Contract.v).

   A former k⟨I⟩[σ] is a closed head applied to a substitution. The index I is
   closed data. Substitution stops at an index, as it stops at the context and
   the type of a coherence, so there are no binders. Indices are de Bruijn
   levels, counted from the left. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
Import ListNotations.

(* Labels on the entries of an index context (notes/kernel-without-marks.md
   §1.1): which entries of a cone, or cells of a planar context, are ≡. They
   are data that a former's own rule reads. No rule propagates them. [gone] is on
   the cells that the general form of Core/Contract.v contracts. *)
Inductive label := inv | ps | mix (lo gap hi : nat) | gone.
Definition labels := list (nat * label).
Definition label_eqb a b := match a, b with
  | inv, inv | ps, ps => true
  | mix a b c, mix a' b' c' => Nat.eqb a a' && (Nat.eqb b b' && Nat.eqb c c')
  | gone, gone => true
  | _, _ => false end.
Fixpoint labels_eqb (xs ys : labels) : bool := match xs, ys with
  | [], [] => true
  | (i, a) :: xs, (j, b) :: ys => Nat.eqb i j && (label_eqb a b && labels_eqb xs ys)
  | _, _ => false end.
Lemma label_eqb_sound a b : label_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; auto.
  rewrite !andb_true_iff, !Nat.eqb_eq. intros [-> [-> ->]]. reflexivity.
Qed.
Lemma labels_eqb_sound xs : forall ys, labels_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|[i a] xs IH]; intros [|[j b] ys]; cbn; try discriminate; auto.
  rewrite !andb_true_iff, Nat.eqb_eq. intros [-> [e f]]. now rewrite (label_eqb_sound _ _ e), (IH _ f).
Qed.

Section Syntax.
Context (K : Type).
Inductive Ty : Type :=
| star : Ty
| arrg : Ty -> Tm -> Tm -> nat -> Ty
| eqv : Ty -> Tm -> Tm -> Ty
with Tm : Type :=
| var : nat -> Tm
| coh : Ctx -> Ty -> Sub -> Tm
| former : K -> Data -> Sub -> Tm
with Ctx : Type :=
| empty : Ctx
| extend : Ctx -> Ty -> Ctx
with Sub : Type :=
| sub_empty : Sub
| sub_extend : Sub -> Tm -> Sub
with Data : Type :=
| d_nil : Data
| d_ctx : Ctx -> labels -> Data -> Data
| d_ty : Ty -> Data -> Data
| d_tm : Tm -> Data -> Data
| d_sub : Sub -> Data -> Data.
Scheme Ty_ind_mut := Induction for Ty Sort Prop
with Tm_ind_mut := Induction for Tm Sort Prop
with Ctx_ind_mut := Induction for Ctx Sort Prop
with Sub_ind_mut := Induction for Sub Sort Prop
with Data_ind_mut := Induction for Data Sort Prop.
Combined Scheme syntax_data_ind from Ty_ind_mut, Tm_ind_mut, Ctx_ind_mut, Sub_ind_mut, Data_ind_mut.
(* The gap of a cell between maps (S127; spec/kernel-summary.md §8, "Gaps"). arrg B t u g
   is t →_g u. For B = ⋆ the gap is 0. For B a type of maps (X⃗ ▸ Z) with n inputs it is
   the gap in which the cell stands, counted from the last: 0 is the gap after the last
   input, n the gap before the first. Above that it is the gap of B. arr is gap 0, the
   last gap, which is how every directed cell was read before gaps were recorded. *)
Local Abbreviation arr A t u := (arrg A t u 0).

(* What substitution reaches: types, terms and substitutions *)
Lemma syntax_ind (P : Ty -> Prop) (Q : Tm -> Prop) (S : Sub -> Prop) :
  P star -> (forall A, P A -> forall t, Q t -> forall u, Q u -> forall g, P (arrg A t u g)) ->
  (forall A, P A -> forall t, Q t -> forall u, Q u -> P (eqv A t u)) ->
  (forall i, Q (var i)) -> (forall D A s, S s -> Q (coh D A s)) -> (forall k ix s, S s -> Q (former k ix s)) ->
  S sub_empty -> (forall s, S s -> forall t, Q t -> S (sub_extend s t)) ->
  (forall A, P A) /\ (forall t, Q t) /\ (forall s, S s).
Proof.
  intros. pose proof (syntax_data_ind P Q (fun _ => True) S (fun _ => True)) as all. repeat split; apply all; auto.
Qed.

Fixpoint len (G : Ctx) : nat := match G with empty => 0 | extend G _ => S (len G) end.
Fixpoint sub_len (s : Sub) : nat := match s with sub_empty => 0 | sub_extend s _ => S (sub_len s) end.
Fixpoint lookup (G : Ctx) (i : nat) : option Ty :=
  match G with empty => None | extend G A => if Nat.eqb i (len G) then Some A else lookup G i end.
Fixpoint sub_lookup (s : Sub) (i : nat) : Tm :=
  match s with sub_empty => var i | sub_extend s t => if Nat.eqb i (sub_len s) then t else sub_lookup s i end.
Fixpoint subst_tm (t : Tm) (s : Sub) : Tm := match t with
  | var i => sub_lookup s i
  | coh D A r => coh D A (compose r s)
  | former k ix r => former k ix (compose r s) end
with compose (r s : Sub) {struct r} : Sub := match r with
  | sub_empty => sub_empty
  | sub_extend r t => sub_extend (compose r s) (subst_tm t s) end.
Fixpoint subst_ty (A : Ty) (s : Sub) : Ty := match A with
  | star => star
  | arrg B t u g => arrg (subst_ty B s) (subst_tm t s) (subst_tm u s) g
  | eqv B t u => eqv (subst_ty B s) (subst_tm t s) (subst_tm u s) end.
Fixpoint ids (n : nat) : Sub := match n with 0 => sub_empty | S m => sub_extend (ids m) (var m) end.
Fixpoint dim (A : Ty) : nat := match A with star => 0 | arrg B _ _ _ | eqv B _ _ => S (dim B) end.

(* Only variables below n *)
Fixpoint tm_in (n : nat) (t : Tm) : bool := match t with
  | var i => Nat.ltb i n | coh _ _ s | former _ _ s => sub_in n s end
with sub_in n (s : Sub) : bool := match s with sub_empty => true | sub_extend s t => sub_in n s && tm_in n t end.
Fixpoint ty_in n (A : Ty) : bool := match A with
  | star => true | arrg B t u _ | eqv B t u => ty_in n B && (tm_in n t && tm_in n u) end.
Fixpoint ctx_in (G : Ctx) : bool := match G with empty => true | extend G A => ctx_in G && ty_in (len G) A end.

Context (eqb_const : K -> K -> bool).
Fixpoint eqb_ty (A B : Ty) {struct A} : bool := match A, B with
  | star, star => true
  | arrg A t u g, arrg B t' u' g' => Nat.eqb g g' && (eqb_ty A B && (eqb_tm t t' && eqb_tm u u'))
  | eqv A t u, eqv B t' u' => eqb_ty A B && (eqb_tm t t' && eqb_tm u u')
  | _, _ => false end
with eqb_tm (t u : Tm) {struct t} : bool := match t, u with
  | var i, var j => Nat.eqb i j
  | coh G A s, coh D B r => eqb_ctx G D && (eqb_ty A B && eqb_sub s r)
  | former k ix s, former l iy r => eqb_const k l && (eqb_data ix iy && eqb_sub s r)
  | _, _ => false end
with eqb_ctx (G D : Ctx) {struct G} : bool := match G, D with
  | empty, empty => true | extend G A, extend D B => eqb_ctx G D && eqb_ty A B | _, _ => false end
with eqb_sub (s r : Sub) {struct s} : bool := match s, r with
  | sub_empty, sub_empty => true | sub_extend s t, sub_extend r u => eqb_sub s r && eqb_tm t u | _, _ => false end
with eqb_data (d e : Data) {struct d} : bool := match d, e with
  | d_nil, d_nil => true
  | d_ctx G ms d, d_ctx D ns e => eqb_ctx G D && (labels_eqb ms ns && eqb_data d e)
  | d_ty A d, d_ty B e => eqb_ty A B && eqb_data d e
  | d_tm t d, d_tm u e => eqb_tm t u && eqb_data d e
  | d_sub s d, d_sub r e => eqb_sub s r && eqb_data d e
  | _, _ => false end.
Hypothesis eqb_const_sound : forall k l, eqb_const k l = true -> k = l.
Lemma eqb_sound :
  (forall A B, eqb_ty A B = true -> A = B) /\ (forall t u, eqb_tm t u = true -> t = u) /\
  (forall G D, eqb_ctx G D = true -> G = D) /\ (forall s r, eqb_sub s r = true -> s = r) /\
  (forall d e, eqb_data d e = true -> d = e).
Proof.
  apply syntax_data_ind; intros; subst;
    match goal with H : _ = true |- _ => revert H end;
    match goal with
    | |- context [eqb_ty _ ?x] => destruct x | |- context [eqb_tm _ ?x] => destruct x
    | |- context [eqb_ctx _ ?x] => destruct x | |- context [eqb_sub _ ?x] => destruct x
    | |- context [eqb_data _ ?x] => destruct x end;
    simpl; try discriminate; intro test;
    repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H as [? ?] end;
    try apply Nat.eqb_eq in test;
    repeat match goal with H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst end; f_equal; eauto using labels_eqb_sound.
Qed.
Hypothesis eqb_const_refl : forall k, eqb_const k k = true.
Lemma labels_eqb_refl ms : labels_eqb ms ms = true.
Proof. induction ms as [|[i []] ms IH]; cbn; rewrite ?Nat.eqb_refl, ?Bool.eqb_reflx; auto. Qed.
Lemma eqb_refl :
  (forall A, eqb_ty A A = true) /\ (forall t, eqb_tm t t = true) /\ (forall G, eqb_ctx G G = true) /\
  (forall s, eqb_sub s s = true) /\ (forall d, eqb_data d d = true).
Proof.
  apply syntax_data_ind; intros; cbn; rewrite ?eqb_const_refl, ?labels_eqb_refl, ?Nat.eqb_refl;
    repeat match goal with H : _ = true |- _ => rewrite H; clear H end; reflexivity.
Qed.
End Syntax.
Arguments star {K}. Arguments arrg {K}. Arguments eqv {K}.
Abbreviation arr A t u := (@arrg _ A t u 0).
(* arr as a function of three arguments, for the places that take a cell former *)
Abbreviation arr_last := (fun A t u => @arrg _ A t u 0).
Arguments var {K}. Arguments coh {K}. Arguments former {K}. Arguments empty {K}. Arguments extend {K}.
Arguments sub_empty {K}. Arguments sub_extend {K}. Arguments d_nil {K}. Arguments d_ctx {K}. Arguments d_ty {K}.
Arguments d_tm {K}. Arguments d_sub {K}. Arguments len {K}. Arguments sub_len {K}. Arguments lookup {K}.
Arguments sub_lookup {K}. Arguments subst_tm {K}. Arguments compose {K}. Arguments subst_ty {K}. Arguments ids {K}.
Arguments dim {K}. Arguments tm_in {K}. Arguments sub_in {K}. Arguments ty_in {K}. Arguments ctx_in {K}.

Definition is_var {K} (t : Tm K) : bool := match t with var _ => true | _ => false end.

Section Laws.
Context {K : Type}.
Implicit Types (s r q : Sub K) (t u : Tm K) (A : Ty K) (G : Ctx K).
Lemma compose_len r s : sub_len (compose r s) = sub_len r.
Proof. induction r; cbn; auto. Qed.
Lemma ids_len n : sub_len (@ids K n) = n.
Proof. induction n; cbn; auto. Qed.
Lemma lookup_compose r s i : i < sub_len r -> sub_lookup (compose r s) i = subst_tm (sub_lookup r i) s.
Proof.
  induction r as [|r IH t]; cbn; [lia|]. rewrite compose_len. intros h.
  destruct (Nat.eqb_spec i (sub_len r)); auto. apply IH. lia.
Qed.
Ltac parts := repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
Lemma assoc :
  (forall A r s, ty_in (sub_len r) A = true -> subst_ty (subst_ty A r) s = subst_ty A (compose r s)) /\
  (forall t r s, tm_in (sub_len r) t = true -> subst_tm (subst_tm t r) s = subst_tm t (compose r s)) /\
  (forall q r s, sub_in (sub_len r) q = true -> compose (compose q r) s = compose q (compose r s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_in tm_in sub_in] in *; parts; f_equal; auto.
  apply Nat.ltb_lt in H. symmetry. now apply lookup_compose.
Qed.
(* An unused last entry can be dropped. *)
Lemma unused :
  (forall A r t, ty_in (sub_len r) A = true -> subst_ty A (sub_extend r t) = subst_ty A r) /\
  (forall u r t, tm_in (sub_len r) u = true -> subst_tm u (sub_extend r t) = subst_tm u r) /\
  (forall q r t, sub_in (sub_len r) q = true -> compose q (sub_extend r t) = compose q r).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_in tm_in sub_in sub_lookup] in *; parts; f_equal; auto.
  apply Nat.ltb_lt in H. destruct (Nat.eqb_spec i (sub_len r)); [lia|auto].
Qed.
Lemma in_more n m : n <= m ->
  (forall A, ty_in n A = true -> @ty_in K m A = true) /\ (forall t, tm_in n t = true -> @tm_in K m t = true) /\
  (forall s, sub_in n s = true -> @sub_in K m s = true).
Proof.
  intros le. apply syntax_ind; intros; cbn [ty_in tm_in sub_in] in *; parts; rewrite ?andb_true_iff; auto.
  match goal with H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H end. apply Nat.ltb_lt. lia.
Qed.
Lemma subst_in m :
  (forall A r, ty_in (sub_len r) A = true -> sub_in m r = true -> @ty_in K m (subst_ty A r) = true) /\
  (forall t r, tm_in (sub_len r) t = true -> sub_in m r = true -> @tm_in K m (subst_tm t r) = true) /\
  (forall q r, sub_in (sub_len r) q = true -> sub_in m r = true -> @sub_in K m (compose q r) = true).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_in tm_in sub_in] in *; parts; rewrite ?andb_true_iff; auto.
  apply Nat.ltb_lt in H. revert H H0. clear. induction r as [|r IH t]; cbn [sub_len sub_lookup sub_in]; [lia|]. intros below all. parts.
  destruct (Nat.eqb_spec i (sub_len r)); [assumption|]. apply IH; [lia|assumption].
Qed.
Lemma ids_in n m : n <= m -> @sub_in K m (ids n) = true.
Proof. induction n; cbn; intros le; auto. rewrite IHn by lia. now apply Nat.ltb_lt. Qed.
Lemma dim_subst (A : Ty K) s : dim (subst_ty A s) = dim A.
Proof. induction A; cbn; auto. Qed.
Lemma ids_lookup n i : @sub_lookup K (ids n) i = var i.
Proof. induction n; cbn; auto. rewrite ids_len. destruct (Nat.eqb_spec i n); [now subst|auto]. Qed.
Lemma subst_ids n :
  (forall A, @subst_ty K A (ids n) = A) /\ (forall t, @subst_tm K t (ids n) = t) /\ (forall s, @compose K s (ids n) = s).
Proof. apply syntax_ind; intros; cbn [subst_ty subst_tm compose]; try congruence. apply ids_lookup. Qed.
Lemma compose_ids s : compose (ids (sub_len s)) s = s.
Proof.
  induction s as [|s IH t]; cbn [sub_len ids compose subst_tm sub_lookup]; auto. rewrite Nat.eqb_refl. f_equal.
  rewrite <- IH at 3. apply unused. now apply ids_in.
Qed.
Lemma lookup_below G i A : lookup G i = Some A -> i < len G.
Proof. induction G; cbn; [discriminate|]. destruct (Nat.eqb_spec i (len G)); [lia|]. intros e. specialize (IHG e). lia. Qed.
Lemma lookup_in G i A : ctx_in G = true -> lookup G i = Some A -> ty_in i A = true.
Proof.
  induction G as [|G IH B]; cbn; [discriminate|]. intros h. parts. destruct (Nat.eqb_spec i (len G)) as [->|]; auto. now intros [= <-].
Qed.
End Laws.
Ltac parts := repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end.
(* Split a cell type whose gap is a variable into the last gap and the others. *)
Ltac gap_cases := repeat match goal with
  | |- context [arrg _ _ _ ?g] => is_var g; destruct g
  | H : context [arrg _ _ _ ?g] |- _ => is_var g; destruct g end.
