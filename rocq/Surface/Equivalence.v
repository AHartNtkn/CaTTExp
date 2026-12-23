From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import TypingWith Pasting Weakening Subst GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Surface.Words.
Import ListNotations.

(* The surface relation ≈ and the theory T_≈ of notes/surface-faithfulness.md §1,
   over the kernel T of Kernel/Typing.v with any table of formers.

   One step of ≈ relates raw expressions. It rewrites any set of subexpressions
   at once by (i), (i′) or (ii), and does so in every argument of every former.
   ≈ is the transitive closure of a step between typed expressions. The text
   defines ≈ and T_≈ together, and asks for a chain in each argument with
   typed members there. Here the whole expression is typed at each member of
   a chain, and a change in one argument is a chain of changes of the whole
   expression. The two readings are not compared here.

   Proved: a step is reflexive and symmetric, and stable under substitution on
   both sides. T is contained in T_≈, ≈ is an equivalence relation, and
   conversion holds along ≈. Not proved: that a substitution typed in T_≈
   preserves the typing of T_≈.

   Two things are parameters:
   - [same_value G t u]: t and u have the same value in V_∞. V_∞ is not
     formalized, so nothing here says what this relation is. It is used for
     pure terms only, as in (i′).
   - [comparable k ix ix']: the condition on two indices of a former that are
     related argument by argument. The text needs one for index contexts and
     filler tables, which are compared literally, and for (BREP-cone). *)
Section Surface.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K).
Context (same_value : Ctx K -> Tm K -> Tm K -> Prop).
Context (comparable : K -> Data K -> Data K -> Prop).
Local Abbreviation alone D := (top sig [] (len D)).
Local Abbreviation okctx := (ok_ctx sig kit).
Local Abbreviation okty := (ok_ty sig kit).
Local Abbreviation oktm := (ok_tm sig kit).
Local Abbreviation oksub := (ok_sub sig kit).

(* Terms without formers *)
Fixpoint pure_ty (A : Ty K) : Prop :=
  match A with star => True | arr B t u => pure_ty B /\ pure_tm t /\ pure_tm u end
with pure_tm t : Prop :=
  match t with
  | var _ => True
  | coh D A s => pure_ctx D /\ pure_ty A /\ pure_sub s
  | cst _ | former _ _ _ => False
  end
with pure_ctx G : Prop :=
  match G with empty => True | extend G A => pure_ctx G /\ pure_ty A end
with pure_sub s : Prop :=
  match s with sub_empty => True | sub_extend s t => pure_sub s /\ pure_tm t end.

(* Typing in T, in a context by itself *)
Definition in_T G (c : cell) : Prop := inhabited (oktm (alone G) G (snd c) (fst c)).

(* ** The clauses *)
Inductive clause : Tm K -> Tm K -> Prop :=
(* (i) *)
| clause_word G c d s : word_eq (variable G) (in_T G) c d -> sub_len K s = len G ->
    clause (subst_tm K (snd c) s) (subst_tm K (snd d) s)
(* (ii): a coherence between equal words is an identity *)
| clause_unit D A l r s : pasting D -> word_eq (variable D) (in_T D) (A, l) (A, r) ->
    sub_len K s = len D ->
    clause (coh D (arr A l r) s) (subst_tm K (snd (one (A, l))) s)
(* (i′) *)
| clause_value G A B l r s : pure_ctx G -> pure_tm l -> pure_tm r ->
    in_T G (A, l) -> in_T G (B, r) -> same_value G l r -> sub_len K s = len G ->
    clause (subst_tm K l s) (subst_tm K r s).

(* ** One step *)
Inductive step_ty : Ty K -> Ty K -> Prop :=
| step_star : step_ty star star
| step_arr A A' t t' u u' : step_ty A A' -> step_tm t t' -> step_tm u u' ->
    step_ty (arr A t u) (arr A' t' u')
with step_tm : Tm K -> Tm K -> Prop :=
| step_clause t u : clause t u -> step_tm t u
| step_back t u : clause t u -> step_tm u t
| step_var i : step_tm (var i) (var i)
| step_cst k : step_tm (cst k) (cst k)
| step_coh D D' A A' s s' : step_ctx D D' -> step_ty A A' -> step_sub s s' ->
    step_tm (coh D A s) (coh D' A' s')
| step_former k ix ix' s s' : step_data ix ix' -> comparable k ix ix' -> step_sub s s' ->
    step_tm (former k ix s) (former k ix' s')
with step_ctx : Ctx K -> Ctx K -> Prop :=
| step_empty : step_ctx empty empty
| step_extend G G' A A' : step_ctx G G' -> step_ty A A' -> step_ctx (extend G A) (extend G' A')
with step_sub : Sub K -> Sub K -> Prop :=
| step_nil : step_sub sub_empty sub_empty
| step_snoc s s' t t' : step_sub s s' -> step_tm t t' -> step_sub (sub_extend s t) (sub_extend s' t')
with step_data : Data K -> Data K -> Prop :=
| step_d_nil : step_data d_nil d_nil
| step_d_ctx G G' ms r r' : step_ctx G G' -> step_data r r' -> step_data (d_ctx G ms r) (d_ctx G' ms r')
| step_d_ty A A' r r' : step_ty A A' -> step_data r r' -> step_data (d_ty A r) (d_ty A' r')
| step_d_tm t t' r r' : step_tm t t' -> step_data r r' -> step_data (d_tm t r) (d_tm t' r')
| step_d_sub s s' r r' : step_sub s s' -> step_data r r' -> step_data (d_sub s r) (d_sub s' r').

Scheme step_ty_mut := Induction for step_ty Sort Prop
with step_tm_mut := Induction for step_tm Sort Prop
with step_ctx_mut := Induction for step_ctx Sort Prop
with step_sub_mut := Induction for step_sub Sort Prop
with step_data_mut := Induction for step_data Sort Prop.
Combined Scheme step_ind from step_ty_mut, step_tm_mut, step_ctx_mut, step_sub_mut, step_data_mut.

(* The congruence rule that fits the goal *)
Ltac congruent := first [apply step_former|apply step_coh|apply step_var|apply step_cst|constructor]; auto.

Hypothesis comparable_refl : forall k ix, comparable k ix ix.
Hypothesis comparable_sym : forall k ix ix', comparable k ix ix' -> comparable k ix' ix.

Lemma step_refl : (forall A, step_ty A A) /\ (forall t, step_tm t t) /\ (forall G, step_ctx G G) /\
  (forall s, step_sub s s) /\ (forall ix, step_data ix ix).
Proof. apply syntax_data_ind; intros; congruent. Qed.
Definition step_ty_refl := proj1 step_refl.
Definition step_tm_refl := proj1 (proj2 step_refl).
Definition step_sub_refl := proj1 (proj2 (proj2 (proj2 step_refl))).

Lemma step_sym : (forall A B, step_ty A B -> step_ty B A) /\ (forall t u, step_tm t u -> step_tm u t) /\
  (forall G D, step_ctx G D -> step_ctx D G) /\ (forall s r, step_sub s r -> step_sub r s) /\
  (forall ix ix', step_data ix ix' -> step_data ix' ix).
Proof. apply step_ind; intros; first [now apply step_back | now apply step_clause | congruent]. Qed.

Lemma step_ctx_len G D : step_ctx G D -> len G = len D.
Proof. induction 1; cbn; congruence. Qed.
Lemma step_sub_len s r : step_sub s r -> sub_len K s = sub_len K r.
Proof. induction 1; cbn; congruence. Qed.

(* ** A step is stable under substitution, on both sides *)
Lemma in_T_scoped G c : in_T G c -> scoped_tm (len G) (snd c) /\ scoped_ty (len G) (fst c).
Proof. intros [typed]. exact (ok_tm_scope sig kit _ _ _ _ typed). Qed.

Lemma one_scoped n (c : @cell K) : scoped_tm n (snd c) -> scoped_ty n (fst c) -> scoped_tm n (snd (one c)).
Proof.
  intros ct cA. unfold one. cbn [snd scoped_tm]. apply of_list_scoped; [|exact I].
  unfold tower. apply Forall_app. split; [|now constructor].
  clear ct. induction (fst c) as [|A IH t u]; [constructor|]. destruct cA as (a & b & d).
  cbn. apply Forall_app. split; [now apply IH|]. now repeat constructor.
Qed.

Lemma clause_subst t u s : clause t u -> clause (subst_tm K t s) (subst_tm K u s).
Proof.
  intros [G c d r eq le|D A l r r0 p eq le|G A B l r r0 pG pl pr tl tr same le].
  - destruct (word_eq_ends _ _ _ _ eq) as [[_ one] [_ two]].
    apply (in_T_scoped G) in one as [one _], two as [two _].
    rewrite !subst_tm_assoc by (rewrite le; assumption).
    apply (clause_word G); [exact eq|]. now rewrite compose_length.
  - destruct (word_eq_ends _ _ _ _ eq) as [[_ here] _]. apply (in_T_scoped D) in here as [ht hA].
    rewrite (subst_tm_assoc (snd (one (A, l)))) by (rewrite le; now apply one_scoped).
    cbn [subst_tm]. apply clause_unit; [exact p|exact eq|]. now rewrite compose_length.
  - pose proof (proj1 (in_T_scoped G _ tl)). pose proof (proj1 (in_T_scoped G _ tr)).
    rewrite !subst_tm_assoc by (rewrite le; assumption).
    eapply clause_value; eauto. now rewrite compose_length.
Qed.

Lemma step_subst s :
  (forall A B, step_ty A B -> step_ty (subst_ty A s) (subst_ty B s)) /\
  (forall t u, step_tm t u -> step_tm (subst_tm K t s) (subst_tm K u s)) /\
  (forall G D, step_ctx G D -> True) /\
  (forall r r', step_sub r r' -> step_sub (compose K r s) (compose K r' s)) /\
  (forall ix ix', step_data ix ix' -> True).
Proof.
  apply step_ind; intros; cbn [subst_ty subst_tm compose]; try exact I;
    first [now apply step_clause, clause_subst | now apply step_back, clause_subst
          | apply step_tm_refl | congruent].
Qed.

Lemma step_lookup s r i : step_sub s r -> step_tm (sub_lookup K s i) (sub_lookup K r i).
Proof.
  intros ss. induction ss as [|s r t u ss IH tu]; cbn [sub_lookup]; [apply step_tm_refl|].
  rewrite (step_sub_len _ _ ss). now destruct (Nat.eqb i (sub_len K r)).
Qed.

Lemma step_into s s' : step_sub s s' ->
  (forall A, step_ty (subst_ty A s) (subst_ty A s')) /\
  (forall t, step_tm (subst_tm K t s) (subst_tm K t s')) /\
  (forall G : Ctx K, True) /\
  (forall r, step_sub (compose K r s) (compose K r s')).
Proof.
  intros ss. apply syntax_ind; intros; cbn [subst_ty subst_tm compose]; try exact I.
  all: first [now apply step_lookup | congruent; apply step_refl].
Qed.

(* ** T_≈: the rules of T with conversion *)
Local Abbreviation head := (head (rule_of kit)).
Local Abbreviation side := (kernel_side (rule_of kit)).
Local Abbreviation satisfies := (satisfies_marks sig kit).
Local Abbreviation has_marks w G t tags := (List.forallb (satisfies_mark sig kit w G t) tags = true).
Local Abbreviation inside := (premise_world sig).
Local Abbreviation world := (world K).

(* The rules are those of Kernel/Typing.v, in the same order, and sf_convert.
   Marks are read by the kernel's test, which looks at the expression itself. *)
Inductive sf_ctx (w : world) : Ctx K -> Type :=
| sf_empty : sf_ctx w empty
| sf_extend G A : sf_ctx w G -> sf_ty w G A -> sf_ctx w (extend G A)
with sf_ty (w : world) : Ctx K -> Ty K -> Type :=
| sf_star G : sf_ctx w G -> sf_ty w G star
| sf_arr G A t u : sf_tm w G t A -> sf_tm w G u A -> sf_ty w G (arr A t u)
with sf_tm (w : world) : Ctx K -> Tm K -> Ty K -> Type :=
| sf_var G i A : sf_ctx w G -> lookup G i = Some A -> sf_tm w G (var i) A
| sf_coh G D A t u s :
    pasting D -> sf_ctx (alone D) D -> sf_ty (alone D) D (arr A t u) ->
    side D A t u = true -> sf_sub w G s D [] ->
    sf_tm w G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| sf_former G k ix r s :
    head k ix = Some r -> sf_sub w G s (arity r) (arity_marks r) ->
    sf_premises (premises_at sig kit w G s r) (parameters r) ix (premises r) ->
    sf_tm w G (former k ix s) (subst_ty (result r) s)
| sf_convert G t A B : sf_tm w G t A -> sf_ty w G B -> step_ty A B -> sf_tm w G t B
with sf_sub (w : world) : Ctx K -> Sub K -> Ctx K -> marks -> Type :=
| sf_nil G ns : sf_ctx w G -> satisfies w G sub_empty ns = true -> sf_sub w G sub_empty empty ns
| sf_snoc G s D t A ns :
    sf_sub w G s D [] -> sf_tm w G t (subst_ty A s) ->
    satisfies w G (sub_extend s t) ns = true -> sf_sub w G (sub_extend s t) (extend D A) ns
with sf_premises (w : world) : nat -> Data K -> list (premise K) -> Type :=
| sf_no_premise p ix : sf_premises w p ix []
| sf_premise_ctx p ix D ns rest :
    sf_ctx (inside p w ns D) D ->
    sf_premises w p ix rest -> sf_premises w p ix (has_ctx D ns :: rest)
| sf_premise_ty p ix D ns A rest :
    sf_ty (inside p w ns D) D A ->
    sf_premises w p ix rest -> sf_premises w p ix (has_ty D ns A :: rest)
| sf_premise_tm p ix D ns t A tags rest :
    sf_tm (inside p w ns D) D t A -> has_marks (inside p w ns D) D t tags ->
    sf_premises w p ix rest -> sf_premises w p ix (has_tm D ns t A tags :: rest)
| sf_premise_sub p ix D ns s E ks rest :
    sf_sub (inside p w ns D) D s E ks ->
    sf_premises w p ix rest -> sf_premises w p ix (has_sub D ns s E ks :: rest)
| sf_premise_item p ix D ns n t A tags lifted rest :
    item n ix = Some t -> sf_tm (inside p w ns D) D t A -> has_marks (inside p w ns D) D t tags ->
    sf_premises w p ix rest -> sf_premises w p ix (has_item D ns n A tags lifted :: rest).

(* ** T is contained in T_≈ *)
Fixpoint T_ctx w G (d : okctx w G) : sf_ctx w G
with T_ty w G A (d : okty w G A) : sf_ty w G A
with T_tm w G t A (d : oktm w G t A) : sf_tm w G t A
with T_sub w G s D ns (d : oksub w G s D ns) : sf_sub w G s D ns
with T_premises w p ix ps (d : ok_premises sig kit w p ix ps) : sf_premises w p ix ps.
Proof.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d; [apply sf_var|apply sf_coh|eapply sf_former]; eauto.
  - destruct d; constructor; auto.
  - destruct d; econstructor; eauto.
Defined.

(* ** ≈ *)
Inductive approx (w : world) (G : Ctx K) (A : Ty K) : Tm K -> Tm K -> Prop :=
| approx_refl t : inhabited (sf_tm w G t A) -> approx w G A t t
| approx_next t u v : inhabited (sf_tm w G t A) -> step_tm t u -> approx w G A u v -> approx w G A t v.

Inductive approx_ty (w : world) (G : Ctx K) : Ty K -> Ty K -> Prop :=
| approx_ty_refl A : inhabited (sf_ty w G A) -> approx_ty w G A A
| approx_ty_next A B C : inhabited (sf_ty w G A) -> step_ty A B -> approx_ty w G B C -> approx_ty w G A C.

Lemma approx_typed w G A t u : approx w G A t u -> inhabited (sf_tm w G t A) /\ inhabited (sf_tm w G u A).
Proof. induction 1; intuition. Qed.
Lemma approx_trans w G A t u v : approx w G A t u -> approx w G A u v -> approx w G A t v.
Proof. induction 1; eauto using approx_next. Qed.
Lemma approx_sym w G A t u : approx w G A t u -> approx w G A u t.
Proof.
  induction 1 as [|t u v typed one rest IH]; [now constructor|].
  apply (approx_trans _ _ _ _ u); [exact IH|].
  apply approx_next with t; [exact (proj1 (approx_typed _ _ _ _ _ rest))|now apply step_sym|now constructor].
Qed.

(* Conversion along any chain of types *)
Theorem convert w G t A B : approx_ty w G A B -> inhabited (sf_tm w G t A) -> inhabited (sf_tm w G t B).
Proof.
  induction 1 as [A ok|A B C ok one rest IH]; intros typed; [exact typed|]. apply IH.
  assert (inhabited (sf_ty w G B)) as [b] by (destruct rest; assumption).
  destruct typed as [typed]. constructor. exact (sf_convert w G t A B typed b one).
Qed.
End Surface.
