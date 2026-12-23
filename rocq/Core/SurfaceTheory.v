(* The surface theory T_≈ over the kernel without marks, for any table of formers:
   the rules of Core/Typing.v and conversion along ≈ (notes/surface-faithfulness.md §1).

   One step relates raw expressions. It rewrites any set of subexpressions at once by
   the clauses, in every argument of every former, indices included. Two things are
   parameters:
   - [clause]: the pairs that a step may exchange. They must be stable under
     substitution. The substitution instances of any relation between terms in
     context are ([instances_subst]), and the clauses of the note have that shape.
     Those relations themselves are not defined here. Two points are to be settled
     before they are:
     - the conditions of clause (ii) use ≈ itself, but [clause] is fixed before ≈.
       Either (ii) uses a relation that is defined first, or the definition is mutual;
     - [instances] takes every substitution of the right length, and the note takes
       those typed in T_≈. So the relation may be larger, which matters for
       conservativity.
     Surface/Equivalence.v has (i), (i′) and (ii) for the older kernel.
   - [comparable k ix iy]: the condition on two indices of a former that are related
     argument by argument.
   ≈ is a chain of steps between typed expressions. The whole expression is typed at
   each member of a chain. The note asks for a chain in each argument, with typed
   members there. The two readings are not compared here.

   Proved, for a table and clauses that are arbitrary otherwise:
   - T is contained in T_≈ ([T_tm]);
   - substitution preserves typing in T_≈ ([sf_tm_subst]);
   - the type of a typed term is a type ([sf_typed_type]);
   - a context may be changed along a step ([context_convert]);
   - ≈ is an equivalence relation, terms convert along it ([convert]), and it is
     stable under substitution on both sides ([approx_subst], [approx_into]).
   Not here: that T_≈ is conservative over T, and any way to decide ≈. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst.
Import ListNotations.

(* The substitution instances of pairs of terms in a context *)
Inductive instances {K} (pairs : Ctx K -> Tm K -> Tm K -> Prop) : Tm K -> Tm K -> Prop :=
| instance G t u s : pairs G t u -> tm_in (len G) t = true -> tm_in (len G) u = true -> sub_len s = len G ->
    instances pairs (subst_tm t s) (subst_tm u s).
Lemma instances_subst {K} pairs (t u : Tm K) s : instances pairs t u -> instances pairs (subst_tm t s) (subst_tm u s).
Proof.
  intros [G l r q related inl inr length]. rewrite !(proj1 (proj2 assoc)) by now rewrite length.
  apply (instance pairs G); [assumption..|now rewrite compose_len].
Qed.

Section Surface.
Context (K : Type) (T : table K).
Context (clause : Tm K -> Tm K -> Prop) (comparable : K -> Data K -> Data K -> Prop).

(* ** One step *)
Inductive step_ty : Ty K -> Ty K -> Prop :=
| step_star : step_ty star star
| step_arr A B t t' u u' : step_ty A B -> step_tm t t' -> step_tm u u' -> step_ty (arr A t u) (arr B t' u')
| step_eqv A B t t' u u' : step_ty A B -> step_tm t t' -> step_tm u u' -> step_ty (eqv A t u) (eqv B t' u')
| step_tformer k ix iy s r : step_data ix iy -> comparable k ix iy -> step_sub s r -> step_ty (tformer k ix s) (tformer k iy r)
with step_tm : Tm K -> Tm K -> Prop :=
| step_clause t u : clause t u -> step_tm t u
| step_back t u : clause t u -> step_tm u t
| step_var i : step_tm (var i) (var i)
| step_coh D E A B s r : step_ctx D E -> step_ty A B -> step_sub s r -> step_tm (coh D A s) (coh E B r)
| step_former k ix iy s r : step_data ix iy -> comparable k ix iy -> step_sub s r -> step_tm (former k ix s) (former k iy r)
with step_ctx : Ctx K -> Ctx K -> Prop :=
| step_empty : step_ctx empty empty
| step_extend G H A B : step_ctx G H -> step_ty A B -> step_ctx (extend G A) (extend H B)
with step_sub : Sub K -> Sub K -> Prop :=
| step_nil : step_sub sub_empty sub_empty
| step_snoc s r t u : step_sub s r -> step_tm t u -> step_sub (sub_extend s t) (sub_extend r u)
with step_data : Data K -> Data K -> Prop :=
| step_d_nil : step_data d_nil d_nil
| step_d_ctx G H ms d e : step_ctx G H -> step_data d e -> step_data (d_ctx G ms d) (d_ctx H ms e)
| step_d_ty A B d e : step_ty A B -> step_data d e -> step_data (d_ty A d) (d_ty B e)
| step_d_tm t u d e : step_tm t u -> step_data d e -> step_data (d_tm t d) (d_tm u e)
| step_d_sub s r d e : step_sub s r -> step_data d e -> step_data (d_sub s d) (d_sub r e).
Scheme step_ty_mut := Induction for step_ty Sort Prop with step_tm_mut := Induction for step_tm Sort Prop
with step_ctx_mut := Induction for step_ctx Sort Prop with step_sub_mut := Induction for step_sub Sort Prop
with step_data_mut := Induction for step_data Sort Prop.
Combined Scheme step_ind from step_ty_mut, step_tm_mut, step_ctx_mut, step_sub_mut, step_data_mut.
Ltac congruent := first [apply step_former|apply step_coh|apply step_var|constructor]; auto.

Hypothesis clause_subst : forall t u s, clause t u -> clause (subst_tm t s) (subst_tm u s).
Hypothesis comparable_refl : forall k ix, comparable k ix ix.
Hypothesis comparable_sym : forall k ix iy, comparable k ix iy -> comparable k iy ix.

Lemma step_refl : (forall A, step_ty A A) /\ (forall t, step_tm t t) /\ (forall G, step_ctx G G) /\ (forall s, step_sub s s) /\ (forall d, step_data d d).
Proof. apply syntax_data_ind; intros; congruent. Qed.
Lemma step_sym : (forall A B, step_ty A B -> step_ty B A) /\ (forall t u, step_tm t u -> step_tm u t) /\
  (forall G H, step_ctx G H -> step_ctx H G) /\ (forall s r, step_sub s r -> step_sub r s) /\ (forall d e, step_data d e -> step_data e d).
Proof. apply step_ind; intros; first [now apply step_back|now apply step_clause|congruent]. Qed.
Lemma step_len s r : step_sub s r -> sub_len s = sub_len r.
Proof. induction 1; cbn; congruence. Qed.
Lemma step_ctx_len G H : step_ctx G H -> len G = len H.
Proof. induction 1; cbn; congruence. Qed.
Lemma step_subst s : (forall A B, step_ty A B -> step_ty (subst_ty A s) (subst_ty B s)) /\ (forall t u, step_tm t u -> step_tm (subst_tm t s) (subst_tm u s)) /\
  (forall G H, step_ctx G H -> True) /\ (forall q r, step_sub q r -> step_sub (compose q s) (compose r s)) /\ (forall d e, step_data d e -> True).
Proof.
  apply step_ind; intros; try exact I; cbn [subst_ty subst_tm compose];
    first [now apply step_clause, clause_subst|now apply step_back, clause_subst|apply step_refl|congruent].
Qed.
Lemma step_lookup s r i : step_sub s r -> step_tm (sub_lookup s i) (sub_lookup r i).
Proof. induction 1 as [|s r t u ss IH tu]; cbn [sub_lookup]; [apply step_refl|]. rewrite (step_len _ _ ss). now destruct (Nat.eqb i (sub_len r)). Qed.
Lemma step_into s r : step_sub s r -> (forall A, step_ty (subst_ty A s) (subst_ty A r)) /\ (forall t, step_tm (subst_tm t s) (subst_tm t r)) /\
  (forall q, step_sub (compose q s) (compose q r)).
Proof. intros sr. apply syntax_ind; intros; cbn [subst_ty subst_tm compose]; first [now apply step_lookup|congruent; apply step_refl]. Qed.

(* ** T_≈. The rules are those of Core/Typing.v, in the same order, and sf_convert. *)
Inductive sf_ctx : Ctx K -> Type :=
| sf_empty : sf_ctx empty
| sf_extend G A : sf_ctx G -> sf_ty G A -> sf_ctx (extend G A)
with sf_ty : Ctx K -> Ty K -> Type :=
| sf_star G : sf_ty G star
| sf_arr G A t u : has_arrows A = true -> sf_ty G A -> sf_tm G t A -> sf_tm G u A -> sf_ty G (arr A t u)
| sf_eqv G A t u : of_cells A = true -> sf_ty G A -> sf_tm G t A -> sf_tm G u A -> sf_ty G (eqv A t u)
| sf_tformer G k ix r s : type_rows K T k ix = Some r -> sf_all (type_given r) -> sf_sub G s (type_arity r) -> sf_ty G (tformer k ix s)
with sf_tm : Ctx K -> Tm K -> Ty K -> Type :=
| sf_var G i A : lookup G i = Some A -> sf_tm G (var i) A
| sf_coh G D A t u s : pasting K T D = true -> pure_ctx D = true -> pure_ty (arr A t u) = true ->
    coherence_case K T D A t u || operation_case K T D A t u = true ->
    sf_ctx D -> sf_ty D (arr A t u) -> sf_sub G s D -> sf_tm G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| sf_former G k ix r s : term_rows K T k ix = Some r -> sf_all (given r) -> sf_sub G s (arity r) -> sf_tm G (former k ix s) (subst_ty (result r) s)
| sf_convert G t A B : sf_tm G t A -> sf_ty G B -> step_ty A B -> sf_tm G t B
with sf_sub : Ctx K -> Sub K -> Ctx K -> Type :=
| sf_nil G : sf_sub G sub_empty empty
| sf_snoc G s D t A : sf_sub G s D -> sf_tm G t (subst_ty A s) -> sf_sub G (sub_extend s t) (extend D A)
with sf_premise : premise K -> Type :=
| sf_is_ctx D : sf_ctx D -> sf_premise (is_ctx D)
| sf_is_ty D A : sf_ctx D -> sf_ty D A -> sf_premise (is_ty D A)
| sf_is_tm D t A : sf_ctx D -> sf_tm D t A -> sf_premise (is_tm D t A)
| sf_is_sub D s E : sf_ctx D -> sf_sub D s E -> sf_premise (is_sub D s E)
with sf_all : list (premise K) -> Type :=
| sf_none : sf_all []
| sf_and h hs : sf_premise h -> sf_all hs -> sf_all (h :: hs).

(* T is contained in T_≈. *)
Fixpoint T_ctx G (d : ok_ctx K T G) : sf_ctx G
with T_ty G A (d : ok_ty K T G A) : sf_ty G A
with T_tm G t A (d : ok_tm K T G t A) : sf_tm G t A
with T_sub G s D (d : ok_sub K T G s D) : sf_sub G s D
with T_premise h (d : ok_premise K T h) : sf_premise h
with T_all hs (d : ok_all K T hs) : sf_all hs.
Proof.
  - destruct d; constructor; auto.
  - destruct d; [constructor|constructor; auto|constructor; auto|econstructor; eauto].
  - destruct d; [now constructor|constructor; auto|econstructor; eauto].
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
  - destruct d; constructor; auto.
Defined.

(* ** Substitution *)
Fixpoint sf_ty_scope G A (d : sf_ty G A) : ty_in (len G) A = true
with sf_tm_scope G t A (d : sf_tm G t A) : tm_in (len G) t = true
with sf_sub_scope G s D (d : sf_sub G s D) : sub_in (len G) s = true /\ sub_len s = len D.
Proof.
  - destruct d as [G|G A t u a dA dt du|G A t u a dA dt du|G k ix r s f all ds]; cbn [ty_in]; [reflexivity|..].
    1,2: rewrite (sf_ty_scope _ _ dA), (sf_tm_scope _ _ _ dt), (sf_tm_scope _ _ _ du); reflexivity.
    exact (proj1 (sf_sub_scope _ _ _ ds)).
  - destruct d as [G i A f|G D A t u s p1 p2 p3 p4 wd ty ds|G k ix r s f all ds|G t A B dt dB ab]; cbn [tm_in].
    + now apply Nat.ltb_lt, (lookup_below G i A).
    + exact (proj1 (sf_sub_scope _ _ _ ds)).
    + exact (proj1 (sf_sub_scope _ _ _ ds)).
    + exact (sf_tm_scope _ _ _ dt).
  - destruct d as [G|G s D t A ds dt]; [now split|]. destruct (sf_sub_scope _ _ _ ds) as [a b]. cbn [sub_in sub_len len].
    rewrite a, (sf_tm_scope _ _ _ dt). split; [reflexivity|now f_equal].
Qed.
Lemma sf_ctx_scope G : sf_ctx G -> ctx_in G = true.
Proof. induction 1 as [|G A w IH a]; cbn [ctx_in]; [reflexivity|]. rewrite IH. exact (sf_ty_scope _ _ a). Qed.
Lemma sf_row_scope r : sf_all (given r) -> (sf_ctx (arity r) * sf_ty (arity r) (result r))%type.
Proof. intros all. inversion all as [|? ? here]; subst. now inversion here. Qed.
Lemma sf_type_row_scope r : sf_all (type_given r) -> sf_ctx (type_arity r).
Proof. intros all. inversion all as [|? ? here]; subst. now inversion here. Qed.
Lemma sf_var_subst G D s (good : sf_sub D s G) (inside_G : ctx_in G = true) i A : lookup G i = Some A -> sf_tm D (sub_lookup s i) (subst_ty A s).
Proof.
  revert inside_G i A. induction good as [D|D s G t B prefix IH last]; intros closed i A; [discriminate|].
  cbn [ctx_in] in closed. apply andb_true_iff in closed as [closed last_in]. cbn [lookup sub_lookup].
  destruct (sf_sub_scope _ _ _ prefix) as [_ length]. rewrite length. destruct (Nat.eqb_spec i (len G)) as [->|other].
  - intros [= <-]. rewrite (proj1 unused) by now rewrite length. exact last.
  - intros found. rewrite (proj1 unused); [exact (IH closed i A found)|]. rewrite length.
    apply (proj1 (in_more i (len G) (Nat.lt_le_incl _ _ (lookup_below G i A found)))). now apply (lookup_in G).
Qed.
Fixpoint sf_ty_subst G D s (good : sf_sub D s G) (inside_G : ctx_in G = true) A (d : sf_ty G A) {struct d} : sf_ty D (subst_ty A s)
with sf_tm_subst G D s (good : sf_sub D s G) (inside_G : ctx_in G = true) t A (d : sf_tm G t A) {struct d} : sf_tm D (subst_tm t s) (subst_ty A s)
with sf_sub_subst G D s (good : sf_sub D s G) (inside_G : ctx_in G = true) r E (d : sf_sub G r E) (inside : ctx_in E = true) {struct d} : sf_sub D (compose r s) E.
Proof.
  - destruct d as [G|G A t u a dA dt du|G A t u a dA dt du|G k ix r q f all dq]; cbn [subst_ty].
    + constructor.
    + constructor; [now rewrite has_arrows_subst|eauto..].
    + constructor; [now rewrite of_cells_subst|eauto..].
    + econstructor; [eassumption|assumption|]. apply (sf_sub_subst G); [assumption..|]. now apply sf_ctx_scope, sf_type_row_scope.
  - destruct d as [G i A f|G E A t u q p1 p2 p3 p4 wd ty dq|G k ix r q f all dq|G t A B dt dB ab].
    + now apply (sf_var_subst G).
    + cbn [subst_tm]. pose proof (proj2 (sf_sub_scope _ _ _ dq)) as length. rewrite (proj1 assoc) by (rewrite length; exact (sf_ty_scope _ _ ty)).
      constructor; auto. apply (sf_sub_subst G); [assumption..|now apply sf_ctx_scope].
    + cbn [subst_tm]. pose proof (proj2 (sf_sub_scope _ _ _ dq)) as length. destruct (sf_row_scope r all) as [wf typed].
      rewrite (proj1 assoc) by (rewrite length; exact (sf_ty_scope _ _ typed)). econstructor; [eassumption|assumption|].
      apply (sf_sub_subst G); [assumption..|now apply sf_ctx_scope].
    + apply sf_convert with (subst_ty A s); [now apply (sf_tm_subst G)|now apply (sf_ty_subst G)|now apply step_subst].
  - destruct d as [G|G r E t A dr dt]; cbn [compose]; [constructor|]. cbn [ctx_in] in inside. apply andb_true_iff in inside as [closed' last_in].
    pose proof (proj2 (sf_sub_scope _ _ _ dr)) as length. constructor; [now apply (sf_sub_subst G)|].
    rewrite <- (proj1 assoc) by now rewrite length. now apply (sf_tm_subst G).
Qed.

(* ** The type of a typed term is a type *)
Lemma sf_ids_into D E : (forall i A, lookup D i = Some A -> lookup E i = Some A) -> sf_sub E (ids (len D)) D.
Proof.
  revert E. induction D as [|D IH A]; intros E into; [constructor|]. cbn [len ids]. constructor.
  - apply IH. intros i B found. apply into. cbn [lookup].
    pose proof (lookup_below D i B found). destruct (Nat.eqb_spec i (len D)); [lia|exact found].
  - rewrite (proj1 (subst_ids _)). constructor. apply into. cbn [lookup]. now rewrite Nat.eqb_refl.
Qed.
Lemma lookup_extend (G : Ctx K) A i B : lookup G i = Some B -> lookup (extend G A) i = Some B.
Proof. intros found. cbn [lookup]. pose proof (lookup_below G i B found). destruct (Nat.eqb_spec i (len G)); [lia|exact found]. Qed.
Lemma sf_ty_weaken G A B : sf_ctx G -> sf_ty G B -> sf_ty (extend G A) B.
Proof.
  intros wf d. rewrite <- (proj1 (subst_ids (len G)) B).
  exact (sf_ty_subst G _ _ (sf_ids_into G _ (lookup_extend G A)) (sf_ctx_scope G wf) B d).
Qed.
Lemma sf_lookup_type G i A : sf_ctx G -> lookup G i = Some A -> sf_ty G A.
Proof.
  intros wf. revert i A. induction wf as [|G B wf IH b]; intros i A; [discriminate|]. cbn [lookup].
  destruct (Nat.eqb_spec i (len G)) as [->|other]; [intros [= <-]|intros found]; apply sf_ty_weaken; eauto.
Qed.
Theorem sf_typed_type G t A : sf_ctx G -> sf_tm G t A -> sf_ty G A.
Proof.
  intros wf d. destruct d as [G i A found|G D A t u s p1 p2 p3 p4 wd ty args|G k ix r s found all args|G t A B dt dB ab].
  - exact (sf_lookup_type G i A wf found).
  - exact (sf_ty_subst D G s args (sf_ctx_scope D wd) _ ty).
  - destruct (sf_row_scope r all) as [wd ty]. exact (sf_ty_subst _ G s args (sf_ctx_scope _ wd) _ ty).
  - exact dB.
Qed.

(* ** A context may be changed along a step *)
Lemma step_ids G H : sf_ctx G -> sf_ctx H -> step_ctx G H -> sf_sub H (ids (len G)) G.
Proof.
  intros g. revert H. induction g as [|G A g IH a]; intros H h st; [constructor|].
  destruct H as [|H B]; [exfalso; inversion st|].
  assert (step_ctx G H /\ step_ty A B) as [st' ab] by (inversion st; now subst).
  inversion h as [|? ? h' b]; subst. pose proof (IH H h' st') as under.
  assert (up : sf_sub (extend H B) (ids (len G)) G).
  { pose proof (sf_sub_subst H _ _ (sf_ids_into H _ (lookup_extend H B)) (sf_ctx_scope H h') _ G under (sf_ctx_scope G g)) as moved.
    now rewrite (proj2 (proj2 (subst_ids (len H)))) in moved. }
  cbn [len ids]. constructor; [exact up|]. apply sf_convert with B.
  - constructor. cbn [lookup]. now rewrite (step_ctx_len _ _ st'), Nat.eqb_refl.
  - exact (sf_ty_subst G _ _ up (sf_ctx_scope G g) A a).
  - rewrite (proj1 (subst_ids _)). now apply step_sym.
Qed.
Theorem context_convert G H : sf_ctx G -> sf_ctx H -> step_ctx G H ->
  (forall A, sf_ty G A -> sf_ty H A) * (forall t A, sf_tm G t A -> sf_tm H t A).
Proof.
  intros g h st. pose proof (step_ids G H g h st) as into. split.
  - intros A d. rewrite <- (proj1 (subst_ids (len G)) A). exact (sf_ty_subst G H _ into (sf_ctx_scope G g) A d).
  - intros t A d. rewrite <- (proj1 (subst_ids (len G)) A), <- (proj1 (proj2 (subst_ids (len G))) t).
    exact (sf_tm_subst G H _ into (sf_ctx_scope G g) t A d).
Qed.

(* ** ≈: chains of steps between typed expressions *)
Inductive approx (G : Ctx K) (A : Ty K) : Tm K -> Tm K -> Prop :=
| approx_refl t : inhabited (sf_tm G t A) -> approx G A t t
| approx_next t u v : inhabited (sf_tm G t A) -> step_tm t u -> approx G A u v -> approx G A t v.
Inductive approx_ty (G : Ctx K) : Ty K -> Ty K -> Prop :=
| approx_ty_refl A : inhabited (sf_ty G A) -> approx_ty G A A
| approx_ty_next A B C : inhabited (sf_ty G A) -> step_ty A B -> approx_ty G B C -> approx_ty G A C.
Inductive approx_sub (G D : Ctx K) : Sub K -> Sub K -> Prop :=
| approx_sub_refl s : inhabited (sf_sub G s D) -> approx_sub G D s s
| approx_sub_next s r q : inhabited (sf_sub G s D) -> step_sub s r -> approx_sub G D r q -> approx_sub G D s q.

Lemma approx_typed G A t u : approx G A t u -> inhabited (sf_tm G t A) /\ inhabited (sf_tm G u A).
Proof. induction 1; intuition. Qed.
Lemma approx_trans G A t u v : approx G A t u -> approx G A u v -> approx G A t v.
Proof. induction 1; eauto using approx_next. Qed.
Lemma approx_sym G A t u : approx G A t u -> approx G A u t.
Proof.
  induction 1 as [|t u v typed one rest IH]; [now constructor|]. apply (approx_trans _ _ _ u); [exact IH|].
  apply approx_next with t; [exact (proj1 (approx_typed _ _ _ _ rest))|now apply step_sym|now constructor].
Qed.
Theorem convert G t A B : approx_ty G A B -> sf_tm G t A -> inhabited (sf_tm G t B).
Proof.
  intros chain typed. apply inhabits in typed. induction chain as [A ok|A B C ok one rest IH]; [exact typed|]. apply IH.
  assert (inhabited (sf_ty G B)) as [b] by (destruct rest; assumption).
  destruct typed as [typed]. constructor. exact (sf_convert G t A B typed b one).
Qed.

(* Related terms, one substitution *)
Theorem approx_subst G D s A t u : sf_ctx G -> sf_sub D s G -> approx G A t u -> approx D (subst_ty A s) (subst_tm t s) (subst_tm u s).
Proof.
  intros g ds. pose proof (sf_ctx_scope G g) as closed. induction 1 as [t [d]|t u v [d] one rest IH].
  - constructor. constructor. now apply (sf_tm_subst G).
  - apply approx_next with (subst_tm u s); [constructor; now apply (sf_tm_subst G)|now apply step_subst|exact IH].
Qed.
(* One term, related substitutions. The common type is the one that the first gives. *)
Theorem approx_into G D s r A t : sf_ctx G -> sf_tm G t A -> approx_sub D G s r -> approx D (subst_ty A s) (subst_tm t s) (subst_tm t r).
Proof.
  intros g d chain. pose proof (sf_ctx_scope G g) as closed. pose proof (sf_typed_type G t A g d) as a.
  assert (same : forall B u v, approx D B u v -> forall C, sf_ty D C -> step_ty B C -> approx D C u v).
  { intros B u v rel C c bc. induction rel as [u [du]|u v w [du] one rest IH];
      [constructor|apply approx_next with v; [|exact one|exact IH]]; constructor; now apply sf_convert with B. }
  induction chain as [s [ds]|s r q [ds] one rest IH].
  - constructor. constructor. now apply (sf_tm_subst G).
  - apply approx_next with (subst_tm t r); [constructor; now apply (sf_tm_subst G)|now apply step_into|].
    apply (same (subst_ty A r)); [exact IH|now apply (sf_ty_subst G)|now apply step_into, step_sym].
Qed.
End Surface.
