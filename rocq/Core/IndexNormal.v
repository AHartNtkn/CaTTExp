(* Index contexts in normal form: Lemma N of notes/surface-faithfulness.md §1.1, over
   the kernel without marks.

   The lemma is proved from two parameters, a value of each term in V_∞ and the choice
   of a lift of each value. V_∞ is not formalized. That such lifts exist is the
   hypothesis [lift_typed]. It is about every context of T, so for a boundary with
   formers it also contains the step of the note that treats these as atoms. That step
   is not checked here. *)
From Stdlib Require Import Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst.

Section Index.
Context (K : Type) (T : table K).
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T). Local Abbreviation ok_tm := (ok_tm K T).
(* [value G t] is the value of t over the context G. When two contexts have boundaries
   with the same values, their algebras V_∞ are the same, and a value over one is a
   value over the other. So values over all contexts are in one type. *)
Context {Value : Type} (value : Ctx K -> Tm K -> Value).

(* The boundaries have the same values, one by one. Labels are not part of a context. *)
Fixpoint same_ty G A D B : Prop := match A, B with
  | star, star => True
  | arrg A t u g, arrg B t' u' g' => g = g' /\ same_ty G A D B /\ value G t = value D t' /\ value G u = value D u'
  | eqv A t u, eqv B t' u' => same_ty G A D B /\ value G t = value D t' /\ value G u = value D u'
  | _, _ => False end.
Fixpoint same_ctx G D : Prop := match G, D with
  | empty, empty => True | extend G A, extend D B => same_ctx G D /\ same_ty G A D B | _, _ => False end.

(* [lift D A v] is the chosen term over D with the type A and the value v. It depends on
   the value, and not on a term that has it. *)
Context (lift : Ctx K -> Ty K -> Value -> Tm K).
Fixpoint nf_ty D G A : Ty K := match A with
  | arrg A t u g => let B := nf_ty D G A in arrg B (lift D B (value G t)) (lift D B (value G u)) g
  | eqv A t u => let B := nf_ty D G A in eqv B (lift D B (value G t)) (lift D B (value G u))
  | A => A end.
Fixpoint nf_ctx G : Ctx K := match G with empty => empty | extend G A => let D := nf_ctx G in extend D (nf_ty D G A) end.

(* The normal form keeps the gaps: the lifts put for the source of a map a term
   with as many inputs *)
Hypothesis nf_gap : forall D G A g, gap_ok (width K T) A g = true -> gap_ok (width K T) (nf_ty D G A) g = true.
(* ** Equal boundaries give the same normal form, whatever the lifts are *)
Theorem nf_unique G D : same_ctx G D -> nf_ctx G = nf_ctx D.
Proof.
  revert D. induction G as [|G IH A]; intros [|D B]; cbn; try easy.
  intros [ctx ty]. rewrite (IH D ctx). f_equal. generalize (nf_ctx D) as E. intros E. clear IH ctx.
  revert B ty. induction A as [|A IHA t u g|A IHA t u]; intros [|B t' u' g'|B t' u']; cbn; try easy.
  - intros (<- & a & b & c); now rewrite (IHA B a), b, c.
  - intros (a & b & c); now rewrite (IHA B a), b, c.
Qed.

(* ** The normal form is an index context with the same boundary values *)
Hypothesis lift_typed : forall G D A B t, ok_ctx G -> ok_ctx D -> same_ctx G D -> ok_ty D B -> same_ty G A D B -> ok_tm G t A ->
  ok_tm D (lift D B (value G t)) B * (value D (lift D B (value G t)) = value G t).

Lemma same_shape G D A B : same_ty G A D B -> has_arrows A = has_arrows B.
Proof. destruct A as [|? ? ? []|], B as [|? ? ? []|]; cbn; intuition congruence. Qed.
Lemma nf_ty_ok G D A : ok_ctx G -> ok_ctx D -> same_ctx G D -> ok_ty G A -> ok_ty D (nf_ty D G A) * same_ty G A D (nf_ty D G A).
Proof.
  intros okG okD same. induction A as [|A IH t u [|g]|A IH t u]; intros typed; cbn [nf_ty same_ty].
  - split; [constructor|exact I].
  - inversion typed as [|? ? ? ? shape a dt du| |]; subst. destruct (IH a) as [a' ends]. pose proof (same_shape _ _ _ _ ends) as e.
    destruct (lift_typed G D A _ t okG okD same a' ends dt) as [ot vt], (lift_typed G D A _ u okG okD same a' ends du) as [ou vu].
    split; [constructor; auto; congruence|]. now rewrite vt, vu.
  - inversion typed as [| | |? ? ? ? ? gp a dt du]; subst. destruct (IH a) as [a' ends].
    destruct (lift_typed G D A _ t okG okD same a' ends dt) as [ot vt], (lift_typed G D A _ u okG okD same a' ends du) as [ou vu].
    split; [constructor; auto; now apply nf_gap|]. now rewrite vt, vu.
  - inversion typed as [| |? ? ? ? a dt du|]; subst. destruct (IH a) as [a' ends].    destruct (lift_typed G D A _ t okG okD same a' ends dt) as [ot vt], (lift_typed G D A _ u okG okD same a' ends du) as [ou vu].
    split; [now constructor|]. now rewrite vt, vu.
Qed.
Theorem nf_ok G : ok_ctx G -> ok_ctx (nf_ctx G) * same_ctx G (nf_ctx G).
Proof.
  intros wf. induction wf as [|G A wf [okD same] a]; cbn; [split; [constructor|exact I]|].
  destruct (nf_ty_ok G (nf_ctx G) A wf okD same a) as [b ends]. split; [now constructor|now split].
Qed.
(* So a normal form is its own normal form *)
Corollary nf_idempotent G : ok_ctx G -> nf_ctx (nf_ctx G) = nf_ctx G.
Proof. intros wf. symmetry. now apply nf_unique, nf_ok. Qed.
(* Any property that the lifts have holds for the ends of the cells of a normal form *)
Lemma nf_built (built : Tm K -> Prop) : (forall D A v, built (lift D A v)) ->
  forall D G A B t u, nf_ty D G A = arr B t u \/ nf_ty D G A = eqv B t u -> built t /\ built u.
Proof. intros all D G [|A t u|A t u] B t' u'; cbn; intros [e|e]; try discriminate; injection e as _ <- <-; auto. Qed.
End Index.

(* The hypotheses can be met: take the term itself as its value. Then an index is its
   own normal form. This shows only that they are consistent. *)
Lemma literal_same {K} (G D : Ctx K) A B : same_ty K (fun _ t => t) G A D B -> A = B.
Proof. revert B. induction A as [|A IH t u g|A IH t u]; intros [|B t' u' g'|B t' u']; cbn; try easy; [intros (<- & a & -> & ->)|intros (a & -> & ->)]; now rewrite (IH B a). Qed.
Lemma literal_ctx {K} (G D : Ctx K) : same_ctx K (fun _ t => t) G D -> G = D.
Proof. revert D. induction G as [|G IH A]; intros [|D B]; cbn; try easy. intros [a b]. now rewrite (IH D a), (literal_same _ _ _ _ b). Qed.
Theorem literal_nf K (T : table K) G : ok_ctx K T G -> ok_ctx K T (nf_ctx K (fun _ t => t) (fun _ _ t => t) G) * same_ctx K (fun _ t => t) G (nf_ctx K (fun _ t => t) (fun _ _ t => t) G).
Proof.
  apply nf_ok.
  { intros D0 G0 A0 g h. enough (e : nf_ty K (fun _ t => t) (fun _ _ t => t) D0 G0 A0 = A0) by now rewrite e. clear h.
    induction A0 as [|A0 IH t u g'|A0 IH t u]; cbn; rewrite ?IH; reflexivity. }
  intros G' D A B t _ _ ctx _ ty typed. apply literal_ctx in ctx. apply literal_same in ty. now subst.
Qed.
