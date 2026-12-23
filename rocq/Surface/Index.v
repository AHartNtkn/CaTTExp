From Stdlib Require Import Lia.
From CaTTExp Require Import TypingWith Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution.

(* Index contexts in normal form: Lemma N of notes/surface-faithfulness.md §1.1.

   The lemma is proved here from two parameters, a value of each term in V_∞ and
   the choice of a lift of each value. V_∞ is not formalized. That such lifts
   exist is the hypothesis [lift_typed].

   [lift_typed] is more than the input (P) of the note. (P) is about finite pure
   computads. The hypothesis is about every context of T, in any world. So for a
   boundary with formers or inverses of marked cells it also contains the step
   "Boundaries that are not pure" of the note's proof, which treats these as
   atoms. That step is not checked here. *)
Section Index.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K).
Local Abbreviation okctx := (ok_ctx sig kit).
Local Abbreviation okty := (ok_ty sig kit).
Local Abbreviation oktm := (ok_tm sig kit).

(* [value G t] is the value of t over the context G. When two contexts have
   boundaries with the same values, their algebras V_∞ are the same, and a value
   over one is a value over the other. So values over all contexts are in one type. *)
Context {Value : Type} (value : Ctx K -> Tm K -> Value).

(* Θ ∼ Θ′: the boundaries have the same values, one by one *)
Fixpoint same_ty G A D B : Prop :=
  match A, B with
  | star, star => True
  | arr A t u, arr B t' u' => same_ty G A D B /\ value G t = value D t' /\ value G u = value D u'
  | _, _ => False
  end.
Fixpoint same_ctx G D : Prop :=
  match G, D with
  | empty, empty => True
  | extend G A, extend D B => same_ctx G D /\ same_ty G A D B
  | _, _ => False
  end.

(* [lift D A v] is the chosen term over D with the type A and the value v. It
   depends on the value, and not on a term that has it. *)
Context (lift : Ctx K -> Ty K -> Value -> Tm K).

Fixpoint nf_ty D G A : Ty K :=
  match A with
  | star => star
  | arr A t u => let B := nf_ty D G A in arr B (lift D B (value G t)) (lift D B (value G u))
  end.
Fixpoint nf_ctx G : Ctx K :=
  match G with empty => empty | extend G A => let D := nf_ctx G in extend D (nf_ty D G A) end.

(* ** Equal boundaries give the same normal form, whatever the lifts are *)
Theorem nf_unique G D : same_ctx G D -> nf_ctx G = nf_ctx D.
Proof.
  revert D. induction G as [|G IH A]; intros [|D B]; cbn; try easy.
  intros [ctx ty]. rewrite (IH D ctx). f_equal. generalize (nf_ctx D) as E. intros E. clear IH ctx.
  revert B ty. induction A as [|A IHA t u]; intros [|B t' u']; cbn; try easy.
  intros (a & b & c). now rewrite (IHA B a), b, c.
Qed.

(* ** The normal form is an index context with the same boundary values *)
Context (w : world K).
(* Proved for the kernel's tables in Kernel/Presupposition.v ([ok_type]) *)
Hypothesis presupposed : forall G t A, fitting sig w G -> oktm w G t A -> okty w G A.
(* (P), and its extension to contexts that are not pure: over a context with the
   same boundaries, every value has a lift whose
   type is a given one with the right values *)
Hypothesis lift_typed : forall G D A B t, okctx w G -> okctx w D -> same_ctx G D ->
  okty w D B -> same_ty G A D B -> oktm w G t A ->
  inhabited (oktm w D (lift D B (value G t)) B) /\ value D (lift D B (value G t)) = value G t.

Lemma nf_ty_ok G D A : fitting sig w G -> okctx w G -> okctx w D -> same_ctx G D -> okty w G A ->
  inhabited (okty w D (nf_ty D G A)) /\ same_ty G A D (nf_ty D G A).
Proof.
  intros fits okG okD same. induction A as [|A IH t u]; intros typed; cbn.
  - split; [|exact I]. constructor. now constructor.
  - assert (parts : oktm w G t A * oktm w G u A) by (inversion typed; subst; split; assumption).
    destruct parts as [dt du].
    destruct (IH (presupposed G t A fits dt)) as [[typed'] ends].
    destruct (lift_typed G D A _ t okG okD same typed' ends dt) as [[ot] vt].
    destruct (lift_typed G D A _ u okG okD same typed' ends du) as [[ou] vu].
    split; [constructor; now constructor|]. now rewrite vt, vu.
Qed.

Theorem nf_ok G : fitting sig w G -> okctx w G -> inhabited (okctx w (nf_ctx G)) /\ same_ctx G (nf_ctx G).
Proof.
  induction G as [|G IH A]; intros [wide good] typed; cbn; [split; [now constructor|exact I]|].
  assert (fits : fitting sig w G) by (split; [cbn [len] in wide; lia|exact good]).
  assert (parts : okctx w G * okty w G A) by (inversion typed; subst; split; assumption).
  destruct parts as [okG okA]. destruct (IH fits okG) as [[okD] same].
  destruct (nf_ty_ok G (nf_ctx G) A fits okG okD same okA) as [[okB] ends].
  split; [constructor; now constructor|now split].
Qed.

(* So a normal form is its own normal form *)
Corollary nf_idempotent G : fitting sig w G -> okctx w G -> nf_ctx (nf_ctx G) = nf_ctx G.
Proof. intros fits ok. symmetry. now apply nf_unique, nf_ok. Qed.

(* The condition of (FIL), that boundaries are built from coherences, and any
   other property that the lifts have *)
Lemma nf_built (built : Tm K -> Prop) : (forall D A v, built (lift D A v)) ->
  forall D G A B t u, nf_ty D G A = arr B t u -> built t /\ built u.
Proof. intros all D G [|A t u] B t' u'; cbn; [discriminate|]. intros [= _ <- <-]. auto. Qed.
End Index.

(* The hypothesis can be met: take the term itself as its value. Then an index is
   its own normal form. This shows only that the hypotheses are consistent. *)
Lemma literal_lifts sig kit w G D A B t : ok_ctx sig kit w G -> ok_ctx sig kit w D ->
  same_ctx sig (fun _ t => t) G D -> ok_ty sig kit w D B ->
  same_ty sig (fun _ t => t) G A D B -> ok_tm sig kit w G t A -> inhabited (ok_tm sig kit w D t B) /\ t = t.
Proof.
  intros _ _ ctx _ ty typed. split; [|reflexivity].
  assert (types : forall G D A B, same_ty sig (fun _ t => t) G A D B -> A = B).
  { clear. intros G D A. induction A as [|A IH t u]; intros [|B t' u']; cbn; try easy.
    intros (a & -> & ->). now rewrite (IH B a). }
  assert (G = D) as <-.
  { clear -ctx types. revert D ctx. induction G as [|G IH A]; intros [|D B]; cbn; try easy.
    intros [a b]. now rewrite (IH D a), (types _ _ _ _ b). }
  rewrite <- (types _ _ _ _ ty). now constructor.
Qed.
