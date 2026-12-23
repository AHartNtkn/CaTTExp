From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Weakening Subst TypingWith GraySupport DerivedWithBase Kernel.Worlds Kernel.Rules Kernel.Marks Kernel.Typing Surface.Words Surface.Composites Surface.CompositeSide.
Import ListNotations.

(* The composite of two typed cells that meet is typed, in every dimension: over every
   signature of constants, and in the kernel with every table of formers. *)
Theorem comp_wf (sig : Signature) (scoped : forall k, scoped_ty 0 (const_ty sig k))
  (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k)) G k c d :
  wf_ctx sig gray_side G -> composable k c d -> typed_cell (wf_tm sig gray_side) G c -> typed_cell (wf_tm sig gray_side) G d -> meet k c d ->
  wf_tm sig gray_side G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  apply (comp_typed gray_side (wf_ctx sig gray_side) (wf_ty sig gray_side) (wf_tm sig gray_side) (wf_sub sig gray_side)).
  - now apply pasting_wf.
  - apply wf_arr.
  - apply wf_var.
  - intros G' D A t u s ps ty side sub. apply wf_coh; auto. now apply pasting_wf.
  - apply wf_sub_empty.
  - apply wf_sub_extend.
  - exact composite_side.
Qed.

Section Kernel.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K).
Local Abbreviation okctx := (ok_ctx sig kit). Local Abbreviation okty := (ok_ty sig kit).
Local Abbreviation oktm := (ok_tm sig kit). Local Abbreviation oksub := (ok_sub sig kit).

(* Pasting contexts, whose types mention only variables, are typed in every world *)
Lemma ok_star_inv w G (A : Ty K) t u : okty w G (arr A t u) -> oktm w G t A * oktm w G u A * okctx w G.
Proof. intros d. pose proof (ok_ty_ambient _ _ _ _ _ d). inversion d; auto. Qed.
Fixpoint of_variables (A : Ty K) : Prop := match A with star => True | arr B (var _) (var _) => of_variables B | _ => False end.
Lemma variable_weaken w G i A B : okctx w (extend G B) -> oktm w G (var i) A -> oktm w (extend G B) (var i) A.
Proof.
  intros wf d. inversion d; subst. apply ok_var; [exact wf|]. now apply lookup_old.
Qed.
Lemma variables_weaken w G A B : of_variables A -> okctx w (extend G B) -> okty w G A -> okty w (extend G B) A.
Proof.
  intros vars wf d. induction A as [|A IH t u]; [now apply ok_star|]. destruct t, u; try contradiction.
  apply ok_star_inv in d as [[t u] _]. apply ok_arr; now apply variable_weaken.
Qed.
(* A type that is typed together with the types below it *)
Fixpoint typed_below w G (A : Ty K) : Type := okty w G A * match A with star => unit | arr B _ _ => typed_below w G B end.
Lemma typed_top w G A : typed_below w G A -> okty w G A.
Proof. destruct A; exact fst. Qed.
Lemma below_weaken w G A B : of_variables A -> okctx w (extend G B) -> typed_below w G A -> typed_below w (extend G B) A.
Proof.
  intros vars wf d. induction A as [|A IH t u]; destruct d as [top low]; (split; [now apply variables_weaken|]); [exact tt|].
  destruct t, u; try contradiction. now apply IH.
Qed.
Lemma dangling_ok w G i A : dangling G i A -> okctx w G * oktm w G (var i) A * typed_below w G A * of_variables A.
Proof.
  intros d. induction d as [|G x A d [[[wf tx] below] vars]|G f A x y d [[[wf _] [ty below]] vars]].
  - assert (okctx w (extend empty star)) by (apply ok_extend; [apply ok_empty|apply ok_star, ok_empty]).
    repeat split; [assumption|now apply ok_var|now apply ok_star].
  - assert (wf' : okctx w (extend G A)) by (apply ok_extend; [exact wf|now apply typed_top]).
    assert (ty' : okty w (extend G A) (arr A (var x) (var (len G))))
      by (apply ok_arr; [now apply variable_weaken|apply ok_var; [exact wf'|apply lookup_top]]).
    assert (wf'' : okctx w (extend (extend G A) (arr A (var x) (var (len G))))) by now apply ok_extend.
    split; [split; [split; [exact wf''|apply ok_var; [exact wf''|apply (lookup_top (extend G A))]]|]|exact vars].
    apply below_weaken; [exact vars|exact wf''|]. split; [exact ty'|now apply below_weaken].
  - pose proof (ok_star_inv w G A (var x) (var y) ty) as [[_ typed] _]. auto.
Qed.
Lemma pasting_ok w G : pasting G -> okctx w G.
Proof. intros [D x d]. exact (fst (fst (fst (dangling_ok w D x star d)))). Qed.

Theorem comp_ok (gray : forall D A t u, gray_side D A t u = true -> kernel_side (rule_of kit) D A t u = true) w G k c d :
  okctx w G -> composable k c d -> typed_cell (oktm w) G c -> typed_cell (oktm w) G d -> meet k c d ->
  oktm w G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  intros ctx (lt & lt' & thin) tc td fits. unfold comp. cbn [fst snd].
  assert (nil : forall w G, okctx w G -> oksub w G sub_empty empty []) by (intros; now apply ok_nil).
  assert (snoc : forall w G s D t A, oksub w G s D [] -> oktm w G t (subst_ty A s) -> oksub w G (sub_extend s t) (extend D A) [])
    by (intros; now apply ok_snoc).
  destruct (glue_typed (okctx w) (oktm w) (fun G s D => oksub w G s D []) (nil w) (snoc w) G k c d ctx lt ltac:(lia) tc td fits) as [sub _].
  (* the generic composite is typed in every world *)
  assert (typed : forall w, okty w (glued k (cdim c) (cdim d)) (glued_type k (cdim c) (cdim d))).
  { apply (generic_typed (kernel_side (rule_of kit)) (fun G => forall w, okctx w G) (fun G A => forall w, okty w G A)
      (fun G t A => forall w, oktm w G t A) (fun G s D => forall w, oksub w G s D [])); auto.
    - intros G' ps w'. now apply pasting_ok.
    - intros G' A t u one two w'. now apply ok_arr.
    - intros G' i A wf here w'. now apply ok_var.
    - intros G' D A t u s ps ty side sub' w'. apply ok_coh; auto. now apply pasting_ok.
    - intros fuel k' p q A t u a b e f eq. eapply gray, composite_side; eassumption. }
  pose proof (dim_composite (K := K) _ k _ _ lt lt' (le_n _)) as dA. unfold glued_type in *.
  destruct (composite_type _ k (cdim c) (cdim d)) as [|A t u] eqn:type; [cbn in dA; lia|].
  assert (ps : pasting (glued (K := K) k (cdim c) (cdim d))) by now apply glued_pasting.
  apply ok_coh; auto; [now apply pasting_ok|]. eapply gray, composite_side; eauto.
Qed.
End Kernel.
