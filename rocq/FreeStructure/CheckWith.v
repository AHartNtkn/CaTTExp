From Stdlib Require Import Bool.Bool.
From CaTTExp.FreeStructure Require Import TypingWith PastingCheck.

Section Check.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Definition type_matches (inferred : option (Ty K)) (expected : Ty K) :=
  match inferred with
  | Some A => eqb_ty K (eqb_const sig) A expected
  | None => false
  end.

(* These workers assume that their ambient context has been checked.
   The public entry point [infer] checks it before calling [infer_tm]. *)
Fixpoint check_ctx (G : Ctx K) : bool :=
  match G with
  | empty => true
  | extend G' A => check_ctx G' && check_ty G' A
  end
with check_ty (G : Ctx K) (A : Ty K) {struct A} : bool :=
  match A with
  | star => true
  | arr B t u => type_matches (infer_tm G t) B && type_matches (infer_tm G u) B
  end
with infer_tm (G : Ctx K) (t : Tm K) {struct t} : option (Ty K) :=
  match t with
  | var i => lookup G i
  | coh D A s =>
      if check_ctx D && check_ty D A && check_sub G s D then
        match A with
        | star => None
        | arr B u v =>
            if check_pasting (eqb_const sig) D && side D B u v
            then Some (subst_ty A s)
            else None
        end
      else None
  | cst k => match valid_dec sig k with Some _ => Some (const_ty sig k) | None => None end
  | former _ _ _ => None
  end
with check_sub (G : Ctx K) (s : Sub K) (D : Ctx K) {struct s} : bool :=
  match s, D with
  | sub_empty, empty => true
  | sub_extend r t, extend D' A =>
      check_sub G r D' && type_matches (infer_tm G t) (subst_ty A r)
  | _, _ => false
  end.

Definition infer (G : Ctx K) (t : Tm K) :=
  if check_ctx G then infer_tm G t else None.

Lemma type_matches_sound inferred A :
  type_matches inferred A = true -> inferred = Some A.
Proof.
  destruct inferred as [B|]; simpl; try discriminate.
  intros test.
  apply (proj1 (syntax_eqb_sound K (eqb_const sig) (eqb_const_sound sig))) in test.
  now subst.
Qed.

Fixpoint check_ctx_sound G (ok : check_ctx G = true) {struct G} : wf_ctx sig side G
with check_ty_sound G A (w : wf_ctx sig side G) (ok : check_ty G A = true)
    {struct A} : wf_ty sig side G A
with infer_tm_sound G t A (w : wf_ctx sig side G) (ok : infer_tm G t = Some A)
    {struct t} : wf_tm sig side G t A
with check_sub_sound G s D (w : wf_ctx sig side G) (ok : check_sub G s D = true)
    {struct s} : wf_sub sig side G s D.
Proof.
  - destruct G as [|G A].
    + constructor.
    + cbn [check_ctx] in ok. apply andb_true_iff in ok as [ctx_ok ty_ok].
      pose proof (check_ctx_sound G ctx_ok) as w.
      exact (wf_extend sig side G A w (check_ty_sound G A w ty_ok)).
  - destruct A as [|A t u].
    + now constructor.
    + cbn [check_ty] in ok. apply andb_true_iff in ok as [t_ok u_ok].
      apply type_matches_sound in t_ok, u_ok.
      exact (wf_arr sig side G A t u
        (infer_tm_sound G t A w t_ok) (infer_tm_sound G u A w u_ok)).
  - destruct t as [i|D B s|k|k D ms B s].
    + now apply wf_var.
    + cbn [infer_tm] in ok.
      destruct (check_ctx D && check_ty D B && check_sub G s D)
        eqn:all_ok; [|discriminate].
      apply andb_true_iff in all_ok as [head_ok sub_ok].
      apply andb_true_iff in head_ok as [ctx_ok ty_ok].
      pose proof (check_ctx_sound D ctx_ok) as wD.
      pose proof (check_ty_sound D B wD ty_ok) as wB.
      destruct B as [|B t u]; [discriminate|].
      destruct (check_pasting (eqb_const sig) D && side D B t u)
        eqn:side_ok; [|discriminate].
      apply andb_true_iff in side_ok as [ps_ok side_ok].
      inversion ok; subst A.
      apply wf_coh.
      * eapply check_pasting_sound; [apply eqb_const_sound|exact ps_ok].
      * exact wD.
      * exact wB.
      * exact side_ok.
      * exact (check_sub_sound G s D w sub_ok).
    + cbn [infer_tm] in ok.
      destruct (valid_dec sig k) as [v|]; [|discriminate].
      inversion ok; subst. now apply wf_cst.
    + discriminate.
  - destruct s as [|r t], D as [|D A]; try discriminate.
    + now constructor.
    + cbn [check_sub] in ok. apply andb_true_iff in ok as [sub_ok t_ok].
      apply type_matches_sound in t_ok.
      exact (wf_sub_extend sig side G r D t A
        (check_sub_sound G r D w sub_ok)
        (infer_tm_sound G t (subst_ty A r) w t_ok)).
Defined.

Theorem infer_sound G t A : infer G t = Some A -> wf_tm sig side G t A.
Proof.
  unfold infer. destruct (check_ctx G) eqn:ctx_ok; [|discriminate].
  exact (infer_tm_sound G t A (check_ctx_sound G ctx_ok)).
Defined.

End Check.

Section Completeness.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Hypothesis eqb_const_refl : forall k, eqb_const sig k k = true.
Hypothesis valid_dec_complete : forall k, valid sig k ->
  exists witness, valid_dec sig k = Some witness.

Lemma syntax_eqb_refl :
  (forall A, eqb_ty K (eqb_const sig) A A = true) /\
  (forall t, eqb_tm K (eqb_const sig) t t = true) /\
  (forall G, eqb_ctx K (eqb_const sig) G G = true) /\
  (forall s, eqb_sub K (eqb_const sig) s s = true) /\
  (forall d, eqb_data K (eqb_const sig) d d = true).
Proof.
  apply syntax_data_ind; intros; simpl; rewrite ?PeanoNat.Nat.eqb_refl;
    rewrite ?eqb_const_refl, ?marks_eqb_refl;
    repeat match goal with H : _ = true |- _ => progress rewrite H end;
    reflexivity.
Qed.

Lemma type_matches_refl A : type_matches sig (Some A) A = true.
Proof. exact (proj1 syntax_eqb_refl A). Qed.

Fixpoint check_ctx_complete G (d : wf_ctx sig side G) {struct d} :
  check_ctx sig side G = true
with check_ty_complete G A (d : wf_ty sig side G A) {struct d} :
  check_ty sig side G A = true
with infer_tm_complete G t A (d : wf_tm sig side G t A) {struct d} :
  infer_tm sig side G t = Some A
with check_sub_complete G s D (d : wf_sub sig side G s D) {struct d} :
  check_sub sig side G s D = true.
Proof.
  - destruct d as [|G A w a].
    + reflexivity.
    + cbn [check_ctx]. rewrite (check_ctx_complete G w).
      exact (check_ty_complete G A a).
  - destruct d as [G w|G A t u dt du].
    + reflexivity.
    + change (type_matches sig (infer_tm sig side G t) A &&
              type_matches sig (infer_tm sig side G u) A = true).
      rewrite (infer_tm_complete G t A dt), (infer_tm_complete G u A du).
      now rewrite !type_matches_refl.
  - destruct d as [G i A w found | G D A t u s p w a test ds | G k w v].
    + exact found.
    + change ((if check_ctx sig side D && check_ty sig side D (arr A t u) &&
                     check_sub sig side G s D
                then if check_pasting (eqb_const sig) D && side D A t u
                     then Some (subst_ty (arr A t u) s)
                     else None
                else None) = Some (subst_ty (arr A t u) s)).
      rewrite (check_ctx_complete D w), (check_ty_complete D (arr A t u) a).
      rewrite (check_sub_complete G s D ds).
      now rewrite (check_pasting_complete (eqb_const sig) D p), test.
    + cbn [infer_tm]. destruct (valid_dec_complete k v) as [v' found].
      now rewrite found.
  - destruct d as [G w | G s D t A ds dt].
    + reflexivity.
    + change (check_sub sig side G s D &&
              type_matches sig (infer_tm sig side G t) (subst_ty A s) = true).
      rewrite (check_sub_complete G s D ds), (infer_tm_complete G t (subst_ty A s) dt).
      exact (type_matches_refl (subst_ty A s)).
Defined.

Local Lemma tm_ambient G t A : wf_tm sig side G t A -> wf_ctx sig side G.
Proof.
  destruct 1 as [G i A w found | G D A t u s p w a test ds | G k w v].
  - exact w.
  - exact (substitution_ambient sig side G s D ds).
  - exact w.
Qed.

Theorem infer_complete G t A : wf_tm sig side G t A -> infer sig side G t = Some A.
Proof.
  intros d. unfold infer.
  rewrite (check_ctx_complete G (tm_ambient G t A d)).
  exact (infer_tm_complete G t A d).
Qed.

End Completeness.
