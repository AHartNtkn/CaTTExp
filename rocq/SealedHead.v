From Stdlib Require Import Bool.Bool.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst.

Section Sealing.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (closed : forall k, scoped_ty 0 (const_ty sig k)).

(* The application checker reads the arity and result from the interface.
   A previously checked body supplies a conservative interpretation. *)
Record head_interface := {
  arity : Ctx K;
  result : Ty K;
  arity_marks : marks;
  result_marks : verdict
}.

Record sealed (interface : head_interface) := {
  body : Tm K;
  body_typed : wf_tm sig side (arity interface) body (result interface);
  body_marked : verdict_le (result_marks interface)
    (judge sig (arity_marks interface) (arity interface) body)
}.

Definition apply_head_type G (head : head_interface) s : option (Ty K) :=
  if check_ctx sig side G && check_sub sig side G s (arity head)
  then Some (subst_ty (result head) s)
  else None.

Definition unfold_head head (definition : sealed head) s : Tm K :=
  subst_tm K (body head definition) s.

Theorem unfold_head_typed G head (definition : sealed head) s A :
  apply_head_type G head s = Some A ->
  wf_tm sig side G (unfold_head head definition s) A.
Proof.
  unfold apply_head_type.
  destruct (check_ctx sig side G && check_sub sig side G s (arity head))
    eqn:checked; [|discriminate].
  apply andb_true_iff in checked as [ctx sub].
  intros found. injection found as <-.
  exact (substitute_tm sig side closed _ _ _ (body_typed head definition) G s
    (check_sub_sound sig side G s (arity head) (check_ctx_sound sig side G ctx) sub)).
Qed.

Theorem unfold_head_marks G head (definition : sealed head) s ms :
  wf_sub sig side G s (arity head) ->
  respects sig (arity_marks head) ms G s ->
  verdict_le (result_marks head) (judge sig ms G (unfold_head head definition s)).
Proof.
  intros typed resp.
  pose proof (judge_substitution sig side closed (arity_marks head) ms G s resp
    _ _ _ (body_typed head definition) typed) as preserved.
  destruct (body_marked head definition) as [decl_inv decl_ps].
  destruct preserved as [inv_kept ps_kept].
  split; intro declared.
  - exact (inv_kept (decl_inv declared)).
  - exact (ps_kept (decl_ps declared)).
Qed.

End Sealing.
