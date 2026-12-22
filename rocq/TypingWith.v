From CaTTExp Require Export Syntax Pasting.

(* Constant validity is decidable. Well-formedness of constant types is
   a separate hypothesis for metatheorems that need it. *)
Record Signature := {
  constants : Type;
  eqb_const : constants -> constants -> bool;
  eqb_const_sound : forall k l, eqb_const k l = true -> k = l;
  const_ty : constants -> Ty constants;
  valid : constants -> Type;
  valid_dec : forall k, option (valid k)
}.

Section Typing.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Inductive wf_ctx : Ctx K -> Type :=
| wf_empty : wf_ctx empty
| wf_extend : forall G A, wf_ctx G -> wf_ty G A -> wf_ctx (extend G A)
with wf_ty : Ctx K -> Ty K -> Type :=
| wf_star : forall G, wf_ctx G -> wf_ty G star
| wf_arr : forall G A t u, wf_tm G t A -> wf_tm G u A -> wf_ty G (arr A t u)
with wf_tm : Ctx K -> Tm K -> Ty K -> Type :=
| wf_var : forall G i A, wf_ctx G -> lookup G i = Some A -> wf_tm G (var i) A
| wf_coh : forall G D A t u s,
    pasting D -> wf_ctx D -> wf_ty D (arr A t u) ->
    side D A t u = true -> wf_sub G s D ->
    wf_tm G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| wf_cst : forall G k, wf_ctx G -> valid sig k -> wf_tm G (cst k) (const_ty sig k)
with wf_sub : Ctx K -> Sub K -> Ctx K -> Type :=
| wf_sub_empty : forall G, wf_ctx G -> wf_sub G sub_empty empty
| wf_sub_extend : forall G s D t A, wf_sub G s D -> wf_tm G t (subst_ty A s) ->
    wf_sub G (sub_extend s t) (extend D A).

Fixpoint substitution_ambient G s D (d : wf_sub G s D) {struct d} : wf_ctx G :=
  match d in wf_sub H _ _ return wf_ctx H with
  | wf_sub_empty _ w => w
  | wf_sub_extend _ _ _ _ _ prefix _ => substitution_ambient _ _ _ prefix
  end.

End Typing.

Section TypeUniqueness.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

(* The candidate type is determined by the raw term. This function only
   witnesses uniqueness. It does not check the premises of any rule. *)
Definition candidate_type (G : Ctx K) (t : Tm K) : option (Ty K) :=
  match t with
  | var i => lookup G i
  | coh _ A s => Some (subst_ty A s)
  | cst k => Some (const_ty sig k)
  | operation _ _ _ A s => Some (subst_ty A s)
  end.

Lemma candidate_type_of_derivation G t A :
  wf_tm sig side G t A -> candidate_type G t = Some A.
Proof.
  intros derivation. destruct derivation; simpl; auto.
Qed.

Theorem type_unique G t A B :
  wf_tm sig side G t A -> wf_tm sig side G t B -> A = B.
Proof.
  intros dA dB.
  apply candidate_type_of_derivation in dA, dB.
  rewrite dA in dB. now injection dB.
Qed.

End TypeUniqueness.
