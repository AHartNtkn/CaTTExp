From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import TypingWith DagTable CheckWith PastingCheck.
Import ListNotations.

Section Claims.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

(* Cached types are keyed by context ID, then by term ID. The same raw
   term can have different types when checked in different contexts. *)
Definition term_claims := PositiveMap.t (PositiveMap.t (Ty K)).
Definition claim_type (claims : term_claims) c t :=
  match PositiveMap.find c claims with
  | Some in_context => PositiveMap.find t in_context
  | None => None
  end.

Definition cache_claim (claims : term_claims) c t A : term_claims :=
  let in_context := match PositiveMap.find c claims with
                    | Some cached => cached
                    | None => PositiveMap.empty (Ty K)
                    end in
  PositiveMap.add c (PositiveMap.add t A in_context) claims.

Definition claims_sound (entries : @table K) (claims : term_claims) :=
  forall c id G t A,
    ctx_at entries c = Some G -> term_at entries id = Some t ->
    claim_type claims c id = Some A -> wf_tm sig side G t A.

Lemma cache_claim_sound entries claims c id A :
  claims_sound entries claims ->
  (forall G t, ctx_at entries c = Some G -> term_at entries id = Some t ->
     wf_tm sig side G t A) ->
  claims_sound entries (cache_claim claims c id A).
Proof.
  intros sound new c' id' G t B ctx term claimed.
  unfold claim_type, cache_claim in claimed.
  destruct (Pos.eq_dec c c') as [<-|different_context].
  - rewrite PositiveMap.gss in claimed.
    destruct (Pos.eq_dec id id') as [<-|different_term].
    + rewrite PositiveMap.gss in claimed.
      injection claimed as <-. exact (new G t ctx term).
    + rewrite PositiveMap.gso in claimed by congruence.
      apply (sound c id' G t B ctx term).
      unfold claim_type. destruct (PositiveMap.find c claims); [exact claimed|rewrite PositiveMap.gempty in claimed; discriminate].
  - rewrite PositiveMap.gso in claimed by congruence.
    exact (sound c' id' G t B ctx term claimed).
Qed.

(* Check only the local substitution premises of an application. The
   context fixes the number and order of arguments. Earlier claims give
   their types without walking the arguments' denotations. *)
Fixpoint check_args (entries : @table K) (claims : term_claims) (c : reference)
    (args : list reference) (D : Ctx K) {struct args} : option (Sub K) :=
  match args, D with
  | [], empty => Some sub_empty
  | id :: rest, extend D' A =>
      match check_args entries claims c rest D', term_at entries id with
      | Some s, Some t =>
          if type_matches sig (claim_type claims c id) (subst_ty A s)
          then Some (sub_extend s t)
          else None
      | _, _ => None
      end
  | _, _ => None
  end.

Lemma check_args_denotation entries claims c args D s :
  check_args entries claims c args D = Some s ->
  eval_args entries args = Some s.
Proof.
  revert D s. induction args as [|id args IH]; intros [|D A] s checked;
    cbn [check_args] in checked; try discriminate; [exact checked|].
  destruct (check_args entries claims c args D) as [r|] eqn:rest; [|discriminate].
  destruct (term_at entries id) as [t|] eqn:term; [|discriminate].
  destruct (type_matches sig (claim_type claims c id) (subst_ty A r)); [|discriminate].
  cbn [eval_args]. now rewrite term, (IH D r rest).
Qed.

Lemma check_args_sound entries claims c args G D s :
  claims_sound entries claims ->
  ctx_at entries c = Some G -> wf_ctx sig side G ->
  check_args entries claims c args D = Some s -> wf_sub sig side G s D.
Proof.
  intros sound ctx ambient. revert D s.
  induction args as [|id args IH]; intros [|D A] s checked;
    cbn [check_args] in checked; try discriminate.
  - injection checked as <-. now constructor.
  - destruct (check_args entries claims c args D) as [r|] eqn:rest; [|discriminate].
    destruct (term_at entries id) as [t|] eqn:term; [|discriminate].
    destruct (type_matches sig (claim_type claims c id) (subst_ty A r))
      eqn:test; [|discriminate].
    injection checked as <-. apply wf_sub_extend.
    + exact (IH D r rest).
    + exact (sound c id G t (subst_ty A r) ctx term (type_matches_sound sig _ _ test)).
Qed.

(* Formation of an arrow needs only the endpoints' prior claims.
   The type in a cache entry was checked when that claim was installed. *)
Definition check_rty (entries : @table K) (claims : term_claims) c A :=
  match A with
  | rstar => true
  | rarr B x y =>
      match eval_rty entries B with
      | Some B' => type_matches sig (claim_type claims c x) B' &&
                   type_matches sig (claim_type claims c y) B'
      | None => false
      end
  end.

Lemma check_rty_sound entries claims c G A B :
  claims_sound entries claims -> ctx_at entries c = Some G -> wf_ctx sig side G ->
  eval_rty entries A = Some B -> check_rty entries claims c A = true ->
  wf_ty sig side G B.
Proof.
  intros sound ctx ambient. destruct A as [|A x y]; cbn [eval_rty check_rty].
  - intros equals _. injection equals as <-. now constructor.
  - destruct (eval_rty entries A) as [A'|] eqn:base; [|discriminate].
    destruct (term_at entries x) as [t|] eqn:source; [|discriminate].
    destruct (term_at entries y) as [u|] eqn:target; [|discriminate].
    intros equals checked. injection equals as <-.
    apply andb_true_iff in checked as [t_ok u_ok]. apply wf_arr.
    + exact (sound c x G t A' ctx source (type_matches_sound sig _ _ t_ok)).
    + exact (sound c y G u A' ctx target (type_matches_sound sig _ _ u_ok)).
Qed.

(* A head is checked once in its own context before verifying any use. *)
Definition head_wf (D : Ctx K) (B : Ty K) : Type :=
  match B with
  | star => Empty_set
  | arr A t u =>
      (pasting D * wf_ctx sig side D * wf_ty sig side D B * (side D A t u = true))%type
  end.

Definition check_head (entries : @table K) (claims : term_claims) c A :=
  match ctx_at entries c, eval_rty entries A with
  | Some D, Some (arr B t u) =>
      check_pasting (eqb_const sig) D && (side D B t u && check_rty entries claims c A)
  | _, _ => false
  end.

Lemma check_head_sound entries claims c A D B :
  claims_sound entries claims -> ctx_at entries c = Some D -> wf_ctx sig side D ->
  eval_rty entries A = Some B -> check_head entries claims c A = true ->
  head_wf D B.
Proof.
  intros sound ctx ambient ty. unfold check_head. rewrite ctx, ty.
  destruct B as [|B t u]; [discriminate|].
  intros ok. apply andb_true_iff in ok as [p body].
  apply andb_true_iff in body as [test formed].
  cbn [head_wf].
  repeat split.
  - exact (check_pasting_sound (eqb_const sig) (eqb_const_sound sig) D p).
  - exact ambient.
  - exact (check_rty_sound entries claims c D A (arr B t u) sound ctx ambient ty formed).
  - exact test.
Qed.

Definition infer_application entries claims c h args : option (Ty K) :=
  match PositiveMap.find h entries with
  | Some (head_entry D B) =>
      option_map (subst_ty B) (check_args entries claims c args D)
  | _ => None
  end.

Theorem infer_application_sound entries claims c h args G D B r A :
  claims_sound entries claims -> ctx_at entries c = Some G -> wf_ctx sig side G ->
  PositiveMap.find h entries = Some (head_entry D B) -> head_wf D B ->
  eval_args entries args = Some r ->
  infer_application entries claims c h args = Some A ->
  wf_tm sig side G (coh D B r) A.
Proof.
  intros sound ctx ambient head valid_head args_eq.
  unfold infer_application. rewrite head.
  destruct (check_args entries claims c args D) as [s|] eqn:checked; [|discriminate].
  cbn. intros equal. injection equal as <-.
  pose proof (check_args_denotation entries claims c args D s checked) as denotation.
  rewrite args_eq in denotation. injection denotation as ->.
  destruct B as [|B u v]; [destruct valid_head|].
  destruct valid_head as [[[p w] a] test].
  apply wf_coh; try assumption.
  exact (check_args_sound entries claims c args G D s sound ctx ambient checked).
Qed.

End Claims.
