From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax TypingWith CheckWith DagTable DagIndexed DagInstantiate DagClaims.
Import ListNotations.

Definition raw_claims := PositiveMap.t (PositiveMap.t rty).

Definition raw_claim (claims : raw_claims) c t :=
  match PositiveMap.find c claims with
  | Some in_context => PositiveMap.find t in_context
  | None => None
  end.

Definition add_raw_claim (claims : raw_claims) c t A :=
  let in_context := match PositiveMap.find c claims with
                    | Some cached => cached
                    | None => PositiveMap.empty rty
                    end in
  PositiveMap.add c (PositiveMap.add t A in_context) claims.

Section Fast.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (index : @indexed K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).
Context (fuel : nat).

Definition checked_claim c id A :=
  { B : Ty K &
    ((eval_rty entries A = Some B) *
     (forall G t, ctx_at entries c = Some G -> term_at entries id = Some t ->
       wf_tm sig side G t B))%type }.

Definition raw_claims_sound (claims : raw_claims) :=
  forall c id A, raw_claim claims c id = Some A -> checked_claim c id A.

Lemma add_raw_claim_sound claims c id A :
  raw_claims_sound claims -> checked_claim c id A ->
  raw_claims_sound (add_raw_claim claims c id A).
Proof.
  intros sound new c' id' A' claimed.
  unfold raw_claim, add_raw_claim in claimed.
  destruct (Pos.eq_dec c c') as [<-|different_context].
  - rewrite PositiveMap.gss in claimed.
    destruct (Pos.eq_dec id id') as [<-|different_term].
    + rewrite PositiveMap.gss in claimed.
      injection claimed as <-. exact new.
    + rewrite PositiveMap.gso in claimed by congruence.
      apply (sound c id' A').
      unfold raw_claim. destruct (PositiveMap.find c claims); [exact claimed|].
      rewrite PositiveMap.gempty in claimed. discriminate.
  - rewrite PositiveMap.gso in claimed by congruence.
    exact (sound c' id' A' claimed).
Qed.

(* Check against each slot's *prefix* substitution. References let the
   instantiation test avoid comparing the unfolded argument trees. *)
Fixpoint fast_args (claims : raw_claims) c (args : list reference) d : bool :=
  match args, PositiveMap.find d raw with
  | [], Some item_empty => true
  | id :: rest, Some (item_extend d' A) =>
      match raw_claim claims c id with
      | Some B => inst_type index fuel (rev rest) A B && fast_args claims c rest d'
      | None => false
      end
  | _, _ => false
  end.

Hypothesis consistent : indexed_sound index.

Lemma fast_args_sound claims c args d G D s :
  raw_claims_sound claims -> ctx_at entries c = Some G -> wf_ctx sig side G ->
  ctx_at entries d = Some D -> eval_args entries args = Some s ->
  fast_args claims c args d = true -> wf_sub sig side G s D.
Proof.
  intros sound ctx ambient. revert d D s.
  induction args as [|id args IH]; intros d D s dctx evaluated checked; cbn [fast_args] in checked.
  - destruct (PositiveMap.find d raw) as [[]|] eqn:item_found; try discriminate.
    destruct (consistent d item_empty item_found) as (value & entry_found & computation).
    cbn [eval_item] in computation. injection computation as <-.
    unfold ctx_at in dctx. rewrite entry_found in dctx. injection dctx as <-.
    cbn [eval_args] in evaluated. injection evaluated as <-.
    exact (wf_sub_empty sig side G ambient).
  - destruct (PositiveMap.find d raw) as [[]|] eqn:item_found; try discriminate.
    destruct (raw_claim claims c id) as [B|] eqn:claimed; [|discriminate].
    apply andb_true_iff in checked as [matches rest].
    destruct (consistent d (item_extend r r0) item_found) as (value & entry_found & computation).
    cbn [eval_item] in computation.
    destruct (ctx_at entries r) as [prefix|] eqn:found_prefix; try discriminate.
    destruct (eval_rty entries r0) as [A|] eqn:found_type; try discriminate.
    injection computation as <-.
    unfold ctx_at at 1 in dctx. rewrite entry_found in dctx. injection dctx as <-.
    cbn [eval_args] in evaluated.
    destruct (term_at entries id) as [t|] eqn:found_term; try discriminate.
    destruct (eval_args entries args) as [s'|] eqn:found_args; try discriminate.
    injection evaluated as <-.
    destruct (sound c id B claimed) as (B' & evaluated_B & derivation).
    apply wf_sub_extend; [exact (IH r prefix s' found_prefix eq_refl rest)|].
    rewrite (inst_type_sound index consistent fuel args s' r0 B A B'
      found_args found_type evaluated_B matches).
    exact (derivation G t ctx found_term).
Qed.

Fixpoint raw_slot length ctx i :=
  match length with
  | 0 => None
  | S n =>
      match PositiveMap.find ctx raw with
      | Some (item_extend prev A) => if Nat.eqb i n then Some A else raw_slot n prev i
      | _ => None
      end
  end.

Lemma raw_slot_sound length ctx G i A B :
  len G = length -> ctx_at entries ctx = Some G ->
  raw_slot length ctx i = Some A -> eval_rty entries A = Some B ->
  lookup G i = Some B.
Proof.
  revert ctx G. induction length as [|n IH]; intros ctx G size found result typed;
    [discriminate|].
  cbn [raw_slot] in result.
  destruct (PositiveMap.find ctx raw) as [[]|] eqn:raw_ctx; try discriminate.
  destruct (consistent ctx (item_extend r r0) raw_ctx) as (value & entry & evaluated).
  cbn [eval_item] in evaluated.
  destruct (ctx_at entries r) as [G'|] eqn:prefix; try discriminate.
  destruct (eval_rty entries r0) as [C|] eqn:ty; try discriminate.
  injection evaluated as <-. unfold ctx_at in found.
  rewrite entry in found. injection found as <-.
  cbn [lookup len] in *. injection size as size. rewrite size.
  destruct (Nat.eqb i n).
  - injection result as <-. congruence.
  - exact (IH r G' size prefix result typed).
Qed.

Definition fast_variable c i A :=
  match ctx_at entries c with
  | Some G =>
      match raw_slot (len G) c i with Some B => rty_eqb B A | None => false end
  | None => false
  end.

Lemma fast_variable_sound c i A G B :
  ctx_at entries c = Some G -> eval_rty entries A = Some B ->
  fast_variable c i A = true -> lookup G i = Some B.
Proof.
  intros ctx ty. unfold fast_variable. rewrite ctx.
  destruct (raw_slot (len G) c i) as [A'|] eqn:slot; [|discriminate].
  intros matched. apply rty_eqb_sound in matched. subst A'.
  exact (raw_slot_sound (len G) c G i A B eq_refl ctx slot ty).
Qed.

Definition fast_coherence claims c h args A :=
  match PositiveMap.find h raw with
  | Some (item_head d B) => fast_args claims c args d &&
      inst_type index fuel (rev args) B A
  | _ => false
  end.

Theorem fast_coherence_sound claims c h args G D B s A A' :
  raw_claims_sound claims -> ctx_at entries c = Some G -> wf_ctx sig side G ->
  PositiveMap.find h entries = Some (head_entry D B) -> head_wf sig side D B ->
  eval_args entries args = Some s -> eval_rty entries A = Some A' ->
  fast_coherence claims c h args A = true ->
  wf_tm sig side G (coh D B s) A'.
Proof.
  intros sound ctx ambient head valid_head sub expected.
  unfold fast_coherence.
  destruct (PositiveMap.find h raw) as [[]|] eqn:raw_head; try discriminate.
  intros checked. apply andb_true_iff in checked as [args_ok inst_ok].
  destruct (consistent h (item_head r r0) raw_head) as (value & found & evaluated).
  rewrite head in found. injection found as <-.
  cbn [eval_item] in evaluated.
  destruct (ctx_at entries r) as [prefix|] eqn:body_ctx; try discriminate.
  destruct (eval_rty entries r0) as [target|] eqn:body_type; try discriminate.
  injection evaluated as <- <-.
  rewrite <- (inst_type_sound index consistent fuel args s r0 A target A'
    sub body_type expected inst_ok).
  destruct target as [|B t u]; [destruct valid_head|].
  destruct valid_head as [[[p w] formed] test].
  exact (wf_coh sig side G prefix B t u s p w formed test
    (fast_args_sound claims c args r G prefix s sound ctx ambient body_ctx sub args_ok)).
Qed.

Definition same_claim claims c id A :=
  match raw_claim claims c id with
  | Some B => rty_eqb B A
  | None => false
  end.

Lemma same_claim_sound claims c id A B G t :
  raw_claims_sound claims ->
  ctx_at entries c = Some G -> term_at entries id = Some t ->
  eval_rty entries A = Some B -> same_claim claims c id A = true ->
  wf_tm sig side G t B.
Proof.
  intros sound ctx term evaluated. unfold same_claim.
  destruct (raw_claim claims c id) as [A'|] eqn:claimed; [|discriminate].
  intros same. apply rty_eqb_sound in same. subst A'.
  destruct (sound c id A claimed) as (B' & a_eval & proof).
  rewrite evaluated in a_eval. injection a_eval as equal. subst B'.
  exact (proof G t ctx term).
Qed.

Definition fast_rty claims c A :=
  match A with
  | rstar => true
  | rarr B x y => same_claim claims c x B && same_claim claims c y B
  end.

Lemma fast_rty_sound claims c G A B :
  raw_claims_sound claims -> ctx_at entries c = Some G -> wf_ctx sig side G ->
  eval_rty entries A = Some B -> fast_rty claims c A = true ->
  wf_ty sig side G B.
Proof.
  intros sound ctx ambient. destruct A as [|A x y]; cbn [eval_rty fast_rty].
  - intros equals _. injection equals as <-. now constructor.
  - destruct (eval_rty entries A) as [A'|] eqn:base; [|discriminate].
    destruct (term_at entries x) as [t|] eqn:source; [|discriminate].
    destruct (term_at entries y) as [u|] eqn:target; [|discriminate].
    intros equals checked. injection equals as <-.
    apply andb_true_iff in checked as [t_ok u_ok]. apply wf_arr.
    + exact (same_claim_sound claims c x A A' G t sound ctx source base t_ok).
    + exact (same_claim_sound claims c y A A' G u sound ctx target base u_ok).
Qed.

End Fast.
