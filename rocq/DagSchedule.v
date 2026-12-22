From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax TypingWith CheckWith PastingCheck DagTable DagIndexed DagClaims DagFast.

(* The producer orders contexts, head checks, and typing claims so that
   every prerequisite is checked before use. The order is untrusted. *)
Inductive action :=
| check_context : reference -> action
| check_coherence_head : reference -> action
| check_term_claim : reference -> reference -> rty -> action.

Section Schedule.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Record checked := {
  contexts : PositiveMap.t unit;
  heads : PositiveMap.t unit;
  terms : term_claims sig;
  raw_types : raw_claims
}.

Definition initial : checked :=
  {| contexts := PositiveMap.empty unit;
     heads := PositiveMap.empty unit;
     terms := PositiveMap.empty (PositiveMap.t (Ty K));
     raw_types := PositiveMap.empty (PositiveMap.t rty) |}.

Definition add_context cache c :=
  {| contexts := PositiveMap.add c tt (contexts cache);
     heads := heads cache; terms := terms cache; raw_types := raw_types cache |}.
Definition add_head cache h :=
  {| contexts := contexts cache;
     heads := PositiveMap.add h tt (heads cache); terms := terms cache;
     raw_types := raw_types cache |}.
Definition add_claim cache c n A decoded_ty :=
  {| contexts := contexts cache; heads := heads cache;
     terms := cache_claim sig (terms cache) c n decoded_ty;
     raw_types := add_raw_claim (raw_types cache) c n A |}.

Definition known (ids : PositiveMap.t unit) (id : reference) : bool :=
  match PositiveMap.find id ids with Some _ => true | None => false end.

Lemma known_add ids x y :
  known (PositiveMap.add x tt ids) y = true ->
  {x = y} + {known ids y = true}.
Proof.
  intros known_y. destruct (Pos.eq_dec x y) as [equal|different]; [now left|right].
  unfold known in *. now rewrite PositiveMap.gso in known_y by congruence.
Qed.

Context (index : @indexed K) (fuel : nat).
Context (head_hint : reference -> rty -> bool).
Local Notation values := (decoded index).
Local Notation raw := (raw_items index).

Definition cached_rty_ok cache c A :=
  if fast_rty (raw_types cache) c A then true
  else check_rty sig values (terms cache) c A.

Definition context_ok cache id : bool :=
  match PositiveMap.find id raw with
  | Some item_empty => true
  | Some (item_extend prefix A) =>
      known (contexts cache) prefix && cached_rty_ok cache prefix A
  | _ => false
  end.

Definition hinted_head cache c A :=
  match ctx_at values c, eval_rty values A with
  | Some D, Some (arr _ _ _) =>
      check_pasting (eqb_const sig) D && cached_rty_ok cache c A
  | _, _ => false
  end.

Definition head_ok cache id : bool :=
  match PositiveMap.find id raw with
  | Some (item_head c A) =>
      known (contexts cache) c &&
      (if head_hint c A then hinted_head cache c A else check_head sig side values (terms cache) c A)
  | _ => false
  end.

Definition infer_from_cache cache c n : option (Ty K) :=
  match PositiveMap.find n raw with
  | Some (item_var i) =>
      match ctx_at values c with Some G => lookup G i | None => None end
  | Some (item_coh h args) =>
      if known (heads cache) h
      then infer_application sig values (terms cache) c h args
      else None
  | _ => None
  end.

Definition fast_claim cache c n A : bool :=
  match PositiveMap.find n raw with
  | Some (item_var i) => fast_variable sig index c i A
  | Some (item_coh h args) =>
      known (heads cache) h && fast_coherence sig index fuel (raw_types cache) c h args A
  | _ => false
  end.

Definition claim_ok cache c n A B : bool :=
  if fast_claim cache c n A then true else type_matches sig (infer_from_cache cache c n) B.

Definition step cache a : option checked :=
  match a with
  | check_context c => if context_ok cache c then Some (add_context cache c) else None
  | check_coherence_head h => if head_ok cache h then Some (add_head cache h) else None
  | check_term_claim c n A =>
      if known (contexts cache) c then
        match eval_rty values A with
        | Some B =>
            if claim_ok cache c n A B
            then Some (add_claim cache c n A B) else None
        | None => None
        end
      else None
  end.

Record cache_sound (cache : checked) : Type := {
  contexts_sound : forall c G, known (contexts cache) c = true ->
    ctx_at values c = Some G -> wf_ctx sig side G;
  heads_sound : forall h D B, known (heads cache) h = true ->
    PositiveMap.find h values = Some (head_entry D B) -> head_wf sig side D B;
  terms_sound : claims_sound sig side values (terms cache);
  raw_types_sound : raw_claims_sound sig side index (raw_types cache)
}.

Hypothesis consistent : indexed_sound index.
Hypothesis head_hint_sound : forall c A D B t u,
  ctx_at values c = Some D -> eval_rty values A = Some (arr B t u) ->
  head_hint c A = true -> side D B t u = true.

Local Lemma cached_rty_sound cache c G A B :
  cache_sound cache -> ctx_at values c = Some G -> wf_ctx sig side G ->
  eval_rty values A = Some B -> cached_rty_ok cache c A = true ->
  wf_ty sig side G B.
Proof.
  intros sound ctx ambient ty. unfold cached_rty_ok.
  destruct (fast_rty (raw_types cache) c A) eqn:fast; intros type_ok.
  - exact (fast_rty_sound sig side index _ _ _ _ _ (raw_types_sound _ sound) ctx ambient ty fast).
  - exact (check_rty_sound sig side values (terms cache) c G A B
      (terms_sound _ sound) ctx ambient ty type_ok).
Qed.

Lemma context_ok_sound cache id G :
  cache_sound cache -> context_ok cache id = true -> ctx_at values id = Some G ->
  wf_ctx sig side G.
Proof.
  intros sound. unfold context_ok.
  destruct (PositiveMap.find id raw) as [[]|] eqn:stored; try discriminate.
  - intros _ ctx.
    destruct (consistent id item_empty stored) as (value & entry & eval).
    cbn [eval_item] in eval. injection eval as <-.
    unfold ctx_at in ctx. rewrite entry in ctx. injection ctx as <-.
    exact (wf_empty sig side).
  - intros ok. apply andb_true_iff in ok as [prefix_ok type_ok].
    intros ctx.
    destruct (consistent id (item_extend r r0) stored) as (value & entry & eval).
    cbn [eval_item] in eval.
    destruct (ctx_at values r) as [prefix|] eqn:pref; [|discriminate].
    destruct (eval_rty values r0) as [A|] eqn:ty; [|discriminate].
    injection eval as <-.
    unfold ctx_at in ctx. rewrite entry in ctx. injection ctx as <-.
    pose proof (contexts_sound _ sound r prefix prefix_ok pref) as ambient.
    apply wf_extend; [exact ambient|].
    exact (cached_rty_sound cache r prefix r0 A sound pref ambient ty type_ok).
Qed.

Lemma head_ok_sound cache id D B :
  cache_sound cache -> head_ok cache id = true ->
  PositiveMap.find id values = Some (head_entry D B) -> head_wf sig side D B.
Proof.
  intros sound. unfold head_ok.
  destruct (PositiveMap.find id raw) as [[]|] eqn:stored; try discriminate.
  intros ok found. apply andb_true_iff in ok as [ctx_ok head_ok'].
  destruct (consistent id (item_head r r0) stored) as (value & entry & eval).
  rewrite found in entry. injection entry as <-.
  cbn [eval_item] in eval.
  destruct (ctx_at values r) as [G|] eqn:ctx; [|discriminate].
  destruct (eval_rty values r0) as [A|] eqn:ty; [|discriminate].
  injection eval as <- <-.
  pose proof (contexts_sound _ sound r G ctx_ok ctx) as ambient.
  destruct (head_hint r r0) eqn:hint.
  - unfold hinted_head in head_ok'. rewrite ctx, ty in head_ok'.
    destruct A as [|A t u]; [discriminate|].
    apply andb_true_iff in head_ok' as [ps_ok type_ok].
    cbn [head_wf]. repeat split.
    + exact (check_pasting_sound _ (eqb_const_sound sig) G ps_ok).
    + exact ambient.
    + exact (cached_rty_sound cache r G r0 (arr A t u) sound ctx ambient ty type_ok).
    + exact (head_hint_sound r r0 G A t u ctx ty hint).
  - exact (check_head_sound sig side values (terms cache) r r0 G A
      (terms_sound _ sound) ctx ambient ty head_ok').
Qed.

Lemma infer_from_cache_sound cache c n G t A :
  cache_sound cache -> known (contexts cache) c = true -> ctx_at values c = Some G ->
  term_at values n = Some t -> infer_from_cache cache c n = Some A ->
  wf_tm sig side G t A.
Proof.
  intros sound ctx_ok ctx term. unfold infer_from_cache.
  pose proof (contexts_sound _ sound c G ctx_ok ctx) as ambient.
  destruct (PositiveMap.find n raw) as [[]|] eqn:stored; try discriminate.
  - rewrite ctx. intros found.
    destruct (consistent n (item_var n0) stored) as (value & entry & eval).
    cbn [eval_item] in eval. injection eval as <-.
    unfold term_at in term. rewrite entry in term. injection term as <-.
    exact (wf_var sig side G n0 A ambient found).
  - destruct (known (heads cache) r) eqn:head_checked; [|discriminate].
    intros inferred.
    destruct (consistent n (item_coh r l) stored) as (value & entry & eval).
    cbn [eval_item] in eval.
    destruct (PositiveMap.find r values) as [[]|] eqn:head; try discriminate.
    destruct (eval_args values l) as [s|] eqn:args; [|discriminate].
    injection eval as <-.
    unfold term_at in term. rewrite entry in term. injection term as <-.
    eapply infer_application_sound; [exact (terms_sound _ sound)|exact ctx|exact ambient|
      exact head|exact (heads_sound _ sound _ _ _ head_checked head)|exact args|exact inferred].
Qed.

Lemma claim_ok_sound cache c n G t A B :
  cache_sound cache -> known (contexts cache) c = true -> ctx_at values c = Some G ->
  term_at values n = Some t -> eval_rty values A = Some B ->
  claim_ok cache c n A B = true -> wf_tm sig side G t B.
Proof.
  intros sound ctx_ok ctx term ty. unfold claim_ok.
  destruct (fast_claim cache c n A) eqn:fast; cbn [orb]; intros checked.
  - unfold fast_claim in fast.
    destruct (PositiveMap.find n raw) as [[]|] eqn:stored; try discriminate.
    + destruct (consistent n (item_var n0) stored) as (value & entry & eval).
      cbn [eval_item] in eval. injection eval as <-.
      unfold term_at in term. rewrite entry in term. injection term as <-.
      exact (wf_var sig side G n0 B (contexts_sound _ sound c G ctx_ok ctx)
        (fast_variable_sound sig index consistent c n0 A G B ctx ty fast)).
    + apply andb_true_iff in fast as [head_checked inst].
      destruct (consistent n (item_coh r l) stored) as (value & entry & eval).
      cbn [eval_item] in eval.
      destruct (PositiveMap.find r values) as [[]|] eqn:head; try discriminate.
      destruct (eval_args values l) as [s|] eqn:args; [|discriminate].
      injection eval as <-.
      unfold term_at in term. rewrite entry in term. injection term as <-.
      eapply fast_coherence_sound; [exact consistent|exact (raw_types_sound _ sound)|
        exact ctx|exact (contexts_sound _ sound c G ctx_ok ctx)|exact head|
        exact (heads_sound _ sound _ _ _ head_checked head)|exact args|exact ty|exact inst].
  - exact (infer_from_cache_sound cache c n G t B sound ctx_ok ctx term
      (type_matches_sound sig _ _ checked)).
Qed.

Lemma step_sound cache a cache' :
  cache_sound cache -> step cache a = Some cache' -> cache_sound cache'.
Proof.
  intros sound.
  destruct a as [id|id|c n A]; cbn [step].
  - destruct (context_ok cache id) eqn:valid; [|discriminate].
    intros equal. injection equal as <-. constructor.
    + intros c G marked ctx. apply known_add in marked as [<-|old].
      * exact (context_ok_sound cache id G sound valid ctx).
      * exact (contexts_sound _ sound c G old ctx).
    + exact (heads_sound _ sound).
    + exact (terms_sound _ sound).
    + exact (raw_types_sound _ sound).
  - destruct (head_ok cache id) eqn:valid; [|discriminate].
    intros equal. injection equal as <-. constructor.
    + exact (contexts_sound _ sound).
    + intros h D B marked head. apply known_add in marked as [<-|old].
      * exact (head_ok_sound cache id D B sound valid head).
      * exact (heads_sound _ sound h D B old head).
    + exact (terms_sound _ sound).
    + exact (raw_types_sound _ sound).
  - destruct (known (contexts cache) c) eqn:ctx_ok; [|discriminate].
    destruct (eval_rty values A) as [B|] eqn:ty; [|discriminate].
    destruct (claim_ok cache c n A B) eqn:valid; [|discriminate].
    intros equal. injection equal as <-. constructor.
    + exact (contexts_sound _ sound).
    + exact (heads_sound _ sound).
    + apply cache_claim_sound; [exact (terms_sound _ sound)|].
      intros G t ctx term. exact (claim_ok_sound cache c n G t A B sound ctx_ok ctx term ty valid).
    + apply add_raw_claim_sound; [exact (raw_types_sound _ sound)|].
      exists B. split; [exact ty|].
      intros G t ctx term. exact (claim_ok_sound cache c n G t A B sound ctx_ok ctx term ty valid).
Qed.

Fixpoint run_actions cache actions :=
  match actions with
  | nil => Some cache
  | a :: remaining =>
      match step cache a with Some next => run_actions next remaining | None => None end
  end.

Lemma run_actions_sound actions start out :
  cache_sound start -> run_actions start actions = Some out -> cache_sound out.
Proof.
  revert start. induction actions as [|a actions IH]; intros start sound ran.
  - change (Some start = Some out) in ran. now injection ran as <-.
  - cbn [run_actions] in ran.
    destruct (step start a) as [next|] eqn:checked_action; [|discriminate].
    exact (IH next (step_sound start a next sound checked_action) ran).
Qed.

Lemma initial_sound : cache_sound initial.
Proof.
  constructor.
  - intros c G impossible. unfold known, initial in impossible.
    cbn [contexts] in impossible. rewrite PositiveMap.gempty in impossible. discriminate.
  - intros h D B impossible. unfold known, initial in impossible.
    cbn [heads] in impossible. rewrite PositiveMap.gempty in impossible. discriminate.
  - intros c n G t A _ _ impossible. unfold claim_type, initial in impossible.
    cbn [terms] in impossible. rewrite PositiveMap.gempty in impossible. discriminate.
  - intros c n A impossible. unfold raw_claim, initial in impossible.
    cbn [raw_types] in impossible. rewrite PositiveMap.gempty in impossible. discriminate.
Qed.

End Schedule.

Fixpoint count_items (items : list item) (count : nat) : nat :=
  match items with
  | nil => count
  | _ :: rest => count_items rest (S count)
  end.

Section Run.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Context (make_hint : nat -> @indexed K -> reference -> rty -> bool).

Definition check_indexed_with index count (actions : list action) (q : query) : bool :=
  match run_actions sig side index count (make_hint count index) (initial sig) actions with
  | Some cache =>
      match ctx_at (decoded index) (query_ctx q), term_at (decoded index) (query_term q),
            eval_rty (decoded index) (query_ty q) with
      | Some _, Some _, Some B =>
          if same_claim (raw_types sig cache) (query_ctx q) (query_term q) (query_ty q)
          then true
          else type_matches sig (claim_type sig (terms sig cache) (query_ctx q) (query_term q)) B
      | _, _, _ => false
      end
  | None => false
  end.

Definition check_scheduled_with items actions q : bool :=
  match @read_indexed K items with
  | Some index => check_indexed_with index (count_items items 0) actions q
  | None => false
  end.

Hypothesis hint_sound : forall count index c A D B t u,
  indexed_sound index -> ctx_at (decoded index) c = Some D ->
  eval_rty (decoded index) A = Some (arr B t u) ->
  make_hint count index c A = true -> side D B t u = true.

Theorem check_indexed_with_sound index count actions q :
  indexed_sound index ->
  check_indexed_with index count actions q = true ->
  { G : Ctx K & { t : Tm K & { A : Ty K &
      ((ctx_at (decoded index) (query_ctx q) = Some G) *
       (term_at (decoded index) (query_term q) = Some t) *
       (eval_rty (decoded index) (query_ty q) = Some A) *
       wf_tm sig side G t A)%type } } }.
Proof.
  intros consistent. unfold check_indexed_with.
  destruct (run_actions sig side index count (make_hint count index) (initial sig) actions)
    as [cache|] eqn:ran; [|discriminate].
  destruct (ctx_at (decoded index) (query_ctx q)) as [G|] eqn:ctx; [|discriminate].
  destruct (term_at (decoded index) (query_term q)) as [t|] eqn:term; [|discriminate].
  destruct (eval_rty (decoded index) (query_ty q)) as [A|] eqn:ty; [|discriminate].
  intros checked.
  pose proof (run_actions_sound sig side index count (make_hint count index)
    consistent ltac:(intros; eapply hint_sound; eauto)
    actions (initial sig) cache (initial_sound sig side index) ran) as sound.
  exists G, t, A. repeat split; try assumption.
  destruct (same_claim (raw_types sig cache) (query_ctx q) (query_term q) (query_ty q))
    eqn:same.
  - exact (same_claim_sound sig side index _ _ _ _ _ _ _ (raw_types_sound _ _ _ cache sound)
      ctx term ty same).
  - exact (terms_sound _ _ _ cache sound (query_ctx q) (query_term q) G t A ctx term
      (type_matches_sound sig _ _ checked)).
Qed.

Theorem check_scheduled_with_sound items actions q :
  check_scheduled_with items actions q = true ->
  { index : @indexed K &
    { G : Ctx K & { t : Tm K & { A : Ty K &
      ((read_indexed items = Some index) *
       (ctx_at (decoded index) (query_ctx q) = Some G) *
       (term_at (decoded index) (query_term q) = Some t) *
       (eval_rty (decoded index) (query_ty q) = Some A) *
       wf_tm sig side G t A)%type } } } }.
Proof.
  unfold check_scheduled_with.
  destruct (read_indexed items) as [index|] eqn:parsed; [|discriminate].
  intros accepted.
  destruct (check_indexed_with_sound index _ actions q (read_indexed_sound items index parsed) accepted)
    as (G & t & A & [[[ctx term] ty] derivation]).
  exists index, G, t, A. repeat split; assumption.
Qed.

End Run.

Definition check_scheduled sig side :=
  check_scheduled_with sig side (fun _ _ _ _ => false).

Definition check_scheduled_sound sig side :=
  check_scheduled_with_sound sig side (fun _ _ _ _ => false)
    ltac:(intros; discriminate).
