From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive.
From CaTTExp Require Import Syntax TypingWith GrayMarks DagTable DagIndexed DagSchedule.
Import ListNotations.

Definition verdict_eqb a b := Bool.eqb (jinv a) (jinv b) && Bool.eqb (jps a) (jps b).

Lemma verdict_eqb_sound a b : verdict_eqb a b = true -> a = b.
Proof.
  destruct a as [ai ap], b as [bi bp]. unfold verdict_eqb. simpl.
  rewrite andb_true_iff, !Bool.eqb_true_iff. now intros [-> ->].
Qed.

Definition mark_cache := PositiveMap.t verdict.

Section Marks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (index : @indexed K) (ms : marks) (G : Ctx K).
Local Notation entries := (decoded index).
Local Notation raw := (raw_items index).

Definition mark_cache_sound (cache : mark_cache) :=
  forall id t v, term_at entries id = Some t -> PositiveMap.find id cache = Some v ->
    judge sig ms G t = v.

Hypothesis indexed_ok : indexed_sound index.

Definition known_mark (cache : mark_cache) id :=
  match PositiveMap.find id raw with
  | Some (item_var i) => Some (judge sig ms G (var i))
  | _ => PositiveMap.find id cache
  end.

Lemma known_mark_sound cache id t v :
  mark_cache_sound cache -> term_at entries id = Some t ->
  known_mark cache id = Some v -> judge sig ms G t = v.
Proof.
  intros sound term. unfold known_mark.
  destruct (PositiveMap.find id raw) as [[i|h args| |c A|c A]|] eqn:raw_id;
    try (exact (sound id t v term)).
  intros checked.
  destruct (indexed_ok id (item_var i) raw_id) as (value & entry & decoded_var).
  cbn [eval_item] in decoded_var. injection decoded_var as <-.
  unfold term_at in term. rewrite entry in term. injection term as <-.
  now injection checked.
Qed.

Fixpoint mark_args (cache : mark_cache) (args : list reference) : option (list verdict) :=
  match args with
  | [] => Some []
  | id :: rest =>
      match known_mark cache id, mark_args cache rest with
      | Some v, Some vs => Some (vs ++ [v])
      | _, _ => None
      end
  end.

Lemma mark_args_sound cache args s vs :
  mark_cache_sound cache ->
  eval_args entries args = Some s -> mark_args cache args = Some vs ->
  judge_sub sig ms G s = vs.
Proof.
  intros sound. revert s vs.
  induction args as [|id args IH]; intros s vs parsed checked; cbn [eval_args mark_args] in *.
  - now injection parsed as <-; injection checked as <-.
  - destruct (term_at entries id) as [t|] eqn:term; try discriminate.
    destruct (eval_args entries args) as [r|] eqn:sub; try discriminate.
    destruct (known_mark cache id) as [v|] eqn:found; try discriminate.
    destruct (mark_args cache args) as [judgments|] eqn:marked; try discriminate.
    injection parsed as <-. injection checked as <-.
    change (judge_sub sig ms G r ++ [judge sig ms G t] = judgments ++ [v]).
    now rewrite (IH r judgments eq_refl eq_refl), (known_mark_sound cache id t v sound term found).
Qed.

Definition mark_entry (cache : mark_cache) id : option verdict :=
  match PositiveMap.find id raw with
  | Some (item_var i) => Some (judge sig ms G (var i))
  | Some (item_coh h args) =>
      match PositiveMap.find h entries, eval_args entries args, mark_args cache args with
      | Some (head_entry D A), Some s, Some vs => Some (coherence_verdict sig ms D A vs s)
      | _, _, _ => None
      end
  | _ => None
  end.

Lemma mark_entry_sound cache id t v :
  mark_cache_sound cache ->
  term_at entries id = Some t -> mark_entry cache id = Some v -> judge sig ms G t = v.
Proof.
  intros sound term. unfold mark_entry.
  destruct (PositiveMap.find id raw) as [item|] eqn:found; try discriminate.
  destruct item as [i|h args| |c A|c A]; try discriminate.
  - intros marked.
    destruct (indexed_ok id (item_var i) found) as (value & entry & eval).
    cbn [eval_item] in eval. injection eval as <-.
    unfold term_at in term. rewrite entry in term. injection term as <-.
    now injection marked.
  - destruct (PositiveMap.find h entries) as [[]|] eqn:head; try discriminate.
    destruct (eval_args entries args) as [s|] eqn:sub; try discriminate.
    destruct (mark_args cache args) as [vs|] eqn:marked; try discriminate.
    intros marked_head. injection marked_head as <-.
    destruct (indexed_ok id (item_coh h args) found) as (value & entry & eval).
    cbn [eval_item] in eval. rewrite head, sub in eval. injection eval as <-.
    unfold term_at in term. rewrite entry in term. injection term as <-.
    change (coherence_verdict sig ms c t0 (judge_sub sig ms G s) s =
            coherence_verdict sig ms c t0 vs s).
    now rewrite (mark_args_sound cache args s vs sound sub marked).
Qed.

Fixpoint run_mark_claims cache (claims : list (reference * verdict)) : option mark_cache :=
  match claims with
  | [] => Some cache
  | (id, v) :: rest =>
      match mark_entry cache id with
      | Some actual =>
          if verdict_eqb actual v
          then run_mark_claims (PositiveMap.add id v cache) rest else None
      | None => None
      end
  end.

Lemma run_mark_claims_sound claims cache result :
  mark_cache_sound cache -> run_mark_claims cache claims = Some result ->
  mark_cache_sound result.
Proof.
  revert cache. induction claims as [|[id v] claims IH]; intros cache sound ran.
  - cbn [run_mark_claims] in ran. injection ran as <-. exact sound.
  - cbn [run_mark_claims] in ran.
    destruct (mark_entry cache id) as [actual|] eqn:computed; try discriminate.
    destruct (verdict_eqb actual v) eqn:same; try discriminate.
    eapply IH; [|exact ran]. intros n t verdict term found.
    destruct (Pos.eq_dec n id) as [<-|different].
    + rewrite PositiveMap.gss in found. injection found as <-.
      apply verdict_eqb_sound in same. subst actual.
      exact (mark_entry_sound cache n t v sound term computed).
    + rewrite PositiveMap.gso in found by exact different.
      exact (sound n t verdict term found).
Qed.

Definition check_mark_claims claims id expected :=
  match run_mark_claims (PositiveMap.empty verdict) claims with
  | Some result =>
      match known_mark result id with
      | Some v => verdict_eqb v expected
      | None => false
      end
  | None => false
  end.

Theorem check_mark_claims_sound claims id t expected :
  term_at entries id = Some t ->
  check_mark_claims claims id expected = true -> judge sig ms G t = expected.
Proof.
  intros term. unfold check_mark_claims.
  destruct (run_mark_claims (PositiveMap.empty verdict) claims) as [result|] eqn:ran;
    [|discriminate].
  destruct (known_mark result id) as [v|] eqn:cached; [|discriminate].
  intros expected_eq. apply verdict_eqb_sound in expected_eq. subst v.
  assert (empty_sound : mark_cache_sound (PositiveMap.empty verdict)).
  { intros n u v _ unavailable. rewrite PositiveMap.gempty in unavailable. discriminate. }
  exact (known_mark_sound result id t expected
    (run_mark_claims_sound claims _ result empty_sound ran) term cached).
Qed.

End Marks.

Section Certificate.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Definition check_marks_on_query items q ms mark_claims expected :=
  match @read_indexed K items with
  | Some index =>
      match ctx_at (decoded index) (query_ctx q) with
      | Some G => check_mark_claims sig index ms G mark_claims (query_term q) expected
      | None => false
      end
  | None => false
  end.

Definition check_typed_marks items actions q ms mark_claims expected :=
  if check_scheduled sig side items actions q
  then check_marks_on_query items q ms mark_claims expected
  else false.

Theorem check_typed_marks_sound items actions q ms mark_claims expected :
  check_typed_marks items actions q ms mark_claims expected = true ->
  { index : @indexed K &
    { G : Ctx K & { t : Tm K & { A : Ty K &
      ((read_indexed items = Some index) *
       (ctx_at (decoded index) (query_ctx q) = Some G) *
       (term_at (decoded index) (query_term q) = Some t) *
       (eval_rty (decoded index) (query_ty q) = Some A) *
       wf_tm sig side G t A *
       (judge sig ms G t = expected))%type } } } }.
Proof.
  unfold check_typed_marks.
  destruct (check_scheduled sig side items actions q) eqn:typed; [|discriminate].
  destruct (check_scheduled_sound sig side items actions q typed)
    as (index & G & t & A & [[[[read ctx] term] ty] derivation]).
  unfold check_marks_on_query. rewrite read, ctx. intros marked.
  exists index, G, t, A. repeat split; try assumption.
  exact (check_mark_claims_sound sig index ms G (read_indexed_sound items index read)
    mark_claims (query_term q) t expected term marked).
Qed.

End Certificate.
