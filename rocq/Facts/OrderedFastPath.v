From Stdlib Require Import FMapPositive PArith Lia.
From CaTTExp.Facts Require Import Presupposition ContextIndex ResultTypeFormation
  ContractionReflexivity ContractionReflexivityTyping SideChecks KernelSymbolFormation
  RuleResultScope TermFormation SubstitutionJudgment TypedSubstitutionLaws.
(* A call-depth traversal can finish without evaluating the termination rank.
   It keeps the ordered schedule and reuses premises checked during this run. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality FieldMorphismComputation MorphismContractionComputation OrderedChecker OrderedDecision OrderedSchedule PreparedDeclarationParts SharedArgumentSubstitution SharedOperationSymbols.

Local Notation "a && b" := (if a then b else false).

Local Definition memo_side_eq s s' :=
  match s, s' with
  | s_gap k g A, s_gap k' g' A' => eqk k k' && (g =? g') && eqty A A'
  | s_coherent Γ A, s_coherent Γ' A' => ctx_eqb Γ Γ' && eqty A A'
  | s_cells A, s_cells A' | s_maps A, s_maps A' => eqty A A'
  | s_signature P, s_signature P' | s_any P, s_any P' => eqsg P P'
  | _, _ => false
  end.

Local Definition memo_judgment_eq J J' :=
  match J, J' with
  | j_ctx Γ, j_ctx Γ' => ctx_eqb Γ Γ'
  | j_ty Γ A, j_ty Γ' A' => ctx_eqb Γ Γ' && eqty A A'
  | j_tm Γ t A, j_tm Γ' t' A' => ctx_eqb Γ Γ' && eqtm t t' && eqty A A'
  | j_args Γ s Δ, j_args Γ' s' Δ' | j_sub Γ s Δ, j_sub Γ' s' Δ' =>
      ctx_eqb Γ Γ' && leqb eqtm s s' && ctx_eqb Δ Δ'
  | j_side s, j_side s' => memo_side_eq s s'
  | j_natural Γ P C D, j_natural Γ' P' C' D' =>
      match D, D' with
      | no_families, no_families => ctx_eqb Γ Γ' && eqsg P P' && eqty C C'
      | _, _ => false
      end
  | _, _ => false
  end.

Local Lemma memo_andb_true (a b : bool) :
  (if a then b else false) = true <-> a = true /\ b = true.
Proof. destruct a, b; intuition congruence. Qed.

Local Lemma memo_ctx_eq Γ Δ : ctx_eqb Γ Δ = true <-> Γ = Δ.
Proof. apply leqb_eq, eqty_eq. Qed.

Local Lemma memo_args_eq s t : leqb eqtm s t = true <-> s = t.
Proof. apply leqb_eq, eqtm_eq. Qed.

Local Ltac memo_eq :=
  repeat rewrite memo_andb_true;
  repeat (rewrite eqk_eq || rewrite Nat.eqb_eq || rewrite eqty_eq ||
    rewrite eqsg_eq || rewrite eqtm_eq || rewrite memo_ctx_eq || rewrite memo_args_eq);
  intuition congruence.

Local Lemma memo_side_eq_sound s s' : memo_side_eq s s' = true -> s = s'.
Proof. destruct s, s'; cbn [memo_side_eq]; try discriminate; memo_eq. Qed.

Local Lemma memo_judgment_eq_sound J J' : memo_judgment_eq J J' = true -> J = J'.
Proof.
  destruct J as [Γ|Γ A|Γ t A|Γ s Δ|Γ s Δ|s|Γ P C D],
    J' as [Γ'|Γ' A'|Γ' t' A'|Γ' s' Δ'|Γ' s' Δ'|s'|Γ' P' C' D'];
    cbn [memo_judgment_eq]; try discriminate.
  all: try solve [now intros ->%memo_side_eq_sound].
  all: try (destruct D, D'; cbn [memo_judgment_eq]; try discriminate).
  all: memo_eq.
Qed.

(* Keep the latest two batches of completed judgments, indexed by their
   ambient context within each batch. Dropping a batch does not walk its keys. *)
Record memo_cache (Key : Type) := MemoCache {
  recent_keys : PositiveMap.t (list Key);
  previous_keys : PositiveMap.t (list Key);
  insertions_left : nat
}.

Arguments MemoCache {Key} _ _ _.
Arguments recent_keys {Key} _.
Arguments previous_keys {Key} _.
Arguments insertions_left {Key} _.

Local Definition memo_empty {Key} : memo_cache Key :=
  MemoCache (PositiveMap.empty _) (PositiveMap.empty _) 1024.

Local Definition memoable J :=
  match J with j_natural _ _ _ (displayed_families _ _ _ _) => false | _ => true end.

Local Definition memo_add {Key} slot (J : Key) entries :=
  PositiveMap.add slot (J :: lookup_bucket slot entries) entries.

Local Definition memo_push {Key} (eligible : Key -> bool) slot J (cache : memo_cache Key) :=
  if eligible J then
  match insertions_left cache with
  | 0 => MemoCache (memo_add slot J (PositiveMap.empty _)) (recent_keys cache) 1023
  | S n => MemoCache (memo_add slot J (recent_keys cache)) (previous_keys cache) n
  end
  else cache.

Local Fixpoint memo_list_hit {Key} (compare : Key -> Key -> bool) (J : Key) (checked : list Key) :=
  match checked with
  | [] => false
  | K :: rest => if compare J K then true else memo_list_hit compare J rest
  end.

Local Lemma memo_list_hit_exists {Key} compare (J : Key) checked :
  memo_list_hit compare J checked = true <-> exists K, In K checked /\ compare J K = true.
Proof.
  assert (memo_list_hit compare J checked = existsb (compare J) checked).
  { induction checked as [|K rest IH]; [reflexivity|].
    cbn [memo_list_hit existsb]. now destruct (compare J K). }
  rewrite H. apply existsb_exists.
Qed.

Local Definition memo_hit {Key} (eligible : Key -> bool) (compare : Key -> Key -> bool)
    slot J (cache : memo_cache Key) :=
  if eligible J then
    if memo_list_hit compare J (lookup_bucket slot (recent_keys cache)) then true
    else memo_list_hit compare J (lookup_bucket slot (previous_keys cache))
  else false.

Local Definition memo_batch_valid {Key} (holds : positive -> Key -> Prop) entries :=
  forall slot, Forall (holds slot) (lookup_bucket slot entries).

Local Definition memo_valid {Key} (holds : positive -> Key -> Prop) cache :=
  memo_batch_valid holds (recent_keys cache) /\
  memo_batch_valid holds (previous_keys cache).

Local Lemma memo_batch_empty_valid {Key} (holds : positive -> Key -> Prop) :
  memo_batch_valid holds (PositiveMap.empty _).
Proof. intro slot. unfold lookup_bucket. now rewrite PositiveMap.gempty. Qed.

Local Lemma memo_empty_valid {Key} (holds : positive -> Key -> Prop) : memo_valid holds memo_empty.
Proof. split; apply memo_batch_empty_valid. Qed.

Local Lemma memo_add_valid {Key} (holds : positive -> Key -> Prop) slot J entries :
  holds slot J -> memo_batch_valid holds entries -> memo_batch_valid holds (memo_add slot J entries).
Proof.
  intros proof valid key. unfold memo_add, lookup_bucket at 1.
  destruct (Pos.eq_dec key slot) as [->|different].
  - rewrite PositiveMap.gss. constructor; auto.
  - rewrite PositiveMap.gso by exact different. apply valid.
Qed.

Local Lemma memo_push_valid {Key} eligible (holds : positive -> Key -> Prop) slot J cache :
  holds slot J -> memo_valid holds cache -> memo_valid holds (memo_push eligible slot J cache).
Proof.
  intros proof valid. unfold memo_push. destruct (eligible J); [|exact valid].
  destruct cache as [recent previous [|left]]; destruct valid as [valid_recent valid_previous];
    unfold memo_valid; cbn; split; auto using memo_add_valid, memo_batch_empty_valid.
Qed.

Local Lemma memo_hit_sound {Key} eligible compare (holds : positive -> Key -> Prop) slot J cache :
  (forall K K', compare K K' = true -> K = K') ->
  memo_valid holds cache -> memo_hit eligible compare slot J cache = true -> holds slot J.
Proof.
  intro equal.
  assert (sound : forall checked, Forall (holds slot) checked ->
    memo_list_hit compare J checked = true -> holds slot J).
  { intros checked valid (K & listed & same)%memo_list_hit_exists.
    apply equal in same as ->.
    now apply Forall_forall with (x := K) in valid. }
  intros [recent previous]. unfold memo_hit.
  destruct (eligible J); [|discriminate].
  destruct (memo_list_hit compare J (lookup_bucket slot (recent_keys cache))) eqn:hit.
  - intros _. now apply (sound _ (recent slot)).
  - exact (sound _ (previous slot)).
Qed.

Local Definition judgment_memo_push := memo_push memoable.
Local Definition judgment_memo_hit := memo_hit memoable memo_judgment_eq.

Local Lemma judgment_memo_hit_sound holds slot J cache :
  memo_valid holds cache -> judgment_memo_hit slot J cache = true -> holds slot J.
Proof. apply memo_hit_sound, memo_judgment_eq_sound. Qed.

Local Lemma ordered_cache_hit_sound Σ state :
  ordered_cache_valid Σ state -> ordered_cache_hit state = true -> derivable Σ (fst state).
Proof.
  destruct state as [J [|k]], J;
    cbn [ordered_cache_valid ordered_cache_hit ordered_context fst];
    intros [_ cached] same; try discriminate.
  apply Nat.eqb_eq in same. now rewrite <- same, Nat.sub_diag in cached.
Qed.

Local Fixpoint check_siblings {X Cache : Type}
    (check : X -> Cache -> result_ * Cache) (xs : list X) (cache : Cache) : result_ * Cache :=
  match xs with
  | [] => (fine, cache)
  | x :: rest =>
      let '(verdict, cache) := check x cache in
      match verdict with
      | fine => check_siblings check rest cache
      | failure => (failure, cache)
      end
  end.

(* Only these row positions are guaranteed to keep the ambient context. *)
Local Definition same_ambient parent child :=
  match parent, child with
  | j_ty _ _, (j_ctx _ | j_ty _ _ | j_tm _ _ _)
  | j_args _ _ _, (j_ctx _ | j_tm _ _ _)
  | j_sub _ _ _, j_args _ _ _
  | j_tm _ (var _) _, j_ctx _
  | j_tm _ (coh _ _ _ | op _ _) _, j_sub _ _ _
  | j_tm _ (inv _ _ _ _ _ _ _ _ _ _ | arr _ _ _ _ _ _ _ _ | res _ _ _ _ _ _) _, (j_ty _ _ | j_tm _ _ _)
  | j_natural _ _ _ _, j_tm _ _ _ => true
  | _, _ => false
  end.

(* A row preserves the scope of a cached key only along child positions
   admitted by [same_ambient]. This condition is used with a valid schedule:
   every scheduled child comes from the row's premises. *)
Definition ambient_spec (row : judgment -> list judgment + result_) :=
  forall J ps K, row J = inl ps -> In K ps -> same_ambient J K = true ->
  ordered_context K = ordered_context J.

(* A scoped cache stores keys with an erased ambient context. Propagating
   it through a premise requires proving that its context is the same. *)
Local Definition set_ambient Γ J :=
  match J with
  | j_ctx _ => j_ctx Γ
  | j_ty _ A => j_ty Γ A
  | j_tm _ t A => j_tm Γ t A
  | j_args _ s Δ => j_args Γ s Δ
  | j_sub _ s Δ => j_sub Γ s Δ
  | j_side s => j_side s
  | j_natural _ P A D => j_natural Γ P A D
  end.

Local Lemma restore_ambient J :
  set_ambient (ordered_context J) (set_ambient [] J) = J.
Proof. now destruct J. Qed.

(* The global memo retains one bucket per context key. A local memo
   uses the single bucket at [xH] and is reset on ambient changes. *)
Local Definition global_memo_valid book Σ cache :=
  memo_valid (fun key J => exists Γ,
    nth_error book (context_position key) = Some Γ /\
    derivable Σ (set_ambient Γ J)) cache.

Local Lemma global_memo_valid_extends book next Σ cache :
  context_book_extends book next -> global_memo_valid book Σ cache -> global_memo_valid next Σ cache.
Proof.
  intros extends [recent previous]. split; intro key.
  all: eapply Forall_impl; [|first [exact (recent key) | exact (previous key)]].
  all: intros J (Γ & scope & proof); exists Γ; split;
    [now apply (context_book_lookup _ _ _ _ extends)|exact proof].
Qed.

Local Lemma global_memo_hit_sound book Σ codes J cache :
  nth_error book (context_code codes) = Some (ordered_context J) ->
  global_memo_valid book Σ cache ->
  judgment_memo_hit (context_key codes) (set_ambient [] J) cache = true -> derivable Σ J.
Proof.
  intros context valid hit.
  apply (judgment_memo_hit_sound _ _ _ _ valid) in hit as (Γ & scope & proof).
  fold (context_code codes) in scope. rewrite context in scope. injection scope as <-.
  now rewrite restore_ambient in proof.
Qed.

Record scoped_caches := ScopedCaches {
  global_cache : memo_cache judgment;
  local_cache : memo_cache judgment;
  index_cache : context_index
}.

Local Definition scoped_empty index := ScopedCaches memo_empty memo_empty index.

Local Definition scoped_push codes J (cache : scoped_caches) : scoped_caches :=
  let key := set_ambient [] J in
  ScopedCaches
    (judgment_memo_push (context_key codes) key (global_cache cache))
    (judgment_memo_push xH key (local_cache cache))
    (index_cache cache).

Local Definition scoped_valid book Σ Γ (cache : scoped_caches) :=
  context_index_valid book (index_cache cache) /\
  global_memo_valid book Σ (global_cache cache) /\
  memo_valid (fun _ J => derivable Σ (set_ambient Γ J)) (local_cache cache).

Local Lemma scoped_empty_valid book Σ Γ index :
  context_index_valid book index -> scoped_valid book Σ Γ (scoped_empty index).
Proof. intro valid. split; [exact valid|]. split; apply memo_empty_valid. Qed.

Local Lemma scoped_push_valid book Σ codes J cache :
  nth_error book (context_code codes) = Some (ordered_context J) ->
  derivable Σ J -> scoped_valid book Σ (ordered_context J) cache ->
  scoped_valid book Σ (ordered_context J) (scoped_push codes J cache).
Proof.
  intros indexed derived (contexts & global & local).
  split; [exact contexts|]. split; cbn [scoped_push global_cache local_cache]; apply memo_push_valid.
  - exists (ordered_context J). fold (context_code codes). rewrite restore_ambient. now split.
  - exact global.
  - now rewrite restore_ambient.
  - exact local.
Qed.

Inductive context_move :=
| keep_context
| drop_declaration
| extend_context
| unrelated_context.

Definition context_move_spec (Γ Δ : list ty) move : Prop :=
  match move with
  | keep_context => Δ = Γ
  | drop_declaration => exists A, Γ = A :: Δ
  | extend_context => exists prefix, Δ = prefix ++ Γ
  | unrelated_context => True
  end.

Local Definition context_moves_spec (row : judgment -> list judgment + result_) move :=
  forall J ps K, row J = inl ps -> In K ps ->
    context_move_spec (ordered_context J) (ordered_context K) (move J K).

Local Definition transfer_context move Δ codes index :=
  match move with
  | keep_context => (codes, index)
  | drop_declaration => (tl codes, index)
  | extend_context => intern_context_prefix (firstn (length Δ - length codes) Δ) codes index
  | unrelated_context => intern_context_prefix Δ [] index
  end.

Local Lemma transfer_context_valid book Γ Δ move codes index :
  context_move_spec Γ Δ move -> context_index_valid book index ->
  context_codes_valid book Γ codes ->
  let '(codes', index') := transfer_context move Δ codes index in
  exists book', context_book_extends book book' /\ context_index_valid book' index' /\
    context_codes_valid book' Δ codes'.
Proof.
  destruct move; cbn [context_move_spec transfer_context]; intros relation valid codes_valid.
  - subst Δ. exists book. split; [apply context_book_extends_refl|tauto].
  - destruct relation as (A & ->). exists book. split; [apply context_book_extends_refl|].
    split; [exact valid| now apply (context_codes_valid_tail book A)].
  - destruct relation as (prefix & ->).
    rewrite (context_codes_valid_length _ _ _ codes_valid), length_app, Nat.add_sub, firstn_app,
      firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    now apply intern_context_prefix_valid.
  - pose proof (intern_context_prefix_valid book index Δ [] [] valid I) as interned.
    now rewrite app_nil_r in interned.
Qed.

Local Definition check_scoped_child
    (check : ordered_state -> list positive -> scoped_caches -> result_ * scoped_caches)
    (move : judgment -> judgment -> context_move) parent codes child (cache : scoped_caches) : result_ * scoped_caches :=
  match move parent (fst child) with
  | keep_context => check child codes cache
  | next_context =>
      let '(child_codes, index) :=
        transfer_context next_context (ordered_context (fst child)) codes (index_cache cache) in
      let '(verdict, next) :=
        check child child_codes (ScopedCaches (global_cache cache) memo_empty index) in
      (verdict, ScopedCaches (global_cache next) (local_cache cache) (index_cache next))
  end.

Local Fixpoint check_scheduled_memo_at row (schedule : ordered_schedule) move (fuel : nat)
    (state : ordered_state) codes (cache : scoped_caches) : result_ * scoped_caches :=
  match fuel with
  | 0 => (out_of_fuel, cache)
  | S fuel =>
      let J := fst state in
      if ordered_cache_hit state then (fine, cache) else
      let key := set_ambient [] J in
      if judgment_memo_hit xH key (local_cache cache) then (fine, cache) else
      if judgment_memo_hit (context_key codes) key (global_cache cache) then
        (fine, ScopedCaches (global_cache cache) (judgment_memo_push xH key (local_cache cache)) (index_cache cache))
      else
      match row J with
      | inl ps =>
          let '(verdict, cache) :=
            check_siblings (check_scoped_child (check_scheduled_memo_at row schedule move fuel) move
              J codes) (schedule state ps) cache in
          match verdict with
          | fine => (fine, scoped_push codes J cache)
          | failure => (failure, cache)
          end
      | inr failure => (failure, cache)
      end
  end.

Definition check_scheduled_fast_at row schedule move fuel state :=
  let '(codes, index) := intern_context_prefix (ordered_context (fst state)) [] empty_context_index in
  fst (check_scheduled_memo_at row schedule move fuel state codes (scoped_empty index)).

(* Inference already computed the rule's type and premises together. *)
Local Definition check_scheduled_precomputed_at row schedule move fuel state ps :=
  let '(codes, index) := intern_context_prefix (ordered_context (fst state)) [] empty_context_index in
  let empty := scoped_empty index in
  (codes, match fuel with
  | 0 => (out_of_fuel, empty)
  | S fuel =>
      let '(verdict, cache) := check_siblings
        (check_scoped_child (check_scheduled_memo_at row schedule move fuel) move
          (fst state) codes) (schedule state ps) empty in
      match verdict with
      | fine => (fine, scoped_push codes (fst state) cache)
      | _ => (verdict, cache)
      end
  end).

Local Lemma memo_empty_miss {Key} eligible compare slot (J : Key) :
  memo_hit eligible compare slot J memo_empty = false.
Proof.
  unfold memo_hit. destruct (eligible J); [|reflexivity].
  unfold lookup_bucket. cbn [memo_empty recent_keys previous_keys].
  now rewrite PositiveMap.gempty.
Qed.

Local Lemma check_scheduled_precomputed_cache_eq row schedule move fuel state ps :
  ordered_cache_hit state = false -> row (fst state) = inl ps ->
  check_scheduled_precomputed_at row schedule move fuel state ps =
    let '(codes, index) := intern_context_prefix (ordered_context (fst state)) [] empty_context_index in
    (codes, check_scheduled_memo_at row schedule move fuel state codes (scoped_empty index)).
Proof.
  intros cached computed. unfold check_scheduled_precomputed_at.
  destruct intern_context_prefix. destruct fuel as [|fuel]; [reflexivity|].
  cbn [check_scheduled_memo_at scoped_empty local_cache global_cache fst snd].
  rewrite cached. unfold judgment_memo_hit.
  now rewrite !memo_empty_miss, computed.
Qed.

Local Lemma check_scheduled_precomputed_eq row schedule move fuel state ps :
  ordered_cache_hit state = false -> row (fst state) = inl ps ->
  fst (snd (check_scheduled_precomputed_at row schedule move fuel state ps)) =
    check_scheduled_fast_at row schedule move fuel state.
Proof.
  intros cached computed. rewrite check_scheduled_precomputed_cache_eq by assumption.
  unfold check_scheduled_fast_at. now destruct intern_context_prefix.
Qed.

Local Definition partial_verdict (P : Prop) verdict : Prop :=
  match verdict with
  | fine => P
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ P
  | rank_blocked _ _ => False
  | out_of_fuel => True
  end.

Local Lemma check_siblings_partial {X Cache : Type} (holds : X -> Prop)
    (valid : Cache -> Prop) check ps :
  (forall before P after, ps = before ++ P :: after -> Forall holds before ->
    forall cache, valid cache ->
    let '(verdict, next) := check P cache in
    partial_verdict (holds P) verdict /\ valid next) ->
  forall cache, valid cache ->
  let '(verdict, next) := check_siblings check ps cache in
  partial_verdict (Forall holds ps) verdict /\ valid next.
Proof.
  intro complete.
  assert (suffix : forall rest before, ps = before ++ rest -> Forall holds before ->
    forall cache, valid cache ->
    let '(verdict, next) := check_siblings check rest cache in
    partial_verdict (Forall holds rest) verdict /\ valid next).
  { induction rest as [|P rest IH]; intros before order passed cache cached; cbn [check_siblings].
    - split; [constructor|exact cached].
    - pose proof (complete before P rest order passed cache cached) as next.
      destruct (check P cache) as [first cache'].
      destruct next as [outcome cached'].
      destruct first; cbn [partial_verdict] in outcome |- *;
        try solve [split; [exact outcome|exact cached']];
        try solve [split; [intro accepted; exact (outcome (Forall_inv accepted))|exact cached']].
      assert (prefix : Forall holds (before ++ [P])).
      { apply Forall_app. split; [exact passed|now constructor]. }
      specialize (IH (before ++ [P])). rewrite <- app_assoc in IH. cbn [app] in IH.
      specialize (IH order prefix cache' cached').
      destruct (check_siblings check rest cache') as [rest_outcome cache''].
      destruct IH as [rest_correct cached''].
      destruct rest_outcome; cbn [partial_verdict] in rest_correct |- *; split; try exact cached'';
        try exact rest_correct;
        try solve [intro accepted; exact (rest_correct (Forall_inv_tail accepted))].
      now constructor. }
  exact (suffix ps [] eq_refl (Forall_nil _)).
Qed.

Local Definition cache_extending initial Σ Γ codes cache :=
  exists book, context_book_extends initial book /\
    context_codes_valid book Γ codes /\ scoped_valid book Σ Γ cache.

Local Lemma cache_extending_refl book Σ Γ codes cache :
  context_codes_valid book Γ codes -> scoped_valid book Σ Γ cache ->
  cache_extending book Σ Γ codes cache.
Proof. intros scope cache_ok. exists book. split; [apply context_book_extends_refl|tauto]. Qed.

Local Lemma check_scoped_child_valid Σ check move parent child codes memo initial :
  context_move_spec (ordered_context parent) (ordered_context (fst child)) (move parent (fst child)) ->
  (forall book child_codes child_cache,
    context_codes_valid book (ordered_context (fst child)) child_codes ->
    scoped_valid book Σ (ordered_context (fst child)) child_cache ->
    let '(verdict, next) := check child child_codes child_cache in
    partial_verdict (derivable Σ (fst child)) verdict /\
    cache_extending book Σ (ordered_context (fst child)) child_codes next) ->
  cache_extending initial Σ (ordered_context parent) codes memo ->
  let '(verdict, next) := check_scoped_child check move parent codes child memo in
  partial_verdict (derivable Σ (fst child)) verdict /\
  cache_extending initial Σ (ordered_context parent) codes next.
Proof.
  intros related recheck (book & origin & scope & indexed).
  unfold check_scoped_child.
  destruct (move parent (fst child)).
  1: {
    cbn [context_move_spec] in related.
    rewrite <- related in scope, indexed |- *.
    pose proof (recheck book codes memo scope indexed) as checked.
    destruct (check child codes memo) as [verdict next].
    destruct checked as [checked (book' & later & scope' & indexed')].
    split; [exact checked|]. exists book'. split;
      [exact (context_book_extends_trans _ _ _ origin later)|tauto].
  }
  all: destruct indexed as (valid_index & global & local).
  all: match goal with
  | |- context[transfer_context ?how ?delta ?marks ?index] =>
    pose proof (transfer_context_valid book _ delta how marks index related valid_index scope) as transfer;
    destruct (transfer_context how delta marks index) as [child_codes next_index]
  end.
  all: destruct transfer as (child_book & after_intern & child_index & child_scope).
  all: assert (child_cache : scoped_valid child_book Σ (ordered_context (fst child))
      (ScopedCaches (global_cache memo) memo_empty next_index)) by
    (split; [exact child_index|]; split;
      [now apply (global_memo_valid_extends _ _ _ _ after_intern)|apply memo_empty_valid]).
  all: pose proof (recheck child_book child_codes _ child_scope child_cache) as checked.
  all: destruct (check child child_codes (ScopedCaches (global_cache memo) memo_empty next_index))
    as [verdict next].
  all: destruct checked as [verdict_ok (book' & after_child & _ & index_ok & global_ok & _)].
  all: split; [exact verdict_ok|]; exists book'.
  all: assert (extends : context_book_extends book book') by
    exact (context_book_extends_trans _ _ _ after_intern after_child).
  all: split; [exact (context_book_extends_trans _ _ _ origin extends)|].
  all: split; [now apply (context_codes_valid_extends _ _ _ _ extends)|].
  all: exact (conj index_ok (conj global_ok local)).
Qed.

Local Theorem check_scheduled_memo_at_correct Σ row schedule move :
  (forall J, derivable Σ J <-> exists ps, row J = inl ps /\ Forall (derivable Σ) ps) ->
  (forall J failure, row J = inr failure ->
    match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end) ->
  ordered_schedule_valid Σ row schedule -> context_moves_spec row move ->
  forall fuel state code cache book, ordered_cache_valid Σ state ->
    context_codes_valid book (ordered_context (fst state)) code ->
    scoped_valid book Σ (ordered_context (fst state)) cache ->
    let '(verdict, next) := check_scheduled_memo_at row schedule move fuel state code cache in
    partial_verdict (derivable Σ (fst state)) verdict /\
    cache_extending book Σ (ordered_context (fst state)) code next.
Proof.
  intros row_spec row_fails schedule_spec moves fuel.
  induction fuel as [|fuel IH]; intros state codes cache book valid scope memorized;
    [split; [exact I|now apply cache_extending_refl]|].
  assert (entry : nth_error book (context_code codes) = Some (ordered_context (fst state))).
  { apply context_code_valid; [exact (Logic.proj1 (Logic.proj1 memorized))|exact scope]. }
  cbn [check_scheduled_memo_at].
  destruct (ordered_cache_hit state) eqn:cached.
  { split; [exact (ordered_cache_hit_sound Σ state valid cached)|now apply cache_extending_refl]. }
  destruct (judgment_memo_hit xH (set_ambient [] (fst state)) (local_cache cache)) eqn:scoped.
  { split; [|now apply cache_extending_refl].
    apply (judgment_memo_hit_sound _ _ _ _ (Logic.proj2 (Logic.proj2 memorized))) in scoped.
    now rewrite restore_ambient in scoped. }
  destruct (judgment_memo_hit (context_key codes) (set_ambient [] (fst state)) (global_cache cache)) eqn:hit.
  { destruct memorized as (index & global & local).
    apply (global_memo_hit_sound _ _ _ _ _ entry global) in hit.
    split; [exact hit|]. apply cache_extending_refl; [exact scope|].
    split; [exact index|]. split; [exact global|].
    apply memo_push_valid; [now rewrite restore_ambient|exact local]. }
  pose proof (row_spec (fst state)) as derives.
  destruct (row (fst state)) as [ps|failure] eqn:computed.
  - set (states := schedule state ps).
    assert (equivalent : derivable Σ (fst state) <-> Forall (fun st => derivable Σ (fst st)) states).
    { transitivity (Forall (derivable Σ) ps).
      - rewrite derives. split; [intros (qs & [= <-] & premises); exact premises|now exists ps].
      - pose proof (scheduled_subjects _ _ _ schedule_spec _ _ computed) as subjects.
        fold states in subjects. rewrite <- subjects at 1. apply Forall_map. }
    assert (children : forall before child after, states = before ++ child :: after ->
      Forall (fun st => derivable Σ (fst st)) before ->
      forall memo, cache_extending book Σ (ordered_context (fst state)) codes memo ->
      let '(verdict, next) := check_scoped_child (check_scheduled_memo_at row schedule move fuel)
          move (fst state) codes child memo in
      partial_verdict (derivable Σ (fst child)) verdict /\
      cache_extending book Σ (ordered_context (fst state)) codes next).
    { intros before child after order passed memo valid_memo.
      assert (valid_child : ordered_cache_valid Σ child).
      { apply (scheduled_cache _ _ _ schedule_spec child state valid).
        split; [exact cached|]. now exists ps, before, after. }
      assert (listed : In (fst child) ps).
      { rewrite <- (scheduled_subjects _ _ _ schedule_spec _ _ computed).
        apply in_map. fold states. rewrite order. apply in_or_app. now right; left. }
      apply check_scoped_child_valid.
      - exact (moves _ _ _ computed listed).
      - intros. now apply IH.
      - exact valid_memo. }
    set (check := check_scoped_child (check_scheduled_memo_at row schedule move fuel)
      move (fst state) codes).
    assert (starting : cache_extending book Σ (ordered_context (fst state)) codes cache)
      by now apply cache_extending_refl.
    pose proof (@check_siblings_partial ordered_state scoped_caches
      (fun st => derivable Σ (fst st)) (cache_extending book Σ (ordered_context (fst state)) codes)
      check states children cache starting) as outcome.
    change (let '(verdict, next) :=
      let '(first, known) := @check_siblings ordered_state scoped_caches check states cache in
      match first with
      | fine => (fine, scoped_push codes (fst state) known)
      | _ => (first, known)
      end in
      partial_verdict (derivable Σ (fst state)) verdict /\
      cache_extending book Σ (ordered_context (fst state)) codes next).
    destruct (@check_siblings ordered_state scoped_caches check states cache) as [verdict next].
    destruct outcome as [outcome valid_next].
    destruct verdict; cbn [partial_verdict] in outcome |- *; intuition.
    destruct valid_next as (next_book & extends & next_scope & next_valid).
    exists next_book. split; [exact extends|]. split; [exact next_scope|].
    apply scoped_push_valid; try assumption.
    now apply (context_book_lookup _ _ _ _ extends).
  - assert (underivable : ~ derivable Σ (fst state)).
    { rewrite derives. intros (ps & impossible & _). discriminate. }
    pose proof (row_fails _ _ computed) as fits.
    assert (same_cache : cache_extending book Σ (ordered_context (fst state)) codes cache)
      by now apply cache_extending_refl.
    destruct failure; cbn [partial_verdict] in *; intuition.
Qed.

Theorem check_scheduled_fast_at_correct Σ row schedule move :
  (forall J, derivable Σ J <-> exists ps, row J = inl ps /\ Forall (derivable Σ) ps) ->
  (forall J failure, row J = inr failure ->
    match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end) ->
  ordered_schedule_valid Σ row schedule -> context_moves_spec row move ->
  forall fuel state, ordered_cache_valid Σ state ->
    partial_verdict (derivable Σ (fst state)) (check_scheduled_fast_at row schedule move fuel state).
Proof.
  intros row_spec row_fails schedule_spec moves fuel state valid.
  unfold check_scheduled_fast_at.
  pose proof (intern_context_prefix_valid [[]] empty_context_index (ordered_context (fst state))
    [] [] empty_context_index_valid I) as initialized.
  rewrite app_nil_r in initialized.
  destruct intern_context_prefix as [codes index].
  destruct initialized as (book & _ & indexed & scope).
  pose proof (scoped_empty_valid book Σ (ordered_context (fst state)) index indexed) as empty.
  pose proof (check_scheduled_memo_at_correct Σ row schedule move row_spec row_fails schedule_spec moves
    fuel state codes (scoped_empty index) book valid scope empty) as outcome.
  now destruct (check_scheduled_memo_at _ _ _ _ _ _ _) as [verdict next].
Qed.

Local Lemma arguments_same_ambient Γ args Δ ps K :
  subst_ok Γ args Δ = Some ps -> In K ps -> ordered_context K = Γ.
Proof.
  revert Δ ps. induction args as [|t args IH]; intros [|A Δ] ps computed listed;
    cbn [subst_ok] in computed; try discriminate.
  - injection computed as <-. destruct listed as [<-|[]]. reflexivity.
  - destruct (subst_ok Γ args Δ) as [tail|] eqn:earlier; [|discriminate].
    injection computed as <-. destruct listed as [<-|listed]; [reflexivity|].
    now apply (IH Δ tail).
Qed.

Local Lemma natural_data_same_ambient Γ D K :
  In K (natural_data_ok Γ D) -> ordered_context K = Γ.
Proof.
  unfold natural_data_ok. intros [listed|listed]%in_app_or.
  - unfold families_ok in listed. apply in_flat_map in listed as (f & _ & listed).
    apply in_map_iff in listed as (i & <- & _). reflexivity.
  - destruct D as [|sources d F G]; [contradiction|].
    apply in_app_or in listed as [listed|listed].
    + apply in_map_iff in listed as (S & <- & _). reflexivity.
    + destruct listed as [<-|[<-|[]]]; reflexivity.
Qed.

Local Lemma ordered_row_ambient Σ first_last_b any_b displayed_b :
  ambient_spec (ordered_row Σ first_last_b any_b displayed_b).
Proof.
  intros [Γ|Γ A|Γ t A|Γ args Δ|Γ args Δ|guard|Γ P C D] ps K computed listed same;
    try solve [destruct K; discriminate same].
  - destruct A; injection computed as <-.
    + destruct listed as [<-|[]]. reflexivity.
    + destruct listed as [<-|[<-|listed]]; try reflexivity.
      apply in_map_iff in listed as (X & <- & _). reflexivity.
    + destruct listed as [<-|[<-|[<-|[<-|[]]]]]; try reflexivity; discriminate.
  - apply ordered_term_row_computed in computed.
    pose proof (fun basic => basic_term_row_contexts Σ Γ t A ps basic computed) as basic_rows.
    destruct t as [i|Θ C args|h args|M C p args|M C p|b g B x y t s s' l r
      |P i|P args i|Xs Ys X bs p q r i|lf X C Ws t i];
      try solve [destruct K; discriminate same].
    all: try solve [
      specialize (basic_rows I);
      apply Forall_forall with (x := K) in basic_rows; [|exact listed];
      destruct K; cbn [same_ambient] in same; try discriminate same; exact basic_rows].
    apply term_row_premises_eq in computed. subst ps.
    destruct listed as [<-|[<-|[<-|[]]]]; try reflexivity; discriminate.
  - cbn [ordered_row checker_row] in computed.
    destruct (subst_ok Γ args Δ) as [qs|] eqn:flattened; [|discriminate].
    injection computed as <-. now apply (arguments_same_ambient Γ args Δ qs K).
  - injection computed as <-. destruct listed as [<-|[<-|[]]]; try reflexivity; discriminate.
  - unfold ordered_row, checker_row, ordered_natural_premises in computed.
    destruct (displayed_b P C D); [|discriminate]. injection computed as <-.
    now apply natural_data_same_ambient in listed.
Qed.

(* Build the declarations and the premises for a signature together.
   Each entry can then reuse the context already built for its tail. *)
Local Fixpoint signature_context_and_premises Γ es : list ty * list judgment :=
  match es with
  | [] => ([], [])
  | e :: rest =>
      let '(Δ, ps) := signature_context_and_premises Γ rest in
      let ambient := Δ ++ Γ in
      (prepared_declaration_parts rest e ++ Δ,
       families_ok ambient (entry_families e) ++ inverse_ok ambient rest e ++ ps)
  end.

Local Lemma signature_context_and_premises_eq Γ es :
  signature_context_and_premises Γ es = (sg_ctx es, entry_premises Γ es).
Proof.
  induction es as [|e rest IH]; [reflexivity|].
  cbn [signature_context_and_premises]. now rewrite IH, prepared_declaration_parts_exact.
Qed.

Local Definition shared_rule_tm Σ Γ t : option (list judgment * ty) :=
  match t with
  | coh Θ A args =>
      Some ([j_ty Θ A; j_side (s_coherent Θ A); j_sub Γ args Θ], shared_sub_ty args A)
  | op h args =>
      option_map (fun '(Δ, A) => ([j_sub Γ args Δ], shared_sub_ty args A)) (shared_symbol Σ h)
  | gen P i =>
      if i <? sg_size P then
        let '(Δ, ps) := signature_context_and_premises Γ (entries P) in
        Some (j_side (s_signature P) :: j_ctx (Δ ++ Γ) :: ps,
          shared_sub_generators P (rev (seq 0 i)) (nth (sg_size P - 1 - i) Δ star))
      else None
  | lft P args i =>
      if i <? sg_mor P then
        let '(Δ, ps) := signature_context_and_premises Γ (entries P) in
        Some (j_side (s_signature P) :: j_ctx (Δ ++ Γ) :: ps ++ [j_args Γ args Δ],
          compute_lift_type P args i)
      else None
  | con M C p e =>
      match compute_contraction Γ (motive_tel M) with
      | Some K =>
          Some (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C;
            j_tm Γ p (shared_sub_ty (point_ K) C); j_args Γ e (telescope K)], shared_sub_ty e C)
      | None => None
      end
  | conb M C p =>
      match compute_contraction Γ (motive_tel M) with
      | Some K =>
          let A := shared_sub_ty (point_ K) C in
          Some (premises K ++ [j_ty (telescope K ++ Γ) C; motive_condition Γ K M C; j_tm Γ p A],
            eqT A (con M C p (point_ K)) p)
      | None => None
      end
  | _ => rule_tm Σ Γ t
  end.

Local Lemma shared_rule_tm_eq Σ Γ t : shared_rule_tm Σ Γ t = rule_tm Σ Γ t.
Proof.
  destruct t as [n|Θ A args|h args|M C p e|M C p|b g B x y t s s' l r
    |P i|P args i|Xs Ys X bs p q r i|lf X C Ws t i];
    try reflexivity; cbn [shared_rule_tm rule_tm].
  - now rewrite shared_sub_ty_eq.
  - rewrite shared_symbol_exact. destruct (symbol Σ h) as [[Δ B]|]; cbn [option_map]; [now rewrite shared_sub_ty_eq|reflexivity].
  - rewrite compute_contraction_eq. destruct (contracts_to Γ (motive_tel M));
      [now rewrite !shared_sub_ty_eq|reflexivity].
  - rewrite compute_contraction_eq. destruct (contracts_to Γ (motive_tel M));
      [now rewrite !shared_sub_ty_eq|reflexivity].
  - destruct (i <? sg_size P); [now rewrite signature_context_and_premises_eq, shared_sub_generators_eq|reflexivity].
  - destruct (i <? sg_mor P); [rewrite signature_context_and_premises_eq|reflexivity].
    rewrite compute_lift_type_eq. unfold LiftRenaming.lift_result_type. now destruct (dir_of P).
Qed.

Local Definition shared_ordered_row Σ first_last_b any_b displayed_b J :=
  match J with
  | j_tm Γ t A =>
      match shared_rule_tm Σ Γ t with
      | Some (ps, B) => if eqty A B then inl ps else inr (other_type t B A)
      | None => inr (no_rule J)
      end
  | j_args Γ s Δ =>
      match shared_subst_ok Γ s Δ with
      | Some ps => inl ps
      | None => inr (no_rule J)
      end
  | _ => ordered_row Σ first_last_b any_b displayed_b J
  end.

Local Lemma shared_ordered_row_eq Σ first_last_b any_b displayed_b J :
  shared_ordered_row Σ first_last_b any_b displayed_b J =
    ordered_row Σ first_last_b any_b displayed_b J.
Proof.
  destruct J; try reflexivity.
  - cbn [shared_ordered_row]. now rewrite shared_rule_tm_eq.
  - cbn [shared_ordered_row ordered_row checker_row]. now rewrite shared_subst_ok_eq.
Qed.

(** Check the earlier declarations of a context first. The type of the
    newest declaration can then inherit the whole earlier context. *)
Local Definition context_first_row (row : judgment -> list judgment + result_) J :=
  match J with
  | j_ctx (A :: Γ) => inl [j_ctx Γ; j_ty Γ A]
  | _ => row J
  end.

Local Definition concrete_row Σ first_last_b any_b displayed_b :=
  context_first_row (shared_ordered_row Σ first_last_b any_b displayed_b).

Local Lemma concrete_row_eq Σ first_last_b any_b displayed_b J :
  concrete_row Σ first_last_b any_b displayed_b J =
  context_first_row (ordered_row Σ first_last_b any_b displayed_b) J.
Proof.
  destruct J as [[|A Γ]| | | | | |]; cbn [concrete_row context_first_row];
    (reflexivity || apply shared_ordered_row_eq).
Qed.

Local Definition context_first_schedule : ordered_schedule :=
  fun state ps =>
    match state, ps with
    | (j_ctx (_ :: Γ), k), [P; Q] => [(P, k); (Q, length Γ)]
    | _, _ => concrete_ordered_schedule state ps
    end.

Local Lemma context_first_derivation Σ first_last_b any_b displayed_b
    (first_last_spec : forall P, first_last_b P = true <-> first_or_last P)
    (any_spec : forall P, any_b P = true <-> any_signature P)
    (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D) J :
  derivable Σ J <->
  exists ps, concrete_row Σ first_last_b any_b displayed_b J = inl ps /\
    Forall (derivable Σ) ps.
Proof.
  rewrite concrete_row_eq.
  rewrite (ordered_row_derivation Σ first_last_b any_b displayed_b
    first_last_spec any_spec displayed_spec).
  destruct J as [[|A Γ]| | | | | |]; try reflexivity.
  cbn [context_first_row ordered_row checker_row].
  split; intros (ps & [= <-] & proved).
  - eexists; split; [reflexivity|].
    constructor; [eapply type_context; exact (Forall_inv proved)|exact proved].
  - eexists; split; [reflexivity|exact (Forall_inv_tail proved)].
Qed.

Local Lemma context_first_row_fails Σ first_last_b any_b displayed_b J failure :
  concrete_row Σ first_last_b any_b displayed_b J = inr failure ->
  match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end.
Proof.
  rewrite concrete_row_eq.
  destruct J as [[|A Γ]| | | | | |]; intros failed; try discriminate;
    now apply (ordered_row_fails Σ first_last_b any_b displayed_b _ _ failed).
Qed.

Local Lemma context_first_ambient Σ first_last_b any_b displayed_b :
  ambient_spec (concrete_row Σ first_last_b any_b displayed_b).
Proof.
  intros J ps K computed listed same.
  rewrite concrete_row_eq in computed.
  destruct J as [[|A Γ]| | | | | |];
    try exact (ordered_row_ambient Σ first_last_b any_b displayed_b _ _ _ computed listed same).
  now destruct K.
Qed.

Local Lemma context_first_tail Σ A Γ k :
  ordered_cache_valid Σ (j_ctx (A :: Γ), k) ->
  ordered_cache_hit (j_ctx (A :: Γ), k) = false ->
  ordered_cache_valid Σ (j_ctx Γ, k).
Proof.
  destruct k as [|k]; [intros; apply ordered_cache_empty|].
  cbn [ordered_cache_valid ordered_cache_hit ordered_context length].
  intros [bound formation] different%Nat.eqb_neq.
  assert (tail_bound : S k <= length Γ) by lia.
  split; [exact tail_bound|].
  replace (S (length Γ) - S k) with (S (length Γ - S k)) in formation by lia.
  exact formation.
Qed.

Local Lemma context_first_schedule_valid Σ first_last_b any_b displayed_b :
  definitions_ok Σ ->
  ordered_schedule_valid Σ
    (concrete_row Σ first_last_b any_b displayed_b)
    context_first_schedule.
Proof.
  intro checked.
  pose proof (concrete_ordered_schedule_valid Σ first_last_b any_b displayed_b checked)
    as ordinary.
  constructor.
  - intros [J k] ps computed.
    rewrite concrete_row_eq in computed.
    destruct J as [[|A Γ]| | | | | |];
      try solve [exact (scheduled_subjects _ _ _ ordinary _ _ computed)].
    injection computed as <-. reflexivity.
  - intros child [J k] parent_valid
      (miss & ps & before & after & computed & order & passed).
    rewrite concrete_row_eq in computed.
    assert (ordinary_case :
      ordered_row Σ first_last_b any_b displayed_b J = inl ps ->
      concrete_ordered_schedule (J, k) ps = before ++ child :: after ->
      ordered_cache_valid Σ child).
    { intros ordinary_computed ordinary_order.
      apply (scheduled_cache _ _ _ ordinary child (J, k) parent_valid).
      split; [exact miss|]. now exists ps, before, after. }
    destruct J as [[|A Γ]| | | | | |]; try solve [now apply ordinary_case].
    injection computed as <-.
    change ([(j_ctx Γ, k); (j_ty Γ A, length Γ)] = before ++ child :: after) in order.
    destruct before as [|P [|Q rest]].
    + injection order as <- _. now apply context_first_tail with (A := A).
    + injection order as <- <- _. cbn [ordered_cache_valid ordered_context].
      rewrite Nat.sub_diag. split; [lia|exact (Forall_inv passed)].
    + destruct rest; discriminate.
Qed.


(* An ordinary rule keeps its environment on the proven same-ambient edges.
   The context row follows the existing tail code. Generator, lift and contraction rows form context
   extensions of the source environment. *)
Local Definition concrete_context_move J K :=
  if same_ambient J K then keep_context else
  match J, K with
  | j_ctx (_ :: _), _ => drop_declaration
  | j_tm _ (gen _ _ | lft _ _ _ | con _ _ _ _ | conb _ _ _) _, j_side _ => unrelated_context
  | j_tm _ (gen _ _ | lft _ _ _ | con _ _ _ _ | conb _ _ _) _, _ => extend_context
  | _, _ => unrelated_context
  end.

Local Lemma term_context_extension Γ K :
  over_ambient Γ K ->
  context_move_spec Γ (ordered_context K)
    (match K with j_side _ => unrelated_context | _ => extend_context end).
Proof. now destruct K. Qed.

Local Lemma contraction_motive_over_ambient Γ M K C :
  contracts_to Γ (motive_tel M) = Some K ->
  over_ambient Γ (motive_condition Γ K M C).
Proof.
  intro contracted.
  pose proof (motive_condition_frame Γ M K C contracted) as frame.
  destruct (motive_condition Γ K M C); cbn [over_ambient];
    try exact I; now exists (telescope K).
Qed.

Local Lemma contraction_row_over_ambient Σ Γ M C p args ps A :
  rule_tm Σ Γ (con M C p args) = Some (ps, A) ->
  Forall (over_ambient Γ) ps.
Proof.
  cbn [rule_tm]. destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted;
    [|discriminate].
  intros <-%term_row_premises_eq. apply Forall_app. split.
  - exact (contraction_prefix_over_ambient _ _ _ contracted).
  - constructor; [now exists (telescope K)|].
    constructor; [now apply contraction_motive_over_ambient|].
    constructor; [now exists []|].
    constructor; [now exists []|constructor].
Qed.

Local Lemma contraction_beta_row_over_ambient Σ Γ M C p ps A :
  rule_tm Σ Γ (conb M C p) = Some (ps, A) ->
  Forall (over_ambient Γ) ps.
Proof.
  cbn [rule_tm]. destruct (contracts_to Γ (motive_tel M)) as [K|] eqn:contracted;
    [|discriminate].
  intros <-%term_row_premises_eq. apply Forall_app. split.
  - exact (contraction_prefix_over_ambient _ _ _ contracted).
  - constructor; [now exists (telescope K)|].
    constructor; [now apply contraction_motive_over_ambient|].
    constructor; [now exists []|constructor].
Qed.

Local Lemma concrete_context_move_valid Σ first_last_b any_b displayed_b :
  context_moves_spec (concrete_row Σ first_last_b any_b displayed_b)
    concrete_context_move.
Proof.
  intros J ps K computed listed.
  unfold concrete_context_move. destruct (same_ambient J K) eqn:same.
  { exact (context_first_ambient Σ first_last_b any_b displayed_b _ _ _ computed listed same). }
  rewrite concrete_row_eq in computed.
  destruct J as [[|A Γ]|Γ A|Γ t A|Γ args Δ|Γ args Δ|guard|Γ P C D];
    try (destruct K; exact I).
  - injection computed as <-. destruct listed as [<-|[<-|[]]]; now exists A.
  - pose proof (ordered_term_row_computed Σ first_last_b any_b displayed_b Γ t A ps computed) as rule; clear computed.
    destruct t; try (destruct K; exact I).
    all: apply term_context_extension.
    + pose proof (contraction_row_over_ambient _ _ _ _ _ _ _ _ rule) as ambient.
      now apply (Logic.proj1 (Forall_forall _ _) ambient).
    + pose proof (contraction_beta_row_over_ambient _ _ _ _ _ _ _ rule) as ambient.
      now apply (Logic.proj1 (Forall_forall _ _) ambient).
    + pose proof (generator_row_over_ambient _ _ _ _ _ _ rule) as ambient.
      now apply (Logic.proj1 (Forall_forall _ _) ambient).
    + pose proof (lift_row_over_ambient _ _ _ _ _ _ _ rule) as ambient.
      now apply (Logic.proj1 (Forall_forall _ _) ambient).
Qed.

Section ConcreteFastPath.

Context (Σ : list opaque) (first_last_b any_b : sg -> bool).
Context (displayed_b : sg -> ty -> natural_data -> bool).
Local Abbreviation row := (concrete_row Σ first_last_b any_b displayed_b).
Local Abbreviation slow := (check_ordered Σ first_last_b any_b displayed_b).

Local Definition check_ordered_row_stage fuel J :=
  check_scheduled_fast_at row context_first_schedule concrete_context_move fuel (J, 0).

(* Reflexivity can use the checked endpoint and gap in place of checking the
   expanded generic coherence. Preserve the ordinary diagnostic on failure. *)
Local Definition reflexivity_stage_b fuel J :=
  match fuel, J with
  | S _, j_tm Γ (coh _ (cell Eq _ _ (var i) (var j)) _ as t) (cell Eq g B x y) =>
      if i =? j then
        if eqtm x y then
          if eqtm t (refl_at g B x) then
            if side_b_at 0 (s_gap Eq g B) then
              match check_ordered_row_stage fuel (j_tm Γ x B) with fine => true | _ => false end
            else false
          else false
        else false
      else false
  | _, _ => false
  end.

Definition check_ordered_stage fuel J :=
  if reflexivity_stage_b fuel J then fine else check_ordered_row_stage fuel J.

Definition check_ordered_precomputed_stage fuel Γ t A ps :=
  if reflexivity_stage_b fuel (j_tm Γ t A) then fine
  else fst (snd (check_scheduled_precomputed_at row context_first_schedule concrete_context_move
    fuel (j_tm Γ t A, 0) ps)).

Lemma check_ordered_precomputed_stage_eq fuel Γ t A ps :
  row (j_tm Γ t A) = inl ps ->
  check_ordered_precomputed_stage fuel Γ t A ps = check_ordered_stage fuel (j_tm Γ t A).
Proof.
  intro computed.
  unfold check_ordered_precomputed_stage, check_ordered_stage, check_ordered_row_stage.
  destruct reflexivity_stage_b; [reflexivity|].
  now apply check_scheduled_precomputed_eq.
Qed.

Definition check_ordered_with_fast_depth (fuel : nat) (J : judgment) : result_ :=
  match check_ordered_stage fuel J with
  | out_of_fuel => slow J
  | definitive => definitive
  end.

Definition ordered_fast_depth := 4096.
Definition check_ordered_fast := check_ordered_with_fast_depth ordered_fast_depth.

Local Definition prepare_ordered_inference Γ t :=
  option_map (fun '(ps, A) =>
    (A, check_ordered_precomputed_stage ordered_fast_depth Γ t A ps)) (shared_rule_tm Σ Γ t).

Local Definition infer_ordered_unseeded (Γ : list ty) (t : tm) : ty + result_ :=
  match prepare_ordered_inference Γ t with
  | None => inr (no_rule (j_tm Γ t star))
  | Some (A, checked) =>
      match checked with
      | fine => inl A
      | failure => inr failure
      end
  end.

Local Lemma infer_ordered_unseeded_eq Γ t :
  infer_ordered_unseeded Γ t =
    match rule_tm Σ Γ t with
    | None => inr (no_rule (j_tm Γ t star))
    | Some (_, A) =>
      match check_ordered_stage ordered_fast_depth (j_tm Γ t A) with
      | fine => inl A
      | failure => inr failure
      end
    end.
Proof.
  unfold infer_ordered_unseeded, prepare_ordered_inference.
  rewrite shared_rule_tm_eq. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed; [|reflexivity].
  cbn [option_map]. rewrite check_ordered_precomputed_stage_eq; [now destruct check_ordered_stage|].
  cbn [fst]. rewrite concrete_row_eq.
  unfold context_first_row, ordered_row, checker_row. rewrite computed.
  now rewrite (Logic.proj2 (eqty_eq A A) eq_refl).
Qed.

(* A registered declaration supplies context formation when its arity
   equals the actual ambient context. The scheduled checker still verifies
   the supplied arguments before returning the instantiated result. *)
Local Definition check_registered_arguments Γ args :=
  if leqb eqtm args (ids (length Γ)) then fine
  else check_scheduled_fast_at row context_first_schedule concrete_context_move ordered_fast_depth
    (j_args Γ args Γ, length Γ).

Local Definition infer_registered_application Γ t :=
  match t with
  | op h args =>
      match shared_symbol Σ h with
      | Some (D, A) =>
          if ctx_eqb Γ D then
            match check_registered_arguments D args with
            | fine => Some (shared_sub_ty args A)
            | _ => None
            end
          else None
      | None => None
      end
  | _ => None
  end.

Definition infer_ordered_stage Γ t :=
  match infer_registered_application Γ t with
  | Some A => inl A
  | None => infer_ordered_unseeded Γ t
  end.

Definition infer_ordered_fast (Γ : list ty) (t : tm) : ty + result_ :=
  match infer_ordered_stage Γ t with
  | inr out_of_fuel => infer_ordered Σ first_last_b any_b displayed_b Γ t
  | definitive => definitive
  end.

Local Lemma infer_ordered_fast_eq Γ t :
  infer_registered_application Γ t = None ->
  infer_ordered_fast Γ t =
    match rule_tm Σ Γ t with
    | None => inr (no_rule (j_tm Γ t star))
    | Some (_, A) =>
      match check_ordered_fast (j_tm Γ t A) with
      | fine => inl A
      | failure => inr failure
      end
    end.
Proof.
  intro failed. unfold infer_ordered_fast, infer_ordered_stage, infer_ordered, check_ordered_fast, check_ordered_with_fast_depth.
  rewrite failed, infer_ordered_unseeded_eq. destruct (rule_tm Σ Γ t) as [[ps A]|]; [|reflexivity].
  now destruct check_ordered_stage.
Qed.


Context (first_last_spec : forall P, first_last_b P = true <-> first_or_last P).
Context (any_spec : forall P, any_b P = true <-> any_signature P).
Context (displayed_spec : forall P C D, displayed_b P C D = true <-> displayed_natural P C D).
Context (checked : definitions_ok Σ).


Local Lemma check_ordered_row_stage_correct fuel J :
  partial_verdict (derivable Σ J) (check_ordered_row_stage fuel J).
Proof.
  apply (check_scheduled_fast_at_correct Σ row context_first_schedule concrete_context_move
    (context_first_derivation Σ first_last_b any_b displayed_b first_last_spec any_spec displayed_spec)
    (context_first_row_fails Σ first_last_b any_b displayed_b)
    (context_first_schedule_valid Σ first_last_b any_b displayed_b checked)
    (concrete_context_move_valid Σ first_last_b any_b displayed_b)
    fuel (J, 0) (ordered_cache_empty Σ J)).
Qed.

Local Lemma reflexivity_stage_sound fuel J :
  reflexivity_stage_b fuel J = true -> derivable Σ J.
Proof.
  destruct fuel; [discriminate|].
  destruct J as [| |Γ t A| | | |]; try discriminate.
  destruct t as [|Δ C args| | | | | | | | ]; try discriminate.
  destruct C as [| |k' g' C u v]; try discriminate. destruct k'; try discriminate.
  destruct u as [i| | | | | | | | | ], v as [j| | | | | | | | | ]; try discriminate.
  destruct A as [| |k g B x y]; try discriminate. destruct k; try discriminate.
  cbn [reflexivity_stage_b].
  destruct (i =? j); [|discriminate].
  destruct (eqtm x y) eqn:same; [|discriminate].
  destruct (eqtm (coh Δ (cell Eq g' C (var i) (var j)) args) (refl_at g B x))
    eqn:reflexive; [|discriminate].
  destruct (side_b_at 0 (s_gap Eq g B)) eqn:gap; [|discriminate].
  pose proof (check_ordered_row_stage_correct (S fuel) (j_tm Γ x B)) as typed.
  destruct (check_ordered_row_stage (S fuel) (j_tm Γ x B)); try discriminate.
  intros _. cbn [partial_verdict] in typed.
  apply eqtm_eq in same, reflexive. subst y. rewrite reflexive.
  apply (refl_at_typed Σ Γ g B x x), reflexivity_cell_formation.
  - exact (Logic.proj2 (term_presupposition Σ Γ x B checked typed)).
  - exact typed.
  - exact typed.
  - exact (side_b_at_sound _ _ gap).
Qed.

Theorem check_ordered_with_fast_depth_correct fuel J :
  match check_ordered_with_fast_depth fuel J with
  | fine => derivable Σ J
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ derivable Σ J
  | rank_blocked _ _ | out_of_fuel => False
  end.
Proof.
  unfold check_ordered_with_fast_depth, check_ordered_stage.
  destruct (reflexivity_stage_b fuel J) eqn:reflexive; [exact (reflexivity_stage_sound fuel J reflexive)|].
  pose proof (check_ordered_row_stage_correct fuel J) as fast.
  destruct (check_ordered_row_stage fuel J); cbn [partial_verdict] in fast; try exact fast.
  exact (check_ordered_correct Σ first_last_b any_b displayed_b first_last_spec any_spec displayed_spec checked J).
Qed.

Theorem check_ordered_fast_correct J :
  match check_ordered_fast J with
  | fine => derivable Σ J
  | no_rule _ | other_type _ _ _ | side_fails _ => ~ derivable Σ J
  | rank_blocked _ _ | out_of_fuel => False
  end.
Proof.
  apply check_ordered_with_fast_depth_correct.
Qed.

Local Lemma registered_arity_formed h D A :
  symbol Σ h = Some (D, A) -> derivable Σ (j_ctx D).
Proof.
  rewrite symbol_check_equation.
  destruct (h <? symbol_count) eqn:builtin.
  - intro declaration. injection declaration as shape.
    pose proof (Logic.proj1 (kernel_symbols_formation Σ checked h
      (Logic.proj1 (Nat.ltb_lt _ _) builtin))) as formed.
    rewrite shape in formed. exact (Logic.proj1 formed).
  - destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:found; [|discriminate].
    cbn [option_map]. intro declaration. injection declaration as <- <-.
    eapply type_context. exact (Logic.proj2 (opaque_declaration_in_registry Σ _ o checked found)).
Qed.

Local Lemma check_registered_arguments_sound Γ args :
  derivable Σ (j_ctx Γ) ->
  check_registered_arguments Γ args = fine ->
  derivable Σ (j_args Γ args Γ).
Proof.
  intros context. unfold check_registered_arguments.
  destruct (leqb eqtm args (ids (length Γ))) eqn:identity.
  - intros _. apply (Logic.proj1 (leqb_eq _ eqtm_eq _ _)) in identity as ->.
    apply (Logic.proj2 (Logic.proj1 (substitution_iff _ _ _ _)
      (typed_substitution_identity Σ checked Γ context))).
  - intro computed.
    assert (valid : ordered_cache_valid Σ (j_args Γ args Γ, length Γ)).
    { unfold ordered_cache_valid. cbn [fst snd ordered_context].
      rewrite Nat.sub_diag. split; [apply Nat.le_refl|exact context]. }
    pose proof (check_scheduled_fast_at_correct Σ row context_first_schedule concrete_context_move
      (context_first_derivation Σ first_last_b any_b displayed_b first_last_spec any_spec displayed_spec)
      (context_first_row_fails Σ first_last_b any_b displayed_b)
      (context_first_schedule_valid Σ first_last_b any_b displayed_b checked)
      (concrete_context_move_valid Σ first_last_b any_b displayed_b)
      ordered_fast_depth (j_args Γ args Γ, length Γ) valid) as arguments.
    now rewrite computed in arguments.
Qed.

Local Lemma infer_registered_application_sound Γ t B :
  infer_registered_application Γ t = Some B -> derivable Σ (j_tm Γ t B).
Proof.
  destruct t as [| |h args| | | | | | |]; try discriminate.
  unfold infer_registered_application.
  destruct (shared_symbol Σ h) as [[D A]|] eqn:declared; [|discriminate].
  destruct (ctx_eqb Γ D) eqn:ambient; [|discriminate].
  destruct (check_registered_arguments D args) eqn:computed; try discriminate.
  intros [= <-]. apply (Logic.proj1 (leqb_eq _ eqty_eq _ _)) in ambient. subst D.
  rewrite shared_symbol_exact in declared.
  pose proof (registered_arity_formed h Γ A declared) as context.
  pose proof (check_registered_arguments_sound Γ args context computed) as arguments.
  apply term_derivation_iff.
  exists [j_sub Γ args Γ]. split.
  - cbn [rule_tm]. now rewrite declared, shared_sub_ty_eq.
  - constructor; [|constructor]. apply substitution_iff. exact (conj context arguments).
Qed.

Theorem infer_ordered_fast_correct Γ t :
  match infer_ordered_fast Γ t with
  | inl A => forall B, derivable Σ (j_tm Γ t B) <-> B = A
  | inr (fine | rank_blocked _ _ | out_of_fuel) => False
  | inr _ => forall B, ~ derivable Σ (j_tm Γ t B)
  end.
Proof.
  destruct (infer_registered_application Γ t) as [A|] eqn:registered.
  { unfold infer_ordered_fast, infer_ordered_stage. rewrite registered.
    pose proof (infer_registered_application_sound Γ t A registered) as typed.
    intro B. split; [|now intros ->].
    intros (ps & inferred & _)%term_derivation_iff.
    apply term_derivation_iff in typed as (qs & baseline & _). congruence. }
  rewrite infer_ordered_fast_eq by exact registered. destruct (rule_tm Σ Γ t) as [[ps A]|] eqn:computed.
  - pose proof (check_ordered_fast_correct (j_tm Γ t A)) as correct.
    assert (unique : forall B, derivable Σ (j_tm Γ t B) -> B = A).
    { intros B (qs & inferred & _)%term_derivation_iff. congruence. }
    destruct (check_ordered_fast (j_tm Γ t A)); cbn in correct |- *;
      try exact correct; try solve [intros B typed; now rewrite (unique B typed) in typed].
    intro B. split; [apply unique|now intros ->].
  - intros B (ps & impossible & _)%term_derivation_iff. congruence.
Qed.


Theorem infer_ordered_fast_presupposition Γ t A :
  infer_ordered_fast Γ t = inl A ->
  derivable Σ (j_ctx Γ) /\ derivable Σ (j_ty Γ A).
Proof.
  intro inferred.
  pose proof (infer_ordered_fast_correct Γ t) as correct.
  rewrite inferred in correct.
  apply (term_presupposition Σ Γ t A checked).
  apply (correct A). reflexivity.
Qed.

End ConcreteFastPath.
