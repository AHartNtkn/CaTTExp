(* Fuel-free typing judgments for actual literal universe declarations. *)
From Stdlib Require Import Logic.ConstructiveEpsilon Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel Core.CheckerComplete
  Core.UniverseDeclarations Core.UniverseClosure Core.UniverseClosureChecking
  Core.UniverseSlotSpecification.
Import ListNotations.

Local Abbreviation K := (head declaration_name).

(* Fuel-free premises for the presentation used by a literal declaration. *)
Record literal_presentation_formed es family G X (p : fibre_presentation) := {
  displayed_object_typed : local_formed es G (displayed_object (expression p)) star;
  fibre_comparison_typed :
    local_formed es G (compared_fibre p) (eqv star X (displayed_object (expression p)));
  presented_slots : list (Tm K);
  presented_slots_spec : external_object_positions (len G) (expression p) presented_slots;
  presented_memberships : memberships_formed es family G presented_slots (object_memberships p)
}.

Theorem check_literal_presentation_sound fuel es family G X p :
  check_presentation fuel es family G X p = true ->
  literal_presentation_formed es family G X p.
Proof.
  intros checked. destruct (check_presentation_sound _ _ _ _ _ _ checked)
    as [typed comparison objects read memberships].
  exact {| displayed_object_typed := typed;
           fibre_comparison_typed := comparison;
           presented_slots := objects;
           presented_slots_spec := external_objects_sound _ _ _ _ read;
           presented_memberships := memberships |}.
Qed.

Theorem check_literal_presentation_complete es family G X p :
  literal_presentation_formed es family G X p ->
  eventually (fun fuel => check_presentation fuel es family G X p).
Proof.
  intros [typed comparison objects slots witnesses].
  destruct (external_objects_complete _ _ _ slots) as [fuel read].
  eapply check_presentation_complete with (used := fuel).
  exact {| presentation_object_formed := typed;
           presentation_comparison_formed := comparison;
           external_slots := objects;
           external_slots_read := read fuel (Nat.le_refl _);
           external_slots_formed := witnesses |}.
Qed.

Print Assumptions check_literal_presentation_sound.
Print Assumptions check_literal_presentation_complete.


(* A checked program can be described by ordinary typing derivations and
   external occurrences, with no reader run among its premises. *)
Inductive literal_declaration :
    universe_state -> universe_declaration -> universe_state -> Prop :=
| literal_generate state seed :
    tm_in 0 seed = true ->
    local_formed (declaration_fields state) empty seed star ->
    fields_formed (declaration_fields state) []
      (generated_fields (length (declaration_fields state)) seed) ->
    literal_declaration state (Generate seed)
      {| declaration_fields := declaration_fields state ++
           [generated_fields (length (declaration_fields state)) seed];
         universe_families := universe_families state ++ [length (declaration_fields state)] |}
| literal_close state family diagram base total :
    In family (universe_families state) ->
    sub_in 0 diagram = true ->
    available_sub (declaration_fields state) diagram = true ->
    ok_sub K (declaration_table (declaration_fields state)) empty diagram declaration_diagram ->
    literal_presentation_formed (declaration_fields state) family
      (point_context diagram 0) (fibre_at diagram base_fibre) base ->
    literal_presentation_formed (declaration_fields state) family
      (point_context diagram 3) (fibre_at diagram total_fibre) total ->
    fields_formed (declaration_fields state) [] (closure_fields (declaration_fields state) family diagram) ->
    literal_declaration state (Close family diagram base total)
      {| declaration_fields := declaration_fields state ++
           [closure_fields (declaration_fields state) family diagram];
         universe_families := universe_families state |}.

Theorem admit_literal_declaration_sound fuel state d next :
  admit_declaration fuel state d = Some next -> literal_declaration state d next.
Proof.
  destruct d as [seed|family diagram base total]; cbn [admit_declaration].
  - unfold admit_generation.
    destruct (check_seed fuel (declaration_fields state) seed) eqn:checked; [|discriminate].
    destruct (check_fields fuel (declaration_fields state) []
      (generated_fields (length (declaration_fields state)) seed)) eqn:fields; [|discriminate].
    intros [= <-]. unfold check_seed in checked.
    apply andb_true_iff in checked as [prefix typed].
    apply andb_true_iff in prefix as [scope available].
    apply literal_generate; [exact scope| |now apply (check_fields_sound fuel)].
    exact (available, checks_sound K _ fuel _ _ _ typed).
  - destruct (check_closure fuel state family diagram base total) eqn:checked; [|discriminate].
    destruct (check_fields fuel (declaration_fields state) []
      (closure_fields (declaration_fields state) family diagram)) eqn:fields; [|discriminate].
    intros [= <-].
    pose proof (check_closure_sound _ _ _ _ _ _ checked) as
      [earlier scope available typed _ _].
    unfold check_closure in checked.
    apply andb_true_iff in checked as [prefix output].
    apply andb_true_iff in prefix as [_ input].
    apply literal_close.
    + exact earlier.
    + exact scope.
    + exact available.
    + exact typed.
    + exact (check_literal_presentation_sound _ _ _ _ _ _ input).
    + exact (check_literal_presentation_sound _ _ _ _ _ _ output).
    + exact (check_fields_sound _ _ _ _ fields).
Qed.

Theorem admit_literal_declaration_complete state d next :
  literal_declaration state d next ->
  exists bound, forall fuel, bound <= fuel -> admit_declaration fuel state d = Some next.
Proof.
  destruct 1 as [state seed scope [available [_ typed]] fields|
    state family diagram base total earlier scope available typed input output fields].
  - destruct (admit_generation_complete _ _ scope available typed fields) as [bound checked].
    exists bound. intros fuel enough. cbn [admit_declaration]. now rewrite checked by lia.
  - destruct (check_literal_presentation_complete _ _ _ _ _ input) as [b hb].
    destruct (check_literal_presentation_complete _ _ _ _ _ output) as [t ht].
    apply (admit_closure_complete (Nat.max b t)).
    + constructor.
      * exact earlier.
      * exact scope.
      * exact available.
      * exact typed.
      * exact (check_presentation_sound _ _ _ _ _ _ (hb _ (Nat.le_max_l b t))).
      * exact (check_presentation_sound _ _ _ _ _ _ (ht _ (Nat.le_max_r b t))).
    + exact fields.
Qed.

Inductive literal_program : universe_state -> list universe_declaration -> universe_state -> Prop :=
| literal_empty state : literal_program state [] state
| literal_cons state d prefix rest final :
    literal_declaration state d prefix ->
    literal_program prefix rest final ->
    literal_program state (d :: rest) final.

Theorem check_literal_program_sound fuel state ds final :
  check_declarations fuel state ds = Some final -> literal_program state ds final.
Proof.
  revert state. induction ds as [|d rest IH]; intros state checked.
  - cbn [check_declarations] in checked. injection checked as <-. constructor.
  - cbn [check_declarations] in checked.
    destruct (admit_declaration fuel state d) as [prefix|] eqn:step; [|discriminate].
    eapply literal_cons.
    + exact (admit_literal_declaration_sound _ _ _ _ step).
    + exact (IH prefix checked).
Qed.

Theorem check_literal_program_complete state ds final :
  literal_program state ds final ->
  exists bound, forall fuel, bound <= fuel -> check_declarations fuel state ds = Some final.
Proof.
  induction 1 as [state|state d prefix rest final step derived [tail_bound tail_checked]].
  - exists 0. reflexivity.
  - destruct (admit_literal_declaration_complete _ _ _ step) as [bound checked].
    exists (bound + tail_bound). intros fuel enough. cbn [check_declarations].
    now rewrite checked, tail_checked by lia.
Qed.

Print Assumptions check_literal_program_sound.
Print Assumptions check_literal_program_complete.

Corollary check_universe_program_iff ds final :
  (exists fuel, check_universe_program fuel ds = Some final) <->
  literal_program empty_universe_state ds final.
Proof.
  split.
  - intros [fuel checked]. exact (check_literal_program_sound _ _ _ _ checked).
  - intros derived.
    destruct (check_literal_program_complete _ _ _ derived) as [bound checked].
    exists bound. exact (checked bound (Nat.le_refl _)).
Qed.

Theorem literal_program_append state ds middle es final :
  literal_program state ds middle ->
  literal_program middle es final ->
  literal_program state (ds ++ es) final.
Proof.
  intro prefix. induction prefix; cbn; intros suffix.
  - exact suffix.
  - econstructor; [eassumption|now apply IHprefix].
Qed.

Print Assumptions check_universe_program_iff.
Print Assumptions literal_program_append.

Theorem literal_program_split state ds es final :
  literal_program state (ds ++ es) final ->
  exists middle, literal_program state ds middle /\ literal_program middle es final.
Proof.
  revert state. induction ds as [|d ds IH]; intros state program.
  - exists state. split; [constructor|exact program].
  - cbn [app] in program. inversion program as [|start head next tail stop step rest]; subst.
    destruct (IH _ rest) as [middle [prefix suffix]].
    exists middle. split; [econstructor; eassumption|exact suffix].
Qed.

Theorem literal_program_field_blocks state ds final :
  literal_program state ds final ->
  exists blocks, declaration_fields final = declaration_fields state ++ blocks /\
    length blocks = length ds.
Proof.
  induction 1 as [state|state d next rest final step program [tail [fields count]]].
  - exists []. split; [now rewrite app_nil_r|reflexivity].
  - destruct step as [state seed scope typed formed|
      state family diagram base total known scope available typed input output formed];
      cbn [declaration_fields] in fields; rewrite <- app_assoc in fields; cbn [app] in fields.
    all: eexists; split; [exact fields|now cbn [length]; rewrite count].
Qed.

Theorem literal_extension_preserves_typing state ds final G t A :
  literal_program state ds final ->
  ok_tm K (declaration_table (declaration_fields state)) G t A ->
  ok_tm K (declaration_table (declaration_fields final)) G t A.
Proof.
  intros derived. apply declaration_tm_weaken.
  destruct (literal_program_field_blocks _ _ _ derived) as [blocks [fields _]].
  rewrite fields. apply includes_append.
Qed.

Print Assumptions literal_program_split.
Print Assumptions literal_program_field_blocks.
Print Assumptions literal_extension_preserves_typing.

(* Recover the ordinary typing data from a fuel-free derivation of a
   literal declaration program. The executable checker is a decidable
   search predicate, and completeness supplies its finite bound. *)
Lemma literal_declaration_deterministic state d a b :
  literal_declaration state d a -> literal_declaration state d b -> a = b.
Proof. intros first second. destruct first; inversion second; reflexivity. Qed.

Theorem literal_program_deterministic state ds a b :
  literal_program state ds a -> literal_program state ds b -> a = b.
Proof.
  intros first. revert b. induction first as [state|state d next rest a step tail IH]; intros b second.
  - now inversion second.
  - inversion second as [|? ? middle ? ? step' tail']; subst.
    pose proof (literal_declaration_deterministic _ _ _ _ step step') as eq.
    subst middle. now apply IH.
Qed.

Local Definition check_returns fuel state ds :=
  match check_declarations fuel state ds with Some _ => true | None => false end.

Theorem literal_program_checker_witness state ds final :
  literal_program state ds final ->
  { fuel : nat | check_declarations fuel state ds = Some final }.
Proof.
  intros derived.
  assert (exists fuel, check_returns fuel state ds = true) as exists_success.
  { destruct (check_literal_program_complete _ _ _ derived) as [bound checked].
    exists bound. unfold check_returns. now rewrite checked. }
  destruct (constructive_indefinite_ground_description_nat
    (fun fuel => check_returns fuel state ds = true)
    (fun fuel => Bool.bool_dec (check_returns fuel state ds) true)
    exists_success) as [fuel returned].
  exists fuel. unfold check_returns in returned.
  destruct (check_declarations fuel state ds) as [found|] eqn:checked; [|discriminate].
  pose proof (check_literal_program_sound _ _ _ _ checked) as sound.
  now rewrite (literal_program_deterministic _ _ _ _ sound derived).
Qed.

Theorem literal_program_formed state ds final :
  declarations_formed state -> literal_program state ds final -> declarations_formed final.
Proof.
  intros prefix program.
  destruct (literal_program_checker_witness _ _ _ program) as [fuel checked].
  exact (check_declarations_sound _ _ _ _ prefix checked).
Qed.

Print Assumptions literal_declaration_deterministic.
Print Assumptions literal_program_deterministic.
Print Assumptions literal_program_checker_witness.
Print Assumptions literal_program_formed.
