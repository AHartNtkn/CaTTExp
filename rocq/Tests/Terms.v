(* The terms that the rules name, (con), (eqv), (arrow), the residuals and the operation symbols *)
From CaTTExp.Tests Require Export Common.
From CaTTExp.Facts Require Import SharedOperationSymbols KernelSymbolFormation TypedSubstitutionLaws NamedScope
  RuleResultScope KernelDecidable Equality OrderedChecker OrderedFastPath
  PlacementDepthComplete NaturalityCheckComplete CheckedContractionReuse.
(* identities, composites, whiskerings and cells at the free arrow, for cells of the dimensions 0 to 3 between maps with three inputs. The side
   condition of each coherence is decided *)
Definition side_of (t : tm) : test := match t with coh D A _ => J (j_side (s_coherent D A)) | _ => J (j_tm [] (v 0) star) end.
Definition H (n : nat) := Hom (Some ([v 0; v 1; v 2], v 3)) 1 (map (fun i => (To, v (2 * i + 4), v (2 * i + 5))) (seq 0 n)).
Definition cell_of n := Cel (H n) (v 9).
Definition after n m := Cel (with_face (upto m (H n)) To (tgt (H n) m) (v 20)) (v 21).
Definition before n m := Cel (with_face (upto m (H n)) To (v 20) (src (H n) m)) (v 21).
Definition plug : plugs := [Some ([v 30; v 31], v 32); None; Some ([], v 33)].
Definition named (_ : unit) : list test := map side_of
  ([refl (H 2) (v 9); idt (H 2) (v 9); idt (H 0) (v 9); id_ob (v 3); arrow_of (H 1) (v 6) (v 6) (v 7); arrow_of (Hom None 0 []) (v 0) (v 1) (v 3);
    mv 1 (H 0) (v 9) (v 9) (v 9) (v 9) (v 9) (v 9) (v 9)]
   ++ map term ([cmp 0 (cell_of 1) (after 1 0); cmp 0 (cell_of 2) (after 2 0); pcmp 0 (before 3 0) (cell_of 3); cmp 1 (cell_of 3) (after 3 1); cmp 2 (cell_of 3) (after 3 2)]
   ++ map (fun n => whisk plug None (cell_of n)) [0; 1; 2; 3]
   ++ map (fun n => whisk plug (Some (Post [v 1] [v 2; v 3] (v 7) (v 8))) (cell_of n)) [0; 1; 2]
   ++ flat_map (fun n => map (fun k => at_arrow (the_I k) (Cel (set_gap k (H n)) (v 9))) [0; 1; 2]) [0; 1; 2] ++ [at_arrow (the_I 1) (cell_of 3)])).

(* (arrow) at j = 0 and j = 1, with (con) and (con-β) along its telescope *)
Definition G0 := G [star; star; star; star; star; maps [v 0; v 1; v 2] (v 3); maps [v 0; v 1; v 2] (v 3); cell To 1 (maps [v 0; v 1; v 2] (v 3)) (v 5) (v 6)].
Definition a0 := arr [v 7] [v 6; v 5] (v 4) [] (v 2) (v 1) (v 0).
Definition H1 := arr_hom [v 0] [v 1] (v 2) [(v 3, v 4)].
Definition G1 := G [star; star; star; maps [v 0; I_; v 1] (v 2); maps [v 0; I_; v 1] (v 2); ty_of (arr_end 1 H1 false); ty_of (arr_end 1 H1 true); ty_of (tens (the_I 1) H1 (v 5) (v 6))].
Definition a1 := arr [v 7] [v 6] (v 5) [(v 4, v 3)] (v 2) (v 1) (v 0).
Definition arrows (_ : unit) : list test := map (T G0) (map a0 [0; 1; 2; 3]) ++ map (T G1) (map a1 [0; 1; 2; 3] ++
  let E := eArr [v 7] [v 6] (v 5) [(v 4, v 3)] (v 2) (v 1) (v 0) in let H := arr_hom [v 7] [v 6] (v 5) [(v 4, v 3)] in
  let C := cell Eq 1 (wk_ty 4 (ty_of H)) (wk 4 (a1 0)) (v 3) in let p := refl H (a1 0) in [con E C p [a1 3; a1 2; a1 1; a1 0]; conb E C p]).

(* The last join of the target of a two-dimensional cylinder is a literal equality. *)
Example arrow_tensor_two_dimensional_target_join :
  let H := arr_hom [] [] (v 5) [(v 4, v 3); (v 2, v 1)] in
  let I := the_I 0 in
  let left := pcmp 0 (at_arrow I (face false 0 H)) (Cel (arr_end 0 H true) (v 0)) in
  let right := at_arrow I (face true 1 H) in
  tgt (hom_of left) 1 = src (hom_of right) 1.
Proof. vm_compute; reflexivity. Qed.

(* The lift and its three comparisons in each slot of a three-input multimap. *)
Local Definition arrow_in_slot (j slot : nat) : list test :=
  let Xs := firstn slot [v 0; v 1] in let Ys := skipn slot [v 0; v 1] in let Z := v 2 in
  let bs := map (fun i => (v (3 + 2 * i), v (4 + 2 * i))) (seq 0 j) in
  let H := arr_hom Xs Ys Z bs in
  let boundaries := flat_map (fun i => let A := ty_of (upto i H) in [A; A]) (seq 0 j) in
  let Γ := G ([star; star; star] ++ boundaries ++
    [ty_of (arr_end slot H false); ty_of (arr_end slot H true);
     ty_of (tens (the_I slot) H (v (3 + 2 * j)) (v (4 + 2 * j)))]) in
  let index := lower (length Γ) in
  let lift := arr (map index Xs) (map index Ys) (index Z)
    (map (fun '(s, t) => (index s, index t)) bs) (v 2) (v 1) (v 0) in
  map (T Γ) (map lift [0; 1; 2; 3]).

Definition arrows_by_dimension (_ : unit) : list test :=
  flat_map (fun j => flat_map (arrow_in_slot j) [0; 1; 2]) [0; 1; 2].

Definition Gr := G [star; star; star; star; maps [v 0; v 1; v 2] (v 3)].
Definition residuals (_ : unit) : list test := map (T Gr) (map (res true (v 4) (v 1) [v 3; v 2] (v 0)) [0; 1] ++ map (res false (v 2) (v 1) [v 4; v 3] (v 0)) [0; 1] ++
  let E := eRes true (v 4) (v 1) [v 3; v 2] (v 0) in let A := maps [v 3; v 2] (resid true (v 4) (v 1)) in let r := res true (v 4) (v 1) [v 3; v 2] (v 0) in
  let C := eqT (wk_ty 2 A) (wk 2 (r 0)) (v 1) in let p := reflT A (r 0) in [con E C p [r 1; r 0]; conb E C p]).
(* (eqv) between objects and between multimaps *)
Definition Ge := G [star; star; maps [v 0] (v 1); maps [v 1] (v 0); maps [v 1] (v 0); eqT (maps [v 1] (v 1)) (thenm (v 1) (v 0) (v 1) (v 3) (v 2)) (id_ob (v 1));
  eqT (maps [v 0] (v 0)) (thenm (v 0) (v 1) (v 0) (v 2) (v 4)) (id_ob (v 0))].
Definition mm := maps [v 0; v 1] (v 2).
Definition Hm := Hom (Some ([v 0; v 1], v 2)) 1 [].
Definition cc a b t := Cel (with_face Hm To a b) t.
Definition Gc := G [star; star; star; mm; mm; cell To 1 mm (v 3) (v 4); cell To 1 mm (v 4) (v 3); cell To 1 mm (v 4) (v 3);
  eq_ (with_face Hm To (v 4) (v 4)) (term (seqc (cc (v 4) (v 3) (v 6)) (cc (v 3) (v 4) (v 5)))) (idt Hm (v 4));
  eq_ (with_face Hm To (v 3) (v 3)) (term (seqc (cc (v 3) (v 4) (v 5)) (cc (v 4) (v 3) (v 7)))) (idt Hm (v 3))].
Definition inverse_examples (object_gap multimap_gap : nat) : list test :=
  map (fun b => T Ge (inv b object_gap star (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))) [false; true] ++
  map (fun b => T Gc (inv b multimap_gap (maps [v 9; v 8] (v 7)) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))) [false; true].
Definition inverses (_ : unit) : list test := inverse_examples 0 1.
Definition wrong_inverse_gaps (_ : unit) : list test := inverse_examples 1 0.
(* the identity morphism at El, and the objects of (prod), (img) and (fill). The type of the symbol h is formed over its arity *)
Definition symbols hs : list test :=
  map (fun h _ => let '(Γ, A) := shared_kernel_symbol h in Check_judgment (j_ty Γ A)) hs.
Definition objects (_ : unit) : list test :=
  (let Γ := G [star; star; maps [v 0] (v 1)] in [T Γ (fst (self_pull (v 2) (v 1) (v 0))); T Γ (snd (self_pull (v 2) (v 1) (v 0)))]) ++
  map (T (G [star; star])) [proj1 (v 1) (v 0); proj2 (v 1) (v 0); can (v 1) (v 0)] ++ gens_ok (G [star]) (core_sg (v 0)) ++ gens_ok [] S_sg ++ gens_ok [] Q_sg ++ symbols [0; 1; 2; 3].

Lemma symbols_exact hs :
  symbols hs = map (fun h => let '(Γ, A) := kernel_symbol h in J (j_ty Γ A)) hs.
Proof.
  unfold symbols. apply map_ext. intro h.
  rewrite shared_kernel_symbol_exact. now destruct (kernel_symbol h).
Qed.

(* Identity arguments can be checked against a registered arity without
   building the substituted result type. The result stays suspended. *)
Local Definition symbol_arity_levels h :=
  match h / 2 with
  | 0 => []
  | 1 => [star; star]
  | 2 => image_symbol_arity tt
  | _ => filler_symbol_arity tt
  end.

Local Definition symbol_arity h := tel_ctx (symbol_arity_levels h).

Local Lemma symbol_arity_exact h : symbol_arity h = fst (kernel_symbol h).
Proof. unfold symbol_arity, symbol_arity_levels, kernel_symbol. now destruct (h / 2) as [|[|[|k]]]. Qed.

Local Definition symbol_arguments h := ids (length (symbol_arity_levels h)).

Local Lemma symbol_arguments_exact h :
  symbol_arguments h = ids (length (symbol_arity h)).
Proof. unfold symbol_arguments, symbol_arity. now rewrite tel_ctx_length. Qed.

Local Lemma infer_checked_term Γ t A :
  derivable [] (j_tm Γ t A) -> infer_kernel_result [] Γ t = inl A.
Proof.
  intro typed. pose proof (infer_kernel_result_correct [] Γ t no_definitions) as correct.
  destruct infer_kernel_result as [B|failure].
  - now rewrite (Logic.proj1 (correct _) typed).
  - destruct failure; try contradiction; exfalso; now apply (correct _ typed).
Qed.

Local Definition identity_application h s : option (unit -> ty) :=
  if (h <? symbol_count) && leqb eqtm s (symbol_arguments h)
  then Some (fun _ => snd (shared_kernel_symbol h))
  else None.

Example identity_application_requires_registered_identity :
  identity_application 2 [v 0; v 0] = None /\
  identity_application symbol_count [] = None.
Proof. split; reflexivity. Qed.

Local Lemma identity_application_exact h s u A :
  identity_application h s = Some A ->
  infer_kernel_result [] (symbol_arity h) (op h s) = inl (A u).
Proof.
  unfold identity_application.
  destruct (_ && _) eqn:passed; [|discriminate].
  injection 1 as <-.
  apply andb_true_iff in passed as [registered identity].
  apply Nat.ltb_lt in registered.
  apply (Logic.proj1 (leqb_eq _ eqtm_eq _ _)) in identity.
  rewrite symbol_arguments_exact, symbol_arity_exact in identity. rewrite symbol_arity_exact. subst s.
  pose proof (Logic.proj1 (kernel_symbols_formation [] no_definitions h registered)) as [context formed].
  rewrite shared_kernel_symbol_exact.
  assert (typed : derivable [] (j_tm (fst (kernel_symbol h))
    (op h (ids (length (fst (kernel_symbol h))))) (snd (kernel_symbol h)))).
  { apply term_derivation_iff.
    exists [j_sub (fst (kernel_symbol h)) (ids (length (fst (kernel_symbol h)))) (fst (kernel_symbol h))].
    split.
    - cbn [rule_tm]. rewrite symbol_check_equation, (Logic.proj2 (Nat.ltb_lt _ _) registered).
      destruct (kernel_symbol h) as [D B]. cbn [fst snd option_map] in *.
      now rewrite (typed_ty_identity [] no_definitions D B formed).
    - constructor; [exact (typed_substitution_identity [] no_definitions _ context)|constructor]. }
  now apply infer_checked_term.
Qed.

(* Result-type checks can reuse a registered identity instance only after
   comparing its ambient context and expected result with the declaration. *)
Local Definition registered_identity_term J :=
  match J with
  | j_tm Γ (op h s) A =>
      match identity_application h s with
      | Some B => ctx_eqb Γ (symbol_arity h) && eqty A (B tt)
      | None => false
      end
  | _ => false
  end.

Local Lemma registered_identity_term_sound J :
  registered_identity_term J = true -> derivable [] J.
Proof.
  destruct J as [| |Γ t A| | | |]; try discriminate.
  destruct t as [| |h s| | | | | | |]; try discriminate.
  cbn [registered_identity_term].
  destruct (identity_application h s) as [B|] eqn:result; [|discriminate].
  intros [context expected]%andb_true_iff.
  unfold ctx_eqb in context.
  apply (Logic.proj1 (leqb_eq _ eqty_eq _ _)) in context.
  apply (Logic.proj1 (eqty_eq _ _)) in expected.
  subst Γ A.
  pose proof (identity_application_exact h s tt B result) as inferred.
  pose proof (infer_kernel_result_correct [] (symbol_arity h) (op h s) no_definitions) as correct.
  rewrite inferred in correct. apply (Logic.proj2 (correct _)). reflexivity.
Qed.

Local Abbreviation symbol_base_row :=
  (OrderedFastPath.concrete_row [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b).
Local Abbreviation symbol_schedule := OrderedFastPath.context_first_schedule.
Local Abbreviation symbol_move := OrderedFastPath.concrete_context_move.
Local Definition symbol_row J :=
  if registered_identity_term J then inl [] else symbol_base_row J.

Local Lemma symbol_row_derivation J :
  derivable [] J <-> exists ps, symbol_row J = inl ps /\ Forall (derivable []) ps.
Proof.
  unfold symbol_row. destruct (registered_identity_term J) eqn:identity.
  - split.
    + intros _. exists []. split; [reflexivity|constructor].
    + intros _. now apply registered_identity_term_sound.
  - exact (OrderedFastPath.context_first_derivation [] _ _ _ first_or_last_depth_b_spec
      any_signature_depth_b_spec displayed_natural_depth_b_spec J).
Qed.

Local Lemma symbol_row_fails J failure : symbol_row J = inr failure ->
  match failure with fine | rank_blocked _ _ | out_of_fuel => False | _ => True end.
Proof.
  unfold symbol_row. destruct (registered_identity_term J); [discriminate|].
  exact (OrderedFastPath.context_first_row_fails [] _ _ _ J failure).
Qed.

Local Lemma symbol_schedule_valid : ordered_schedule_valid [] symbol_row symbol_schedule.
Proof.
  pose proof (OrderedFastPath.context_first_schedule_valid [] first_or_last_depth_b any_signature_depth_b displayed_natural_depth_b no_definitions) as base.
  constructor.
  - intros [J k] ps. unfold symbol_row. cbn [fst].
    destruct (registered_identity_term J).
    + intro computed. injection computed as <-. now destruct J as [[|D Γ]| |Γ [| | | | | | | | |] A| | | |].
    + exact (scheduled_subjects _ _ _ base (J, k) ps).
  - intros child [J k] valid (miss & ps & before & after & computed & order & passed).
    cbn [fst] in computed. unfold symbol_row in computed.
    destruct (registered_identity_term J).
    + injection computed as <-.
      assert (empty : symbol_schedule (J, k) [] = []) by now destruct J as [[|D Γ]| |Γ [| | | | | | | | |] A| | | |].
      rewrite empty in order. now destruct before.
    + apply (scheduled_cache _ _ _ base child (J, k) valid).
      split; [exact miss|]. now exists ps, before, after.
Qed.

Local Lemma symbol_move_valid : OrderedFastPath.context_moves_spec symbol_row symbol_move.
Proof.
  intros J ps K computed listed.
  unfold symbol_row in computed. destruct (registered_identity_term J).
  - injection computed as <-. contradiction.
  - exact (OrderedFastPath.concrete_context_move_valid [] _ _ _ J ps K computed listed).
Qed.

Local Definition check_symbol_type_stage Γ A :=
  check_scheduled_fast_at symbol_row symbol_schedule symbol_move ordered_fast_depth (j_ty Γ A, length Γ).

Local Lemma check_symbol_type_stage_sound Γ A :
  derivable [] (j_ctx Γ) -> check_symbol_type_stage Γ A = fine ->
  derivable [] (j_ty Γ A).
Proof.
  intros formed accepted.
  assert (valid : ordered_cache_valid [] (j_ty Γ A, length Γ)).
  { cbn [ordered_cache_valid ordered_context].
    rewrite Nat.sub_diag. split; [apply Nat.le_refl|exact formed]. }
  pose proof (check_scheduled_fast_at_correct [] symbol_row symbol_schedule symbol_move
    symbol_row_derivation symbol_row_fails symbol_schedule_valid symbol_move_valid
    ordered_fast_depth (j_ty Γ A, length Γ) valid) as verdict.
  change (OrderedFastPath.partial_verdict (derivable [] (j_ty Γ A))
    (check_symbol_type_stage Γ A)) in verdict.
  now rewrite accepted in verdict.
Qed.

Local Definition symbol_type_subject h :=
  let '(Γ, A) := shared_kernel_symbol h in j_ty Γ A.

(* The VM checks the result type over its certified arity. Keep ranked
   search behind the fallback certificate so the staged pass can run alone. *)
Local Lemma symbol_type_fallback h :
  { verdict : result_ | verdict = check_kernel [] (symbol_type_subject h) }.
Proof. now exists (check_kernel [] (symbol_type_subject h)). Qed.

Local Definition check_symbol_type h :=
  if h <? symbol_count then
    let '(Γ, A) := shared_kernel_symbol h in
    match check_symbol_type_stage Γ A with
    | fine => fine
    | _ => proj1_sig (symbol_type_fallback h)
    end
  else proj1_sig (symbol_type_fallback h).

Local Lemma check_symbol_type_exact h (_ : unit) :
  check_symbol_type h = check_kernel [] (symbol_type_subject h).
Proof.
  unfold check_symbol_type.
  destruct (h <? symbol_count) eqn:known; [|apply proj2_sig].
  destruct (shared_kernel_symbol h) as [Γ A] eqn:selected.
  destruct (check_symbol_type_stage Γ A) eqn:accepted; try apply proj2_sig.
  apply Nat.ltb_lt in known.
  rewrite shared_kernel_symbol_exact in selected.
  pose proof (Logic.proj1 (kernel_symbols_formation [] no_definitions h known)) as formed.
  rewrite selected in formed.
  unfold symbol_type_subject. rewrite shared_kernel_symbol_exact, selected.
  symmetry. apply kernel_fine_of_derivable; [exact no_definitions|].
  apply check_symbol_type_stage_sound; [exact (Logic.proj1 formed)|exact accepted].
Qed.

Local Definition typed_symbol_test h : test :=
  fun _ => Check_corresponding_judgment (fun _ => []) (fun _ => symbol_type_subject h)
    (fun _ => check_symbol_type h) (check_symbol_type_exact h).

Definition image_and_fill_symbols (_ : unit) : list test := map typed_symbol_test [4; 5; 6; 7].

Local Definition symbol_application_test h : test :=
  let context _ := symbol_arity h in
  let args _ := symbol_arguments h in
  fun _ => Check_corresponding_inference context (fun _ => op h (args tt))
    (fun _ => identity_application h (args tt))
    (fun u A => identity_application_exact h (args tt) u A).

Definition symbol_applications (_ : unit) : list test :=
  let Γ := G [star; star; maps [v 0] (v 1)] in
  T Γ (Img (v 2) (v 1) (v 0)) :: map symbol_application_test (seq 0 symbol_count).

Local Definition inference_subject (t : test) : option (list ty * tm) :=
  match t tt with
  | Infer_term Γ term => Some (Γ, term)
  | Check_corresponding_inference context subject _ _ => Some (context tt, subject tt)
  | _ => None
  end.

Lemma symbol_applications_exact :
  map inference_subject (symbol_applications tt) =
  (let Γ := G [star; star; maps [v 0] (v 1)] in
   Some (Γ, Img (v 2) (v 1) (v 0)) ::
   map (fun h => let D := fst (kernel_symbol h) in Some (D, op h (ids (length D))))
     (seq 0 symbol_count)).
Proof.
  unfold symbol_applications. cbn [map]. apply (f_equal (cons _)). rewrite map_map.
  apply map_ext. intro h.
  unfold inference_subject, symbol_application_test. now rewrite symbol_arguments_exact, symbol_arity_exact.
Qed.

Example operation_symbols_at_registry_boundary :
  let Σ := [Opaque [] star point] in
  symbol Σ 7 = Some (kernel_symbol 7) /\
  symbol Σ 8 = Some ([], star) /\
  symbol [] 8 = None /\
  symbol Σ 9 = None.
Proof. repeat split; reflexivity. Qed.

Example term_rules_reject_indices_at_the_bound :
  let P := Sg First [carrier] in
  Forall (fun t => rule_tm [] [] t = None /\ forall A ps, ~ rule [] (j_tm [] t A) ps)
    [gen P (sg_size P); lft P [point] (sg_mor P); a0 4; res true (v 4) (v 1) [v 3; v 2] (v 0) 2].
Proof.
  assert (reject : forall t, rule_tm [] [] t = None ->
    rule_tm [] [] t = None /\ forall A ps, ~ rule [] (j_tm [] t A) ps).
  { intros t missing. split; [exact missing|].
    intros A ps found. apply term_rule_iff in found. now rewrite missing in found. }
  repeat (apply Forall_cons; [apply reject; reflexivity|]).
  constructor.
Qed.
