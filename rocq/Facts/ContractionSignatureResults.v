(* The types computed by the two signature term rows use only names already
   present in the terms. Relative argument support supplies closure for lift. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionNameSupport ContractionEndpointClosure
  ContractionJoining ContractionRank ContractionTypedSupport GeneratorRenaming LiftRenaming
  SignaturePlacedContextSubstitution SignatureSourceSubstitution.

Local Lemma type_names_from_fixed_term n t A :
  (forall x, x < n -> sub (omit_name x) t = t -> sub_ty (omit_name x) A = A) ->
  List.incl (ty_names n A) (tm_names n t).
Proof.
  intros fixed x used.
  pose proof (ContractionTypedSupport.ty_name_bound _ _ _ used) as bound.
  destruct (in_dec Nat.eq_dec x (tm_names n t)) as [present|absent]; [exact present|].
  exfalso. apply (Logic.proj2 (ty_name_detection n A x bound)); [|exact used].
  exact (fixed x bound (Logic.proj1 (tm_name_detection n t x bound) absent)).
Qed.

Local Lemma term_support_from_syntax Γ t A :
  List.incl (ty_names (length Γ) A) (tm_names (length Γ) t) ->
  dependency_closed (original_dependencies Γ) (tm_names (length Γ) t) ->
  typed_term_support Γ t A.
Proof.
  intros included closed x occurs y depends.
  apply in_or_app. right. apply (closed x); [|exact depends].
  apply in_app_or in occurs as [T|u]; [now apply included|exact u].
Qed.

Local Lemma fixed_generator_signature f P i :
  sub f (gen P i) = gen P i -> sub_sg f P = P.
Proof. now injection 1. Qed.

Lemma generator_result_names n d m es i :
  all_entries m [] [] None es -> i < sg_size (Sg d es) ->
  List.incl (ty_names n (generator_result_type (Sg d es) i)) (tm_names n (gen (Sg d es) i)).
Proof.
  intros entries_ok bound. set (P := Sg d es).
  apply type_names_from_fixed_term.
  intros x _ fixed.
  pose proof (fixed_generator_signature _ P i fixed) as signature.
  pose proof (placed_signature_context_action (omit_name x) d m [] [] None es entries_ok
    [] es eq_refl) as display.
  change (sg_ctx (entries (sub_sg (omit_name x) P)) = sub_ctx (omit_name x) (sg_ctx (entries P))) in display.
  now rewrite (generator_result_substitution _ P i bound display), signature.
Qed.

Theorem typed_generator_support Γ P i :
  first_or_last P -> i < sg_size P ->
  dependency_closed (original_dependencies Γ) (tm_names (length Γ) (gen P 0)) ->
  typed_term_support Γ (gen P i) (generator_result_type P i).
Proof.
  destruct P as [d es]. intros placed bound signature.
  apply term_support_from_syntax.
  { apply (generator_result_names _ d (match d with First => FirstOnly | Last => LastOnly end)).
    - now inversion placed.
    - exact bound. }
  set (P := Sg d es) in *.
  eapply ContractionTypedSupport.dependency_closed_equiv; [|exact signature].
  intro x. destruct (Nat.lt_ge_cases x (length Γ)) as [within|outside].
  2: split; intro used; exfalso; pose proof (ContractionTypedSupport.tm_name_bound _ _ _ used); lia.
  assert (fixed : sub (omit_name x) (gen P 0) = gen P 0 <->
    sub (omit_name x) (gen P i) = gen P i).
  { split; intro same;
      pose proof (fixed_generator_signature _ P _ same) as stable.
    - change (gen (sub_sg (omit_name x) P) i = gen P i). now rewrite stable.
    - change (gen (sub_sg (omit_name x) P) 0 = gen P 0). now rewrite stable. }
  rewrite <- (tm_name_detection (length Γ) (gen P 0) x within),
    <- (tm_name_detection (length Γ) (gen P i) x within) in fixed.
  destruct (in_dec Nat.eq_dec x (tm_names (length Γ) (gen P 0))),
    (in_dec Nat.eq_dec x (tm_names (length Γ) (gen P i))); tauto.
Qed.

Lemma signature_context_names_in_generator n d m es :
  all_entries m [] [] None es ->
  List.incl (ambient_context_names n (sg_ctx es)) (tm_names n (gen (Sg d es) 0)).
Proof.
  intros entries_ok x used.
  assert (bound : x < n).
  { revert used. induction (sg_ctx es) as [|A Δ IH]; [contradiction|].
    cbn [ambient_context_names]. rewrite in_app_iff. intros [head|tail].
    - apply ambient_type_name_membership in head.
      pose proof (ContractionTypedSupport.ty_name_bound _ _ _ head). lia.
    - exact (IH tail). }
  destruct (in_dec Nat.eq_dec x (tm_names n (gen (Sg d es) 0))) as [present|absent]; [exact present|].
  exfalso.
  apply (Logic.proj1 (tm_name_detection _ _ _ bound)) in absent.
  pose proof (fixed_generator_signature _ (Sg d es) 0 absent) as same.
  pose proof (placed_signature_context_action (omit_name x) d m [] [] None es entries_ok [] es eq_refl)
    as display.
  rewrite same in display.
  exact (Logic.proj2 (ambient_context_name_detection n _ x bound) (eq_sym display) used).
Qed.

Local Lemma lift_names n P s i x :
  In x (tm_names n (lft P s i)) <-> In x (tm_names n (gen P 0) ++ argument_names n s).
Proof.
  rewrite in_app_iff.
  destruct (Nat.lt_ge_cases x n) as [bound|outside].
  2: split; [intro used | intros [used|used]]; exfalso;
    first
      [ exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _
          (ContractionTypedSupport.tm_name_bound _ _ _ used) outside))
      | exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _
          (ContractionTypedSupport.argument_name_bound _ _ _ used) outside)) ].
  assert (fixed : sub (omit_name x) (lft P s i) = lft P s i <->
    sub (omit_name x) (gen P 0) = gen P 0 /\ sub_args (omit_name x) s = s).
  { change (lft (sub_sg (omit_name x) P) (sub_args (omit_name x) s) i = lft P s i <->
      gen (sub_sg (omit_name x) P) 0 = gen P 0 /\ sub_args (omit_name x) s = s).
    split.
    - intros same. injection same as first second. now rewrite first, second.
    - intros [same args]. injection same as signature. now rewrite signature, args. }
  rewrite <- (tm_name_detection _ _ _ bound),
    <- (tm_name_detection n (gen P 0) x bound),
    <- (ContractionTypedSupport.argument_name_detection n s x bound) in fixed.
  destruct (in_dec Nat.eq_dec x (tm_names n (lft P s i))),
    (in_dec Nat.eq_dec x (tm_names n (gen P 0))),
    (in_dec Nat.eq_dec x (argument_names n s)); tauto.
Qed.

Lemma lift_result_names (Γ : list ty) d es s i :
  first_or_last (Sg d es) ->
  scoped_sg (length Γ) (Sg d es) -> scoped_ctx (length Γ) (sg_ctx es) ->
  length s = sg_size (Sg d es) -> i < sg_mor (Sg d es) ->
  List.incl (ty_names (length Γ) (lift_result_type (Sg d es) s i))
    (tm_names (length Γ) (lft (Sg d es) s i)).
Proof.
  intros placed scoped display width bound.
  assert (entries_ok : all_entries (match d with First => FirstOnly | Last => LastOnly end) [] [] None es).
  { now inversion placed. }
  apply type_names_from_fixed_term. intros x _ fixed.
  change (lft (sub_sg (omit_name x) (Sg d es)) (sub_args (omit_name x) s) i =
    lft (Sg d es) s i) in fixed.
  pose proof (f_equal (fun t => match t with lft P _ _ => P | _ => Sg First [] end) fixed) as signature.
  pose proof (f_equal (fun t => match t with lft _ s _ => s | _ => [] end) fixed) as args.
  change (sub_sg (omit_name x) (Sg d es) = Sg d es) in signature.
  change (sub_args (omit_name x) s = s) in args.
  rewrite (lift_result_substitution (length Γ) (omit_name x) d es s i placed scoped display
    (placed_signature_cut_atoms_substitution (omit_name x) d
      (match d with First => FirstOnly | Last => LastOnly end) [] [] None es entries_ok) width bound).
  now rewrite signature, args.
Qed.

Theorem typed_lift_support Γ d es s i :
  first_or_last (Sg d es) ->
  scoped_sg (length Γ) (Sg d es) -> scoped_ctx (length Γ) (sg_ctx es) ->
  length s = sg_size (Sg d es) -> i < sg_mor (Sg d es) ->
  dependency_closed (original_dependencies Γ) (tm_names (length Γ) (gen (Sg d es) 0)) ->
  typed_argument_support Γ s (sg_ctx es) ->
  typed_term_support Γ (lft (Sg d es) s i) (lift_result_type (Sg d es) s i).
Proof.
  intros placed scoped display width bound closed arguments.
  apply term_support_from_syntax; [now apply lift_result_names|].
  eapply ContractionTypedSupport.dependency_closed_equiv; [intro x; symmetry; apply lift_names|].
  apply arguments; try assumption.
  apply (signature_context_names_in_generator _ d
    (match d with First => FirstOnly | Last => LastOnly end)).
  now inversion placed.
Qed.
