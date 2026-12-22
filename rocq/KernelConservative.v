From Stdlib Require Import Arith.PeanoNat Lists.List Lia FSets.FMapPositive.
From CaTTExp Require Import TypingWith Weakening GrayMarks GrayMarksSubst Subst
  CoreOperations CoreOperationScope CoreOperationSubstitution KernelOperations KernelShapeUnfold.
Import ListNotations.

Section Unfold.
Context (seals : kernel_seals).

Local Notation K := kernel_name.
Local Notation src_ctx := (marked_ctx kernel_symbols (kernel_heads seals)
  (kernel_coherence seals) (kernel_operation seals)).
Local Notation src_ty := (marked_ty kernel_symbols (kernel_heads seals)
  (kernel_coherence seals) (kernel_operation seals)).
Local Notation src_tm := (kernel_typed seals).
Local Notation src_sub := (marked_sub kernel_symbols (kernel_heads seals)
  (kernel_coherence seals) (kernel_operation seals)).
Local Notation dst_ctx := (marked_ctx kernel_symbols (kernel_heads no_seals)
  (kernel_coherence no_seals) (kernel_operation no_seals)).
Local Notation dst_ty := (marked_ty kernel_symbols (kernel_heads no_seals)
  (kernel_coherence no_seals) (kernel_operation no_seals)).
Local Notation dst_tm := (kernel_typed no_seals).
Local Notation dst_sub := (marked_sub kernel_symbols (kernel_heads no_seals)
  (kernel_coherence no_seals) (kernel_operation no_seals)).
Local Notation uc := (unfold_kernel_ctx seals).
Local Notation ut := (unfold_kernel_ty seals).
Local Notation um := (unfold_kernel_tm seals).
Local Notation us := (unfold_kernel_sub seals).

Lemma unfold_ctx_length G : len (uc G) = len G.
Proof. induction G; cbn [unfold_kernel_ctx len]; congruence. Qed.

Lemma unfold_ctx_lookup G i :
  lookup (uc G) i = option_map ut (lookup G i).
Proof.
  induction G as [|G IH A]; [reflexivity|].
  cbn [unfold_kernel_ctx lookup]. rewrite unfold_ctx_length.
  now destruct (Nat.eqb i (len G)).
Qed.

Lemma unfold_pasting G : pasting G -> pasting (uc G).
Proof.
  assert (transport : forall D i A, dangling D i A -> dangling (uc D) i (ut A)).
  { intros D i A derivation.
    induction derivation as [|D x A derivation IH|D f A x y derivation IH].
    - constructor.
    - cbn [unfold_kernel_ctx unfold_kernel_ty unfold_kernel_tm].
      rewrite <- (unfold_ctx_length D). now apply pse.
    - exact (psd (uc D) f (ut A) x y IH). }
  intros [D i derivation]. apply (ps _ i). exact (transport _ _ _ derivation).
Qed.

Lemma unfold_sub_length s : sub_len K (us s) = sub_len K s.
Proof. induction s; cbn [unfold_kernel_sub sub_len]; congruence. Qed.

Lemma unfold_sub_lookup s i : um (sub_lookup K s i) = sub_lookup K (us s) i.
Proof.
  induction s as [|s IH t]; [reflexivity|].
  cbn [sub_lookup unfold_kernel_sub]. rewrite unfold_sub_length.
  now destruct (Nat.eqb i (sub_len K s)).
Qed.

(* An expansion must be scoped to the supplied arguments. Its closed head
   and type are not touched by substitution on the arguments. *)
Fixpoint unfoldable_tm (t : Tm K) : Prop :=
  match t with
  | var _ | cst _ => True
  | coh _ _ s | operation (primitive _) _ _ _ s => unfoldable_sub s
  | operation (sealed_name name) _ _ _ s =>
      unfoldable_sub s /\
      match PositiveMap.find name seals with
      | Some entry => scoped_tm (sub_len K s) (seal_expansion entry)
      | None => True
      end
  end
with unfoldable_sub (s : Sub K) : Prop :=
  match s with
  | sub_empty => True
  | sub_extend r t => unfoldable_sub r /\ unfoldable_tm t
  end.

Fixpoint unfoldable_ty (A : Ty K) : Prop :=
  match A with
  | star => True
  | arr B t u => unfoldable_ty B /\ unfoldable_tm t /\ unfoldable_tm u
  end.

Fixpoint unfold_tm_subst t s (allowed : unfoldable_tm t) {struct t} :
  um (subst_tm K t s) = subst_tm K (um t) (us s)
with unfold_sub_compose r s (allowed : unfoldable_sub r) {struct r} :
  us (compose K r s) = compose K (us r) (us s).
Proof.
  - destruct t as [i|D A r|k|k D ns A r].
    + apply unfold_sub_lookup.
    + cbn [subst_tm unfold_kernel_tm]. f_equal. exact (unfold_sub_compose r s allowed).
    + reflexivity.
    + destruct k as [primitive_name|seal_key]; cbn [subst_tm unfold_kernel_tm unfoldable_tm] in *.
      * f_equal. exact (unfold_sub_compose r s allowed).
      * destruct allowed as [args body]. destruct (PositiveMap.find seal_key seals) as [entry|].
        -- rewrite (unfold_sub_compose r s args). symmetry. apply subst_tm_assoc.
           now rewrite unfold_sub_length.
        -- exact (f_equal (operation (sealed_name seal_key) (uc D) ns (ut A))
             (unfold_sub_compose r s args)).
  - destruct r as [|r t]; [reflexivity|].
    destruct allowed as [prefix term]. cbn [compose unfold_kernel_sub].
    exact (f_equal2 sub_extend (unfold_sub_compose r s prefix) (unfold_tm_subst t s term)).
Qed.

Theorem unfold_ty_subst A s : unfoldable_ty A -> ut (subst_ty A s) = subst_ty (ut A) (us s).
Proof.
  induction A as [|A IH t u]; [reflexivity|].
  intros [base [source target]]. cbn [subst_ty unfold_kernel_ty].
  now rewrite (IH base), (unfold_tm_subst t s source), (unfold_tm_subst u s target).
Qed.

Lemma unfold_sealed_application_typed ms G s key entry :
  PositiveMap.find key seals = Some entry ->
  let head := seal_interface entry in
  dst_tm (operation_parameters head) (uc (operation_arity head))
    (seal_expansion entry) (ut (operation_result head)) ->
  dst_sub ms (uc G) (us s) (uc (operation_arity head)) (operation_parameters head) ->
  dst_tm ms (uc G) (um (apply_kernel (sealed_name key) head s))
    (subst_ty (ut (operation_result head)) (us s)).
Proof.
  intros found head body args.
  cbn [apply_kernel unfold_kernel_tm]. rewrite found.
  exact (marked_substitute_tm kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals)
    (kernel_operation no_seals) (fun _ => I) (operation_parameters head) (uc (operation_arity head))
    (seal_expansion entry) (ut (operation_result head)) body ms (uc G) (us s) args).
Qed.

(* These premises are the interpretation laws for the closed interfaces.
   They concern occurrences in typed derivations, including those under
   coherence heads. The theorem does not assume an ambient context is pure. *)
Record unfolding_laws := {
  unfold_under_sub : forall ms G s D ns A,
    src_sub ms G s D ns -> scoped_ty (len D) A ->
    ut (subst_ty A s) = subst_ty (ut A) (us s);
  unfold_shapes_valid : seal_shapes_agree seals;
  unfold_sub_marks : forall ms G s D ns,
    src_sub ms G s D ns ->
    satisfies_parameters kernel_symbols (kernel_heads no_seals)
      (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) (us s) ns = true;
  unfold_registered_operation : forall ms G name head s,
    kernel_heads seals name = Some head ->
    dst_sub ms (uc G) (us s) (uc (operation_arity head)) (operation_parameters head) ->
    dst_tm ms (uc G) (um (apply_kernel name head s))
      (subst_ty (ut (operation_result head)) (us s))
}.

Context (laws : unfolding_laws).

Fixpoint unfold_kernel_context_typed ms G (typed : src_ctx ms G) {struct typed} :
  dst_ctx ms (uc G)
with unfold_kernel_type_typed ms G A (typed : src_ty ms G A) {struct typed} :
  dst_ty ms (uc G) (ut A)
with unfold_kernel_term_typed ms G t A (typed : src_tm ms G t A) {struct typed} :
  dst_tm ms (uc G) (um t) (ut A)
with unfold_kernel_arguments_typed ms G s D ns (typed : src_sub ms G s D ns) {struct typed} :
  (forall i A, lookup D i = Some A -> scoped_ty i A) ->
  dst_sub ms (uc G) (us s) (uc D) ns.
Proof.
  - destruct typed as [|G A prefix ty]; [constructor|].
    exact (marked_extend kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) (ut A)
      (unfold_kernel_context_typed ms G prefix) (unfold_kernel_type_typed ms G A ty)).
  - destruct typed as [G ctx|G A t u l r].
    + exact (marked_star kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) (unfold_kernel_context_typed ms G ctx)).
    + exact (marked_arr kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) (ut A) (um t) (um u)
        (unfold_kernel_term_typed ms G t A l) (unfold_kernel_term_typed ms G u A r)).
  - destruct typed as [G i A ctx found|G k ctx invalid|
      G D A t u s p ctx ty side args|G k head s registered args].
    + assert (looked_up : lookup (uc G) i = Some (ut A)).
      { exact (eq_trans (unfold_ctx_lookup G i) (f_equal (option_map ut) found)). }
      exact (marked_var kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals)
        (kernel_operation no_seals) ms (uc G) i (ut A) (unfold_kernel_context_typed ms G ctx) looked_up).
    + destruct invalid.
    + pose proof (marked_ty_scope kernel_symbols (kernel_heads seals) (kernel_coherence seals)
        (kernel_operation seals) (fun _ => I) [] D _ ty) as scoped.
      rewrite (unfold_under_sub laws ms G s D [] (arr A t u) args scoped).
      exact (marked_coh kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) (uc D) (ut A) (um t) (um u) (us s) (unfold_pasting D p)
        (unfold_kernel_context_typed [] D ctx)
        (unfold_kernel_type_typed [] D _ ty)
        (unfolding_preserves_gray_side seals (unfold_shapes_valid laws) D A t u side)
        (unfold_kernel_arguments_typed ms G s D [] args
          (marked_context_closed kernel_symbols (kernel_heads seals) (kernel_coherence seals)
            (kernel_operation seals) (fun _ => I) [] D ctx))).
    + rewrite (unfold_under_sub laws ms G s _ _ _ args (operation_result_scoped head)).
      exact (unfold_registered_operation laws ms G k head s registered
        (unfold_kernel_arguments_typed ms G s _ _ args (operation_arity_scoped head))).
  - intros closed. pose proof (unfold_sub_marks laws ms G s D ns typed) as marks_ok.
    destruct typed as [G ns ctx marks|G s D t A ns prefix term marks].
    + exact (marked_nil kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) ns (unfold_kernel_context_typed ms G ctx) marks_ok).
    + refine (marked_cons kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals)
        (kernel_operation no_seals) ms (uc G) (us s) (uc D) (um t) (ut A) ns _ _ marks_ok).
      * exact (unfold_kernel_arguments_typed ms G s D [] prefix
          (closed_context_prefix kernel_symbols D A closed)).
      * pose proof (unfold_under_sub laws ms G s D [] A prefix
          (closed_context_last kernel_symbols D A closed)) as equal.
        exact (eq_rect _ (fun B => dst_tm ms (uc G) (um t) B)
          (unfold_kernel_term_typed ms G t (subst_ty A s) term) _ equal).
Qed.

Theorem kernel_unfold_conservative ms G t A :
  src_tm ms G t A -> dst_tm ms (uc G) (um t) (ut A).
Proof. apply unfold_kernel_term_typed. Qed.
End Unfold.
