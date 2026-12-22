From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia PArith.BinPos FSets.FMapPositive.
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

Definition sealed_expansions_scoped :=
  forall key entry, PositiveMap.find key seals = Some entry ->
    scoped_tm (len (operation_arity (seal_interface entry))) (seal_expansion entry).

Lemma unfoldable_lookup s i :
  unfoldable_sub s -> unfoldable_tm (sub_lookup K s i).
Proof.
  induction s; cbn [sub_lookup unfoldable_sub]; intros ok; [exact I|].
  destruct ok as [prefix term]. now destruct (Nat.eqb i (sub_len K s)); [exact term|apply IHs].
Qed.

Fixpoint substitute_unfoldable_tm t s (source : unfoldable_tm t) (args : unfoldable_sub s) {struct t} :
  unfoldable_tm (subst_tm K t s)
with compose_unfoldable_sub r s (source : unfoldable_sub r) (args : unfoldable_sub s) {struct r} :
  unfoldable_sub (compose K r s).
Proof.
  - destruct t as [i|D A r|name|[name|name] D ns A r]; cbn [subst_tm unfoldable_tm] in *.
    + now apply unfoldable_lookup.
    + exact (compose_unfoldable_sub r s source args).
    + exact I.
    + exact (compose_unfoldable_sub r s source args).
    + destruct source as [source scoped]. rewrite compose_length.
      exact (conj (compose_unfoldable_sub r s source args) scoped).
  - destruct r as [|r t]; cbn [compose unfoldable_sub] in *; [exact I|].
    destruct source as [prefix term].
    exact (conj (compose_unfoldable_sub r s prefix args) (substitute_unfoldable_tm t s term args)).
Qed.

Lemma substitute_unfoldable_ty A s :
  unfoldable_ty A -> unfoldable_sub s -> unfoldable_ty (subst_ty A s).
Proof.
  induction A as [|A IH t u]; [now intros|].
  intros [base [source target]] args. cbn [subst_ty unfoldable_ty].
  exact (conj (IH base args)
    (conj (substitute_unfoldable_tm t s source args) (substitute_unfoldable_tm u s target args))).
Qed.

Definition unfoldable_context (D : Ctx K) :=
  forall i A, lookup D i = Some A -> unfoldable_ty A.

Lemma unfoldable_context_prefix D A : unfoldable_context (extend D A) -> unfoldable_context D.
Proof. intros ready i B found. exact (ready i B (lookup_extend D i B A found)). Qed.

Lemma unfoldable_context_entry D A : unfoldable_context (extend D A) -> unfoldable_ty A.
Proof. intros ready. apply (ready (len D) A). cbn [lookup]. now rewrite Nat.eqb_refl. Qed.

Section Scoped.
Context (scoped_seals : sealed_expansions_scoped).
Context (unfoldable_interface_result : forall name head,
  kernel_heads seals name = Some head -> unfoldable_ty (operation_result head)).

Fixpoint typed_unfoldable_context ms G (typed : src_ctx ms G) {struct typed} :
  unfoldable_context G
with typed_unfoldable_type ms G A (typed : src_ty ms G A) {struct typed} :
  unfoldable_ty A
with typed_unfoldable_result ms G t A (typed : src_tm ms G t A) {struct typed} :
  unfoldable_ty A
with typed_unfoldable_term ms G t A (typed : src_tm ms G t A) {struct typed} :
  unfoldable_tm t
with typed_unfoldable_args ms G s D ns (typed : src_sub ms G s D ns) {struct typed} :
  unfoldable_sub s.
Proof.
  - destruct typed as [|G A prefix ty]; intros i B found; [discriminate|].
    change ((if Nat.eqb i (len G) then Some A else lookup G i) = Some B) in found.
    destruct (Nat.eqb i (len G)) eqn:at_end; try rewrite at_end in found.
    + injection found as <-. exact (typed_unfoldable_type ms G A ty).
    + exact (typed_unfoldable_context ms G prefix i B found).
  - destruct typed as [G ctx|G A t u dt du]; [exact I|].
    exact (conj (typed_unfoldable_result ms G t A dt)
      (conj (typed_unfoldable_term ms G t A dt) (typed_unfoldable_term ms G u A du))).
  - destruct typed as [G i A ctx found|G k ctx valid|
      G D A t u s p ctx ty side args|G k head s registered args].
    + exact (typed_unfoldable_context ms G ctx i A found).
    + destruct valid.
    + apply substitute_unfoldable_ty.
      * exact (typed_unfoldable_type [] D _ ty).
      * exact (typed_unfoldable_args ms G s D [] args).
    + apply substitute_unfoldable_ty.
      * exact (unfoldable_interface_result k head registered).
      * exact (typed_unfoldable_args ms G s _ _ args).
  - destruct typed as [G i A ctx found|G k ctx valid|
      G D A t u s p ctx ty side args|G k head s registered args]; try exact I.
    + exact (typed_unfoldable_args ms G s D [] args).
    + pose proof (typed_unfoldable_args ms G s _ _ args) as s_ok.
      destruct k as [name|key]; [exact s_ok|].
      cbn [unfoldable_tm]. split; [exact s_ok|].
      unfold kernel_heads in registered.
      destruct (PositiveMap.find key seals) as [entry|] eqn:found; [|discriminate].
      injection registered as <-.
      pose proof (proj2 (marked_sub_scope kernel_symbols (kernel_heads seals) (kernel_coherence seals)
        (kernel_operation seals) (fun _ => I) ms G s _ _ args)) as size.
      exact (eq_rect _ (fun n => scoped_tm n (seal_expansion entry))
        (scoped_seals key entry found) _ (eq_sym size)).
  - destruct typed as [G ns ctx marked|G r D t A ns prefix term marked]; [exact I|].
    exact (conj (typed_unfoldable_args ms G r D [] prefix)
      (typed_unfoldable_term ms G t (subst_ty A r) term)).
Qed.

End Scoped.

(* These premises are the interpretation laws for the closed interfaces.
   They concern occurrences in typed derivations, including those under
   coherence heads. The theorem does not assume an ambient context is pure. *)
Record unfolding_laws := {
  unfold_expansions_scoped : sealed_expansions_scoped;
  unfold_interface_context : forall name head,
    kernel_heads seals name = Some head -> unfoldable_context (operation_arity head);
  unfold_interface_result : forall name head,
    kernel_heads seals name = Some head -> unfoldable_ty (operation_result head);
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
  unfoldable_context D ->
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
    + pose proof (typed_unfoldable_type (unfold_expansions_scoped laws)
        (unfold_interface_result laws) [] D _ ty) as allowed.
      pose proof (unfold_ty_subst (arr A t u) s allowed) as result.
      refine (eq_rect _ (fun B => dst_tm ms (uc G) (um (coh D (arr A t u) s)) B) _ _ (eq_sym result)).
      exact (marked_coh kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) (uc D) (ut A) (um t) (um u) (us s) (unfold_pasting D p)
        (unfold_kernel_context_typed [] D ctx)
        (unfold_kernel_type_typed [] D _ ty)
        (unfolding_preserves_gray_side seals (unfold_shapes_valid laws) D A t u side)
        (unfold_kernel_arguments_typed ms G s D [] args
          (typed_unfoldable_context (unfold_expansions_scoped laws)
            (unfold_interface_result laws) [] D ctx))).
    + pose proof (unfold_ty_subst (operation_result head) s
        (unfold_interface_result laws k head registered)) as result.
      refine (eq_rect _ (fun B => dst_tm ms (uc G) (um (apply_kernel k head s)) B) _ _ (eq_sym result)).
      exact (unfold_registered_operation laws ms G k head s registered
        (unfold_kernel_arguments_typed ms G s _ _ args (unfold_interface_context laws k head registered))).
  - intros closed. pose proof (unfold_sub_marks laws ms G s D ns typed) as marks_ok.
    destruct typed as [G ns ctx marks|G s D t A ns prefix term marks].
    + exact (marked_nil kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals) (kernel_operation no_seals) ms (uc G) ns (unfold_kernel_context_typed ms G ctx) marks_ok).
    + refine (marked_cons kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals)
        (kernel_operation no_seals) ms (uc G) (us s) (uc D) (um t) (ut A) ns _ _ marks_ok).
      * exact (unfold_kernel_arguments_typed ms G s D [] prefix
          (unfoldable_context_prefix D A closed)).
      * pose proof (unfold_ty_subst A s (unfoldable_context_entry D A closed)) as equal.
        exact (eq_rect _ (fun B => dst_tm ms (uc G) (um t) B)
          (unfold_kernel_term_typed ms G t (subst_ty A s) term) _ equal).
Qed.

Theorem kernel_unfold_conservative ms G t A :
  src_tm ms G t A -> dst_tm ms (uc G) (um t) (ut A).
Proof. apply unfold_kernel_term_typed. Qed.
End Unfold.

Lemma no_sealed_expansions_scoped : sealed_expansions_scoped no_seals.
Proof.
  unfold sealed_expansions_scoped, no_seals.
  intros name entry absent. rewrite PositiveMap.gempty in absent. discriminate.
Qed.

Theorem registered_expansions_scope seals key head body next :
  sealed_expansions_scoped seals ->
  register_seal seals key head body = Some next ->
  sealed_expansions_scoped next.
Proof.
  intros prior accepted.
  destruct (register_seal_expansion_typed seals key head body next accepted) as [typed _].
  pose proof (marked_tm_scope kernel_symbols (kernel_heads no_seals) (kernel_coherence no_seals)
    (kernel_operation no_seals) (fun _ => I) (operation_parameters head)
    (unfold_kernel_ctx seals (operation_arity head)) _ _ typed) as scoped.
  rewrite (unfold_ctx_length seals) in scoped.
  unfold register_seal in accepted.
  destruct (PositiveMap.find key seals) as [existing|],
    (kernel_shape_tm seals body) as [shape|],
    (kernel_shape_tm no_seals (unfold_kernel_tm seals body)) as [expanded|]; try discriminate.
  destruct (seal_body_ok seals (operation_arity head) (operation_parameters head) body
    (operation_result head) (operation_verdict head) &&
    seal_body_ok no_seals (unfold_kernel_ctx seals (operation_arity head)) (operation_parameters head)
      (unfold_kernel_tm seals body) (unfold_kernel_ty seals (operation_result head)) (operation_verdict head) &&
    eqb_tm kernel_name kernel_name_eqb shape expanded) eqn:registered; try discriminate.
  injection accepted as <-. intros name entry found.
  destruct (Pos.eq_dec key name) as [<-|different].
  - rewrite PositiveMap.gss in found. now injection found as <-.
  - rewrite PositiveMap.gso in found by congruence. exact (prior name entry found).
Qed.
