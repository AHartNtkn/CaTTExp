(* Source supports of typed declarations and structural arguments. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ContractionEndpointClosure ContractionJoining
  ContractionNameSupport ContractionRank NamedScope Presupposition RenamingSyntax ScopeTraversal
  Substitution SubstitutionJudgment TypingScope.

Local Lemma shifted_variable_image m k W x :
  (forall i, In i W -> k + i < m) ->
  (In x (flat_map (fun i => tm_names m (var (k + i))) W) <->
   In x (map (Nat.add k) W)).
Proof.
  intros bounds. split.
  - intros used. apply in_flat_map in used as (i & listed & image).
    apply variable_names in image. destruct image as [<-|[]].
    apply in_map. exact listed.
  - intros used. apply in_map_iff in used as (i & <- & listed).
    apply in_flat_map. exists i. split; [exact listed|].
    apply endpoint_variable_name. now apply bounds.
Qed.

Lemma ty_name_bound n A i : In i (ty_names n A) -> i < n.
Proof. intros used. apply filter_In in used as [listed _]. apply in_seq in listed. lia. Qed.

Lemma tm_name_bound n t i : In i (tm_names n t) -> i < n.
Proof. intros used. apply filter_In in used as [listed _]. apply in_seq in listed. lia. Qed.

Local Lemma weakened_type_names k n A x :
  scoped_ty n A ->
  (In x (ty_names (k + n) (wk_ty k A)) <->
   In x (map (Nat.add k) (ty_names n A))).
Proof.
  intros scope. unfold wk_ty. rewrite ren_ty_as_sub.
  rewrite <- (shifted_variable_image (k + n) k (ty_names n A) x) by
    (intros i used; apply ty_name_bound in used; lia).
  split.
  - exact (names_after_type_substitution _ _ _ _ scope x).
  - exact (type_substitution_uses_image_names _ _ _ _ x).
Qed.

Local Lemma weakened_term_names k n t x :
  scoped_tm n t ->
  (In x (tm_names (k + n) (wk k t)) <->
   In x (map (Nat.add k) (tm_names n t))).
Proof.
  intros scope. unfold wk. rewrite ren_tm_as_sub.
  rewrite <- (shifted_variable_image (k + n) k (tm_names n t) x) by
    (intros i used; apply tm_name_bound in used; lia).
  split.
  - exact (names_after_term_substitution _ _ _ _ scope x).
  - exact (term_substitution_uses_image_names _ _ _ _ x).
Qed.

Lemma type_at_suffix D k i :
  tyat D (k + i) = wk_ty k (tyat (skipn k D) i).
Proof.
  unfold tyat. rewrite nth_error_skipn.
  destruct (nth_error D (k + i)); [|reflexivity].
  rewrite wk_ty_plus. f_equal. lia.
Qed.

Local Lemma weakening_dependency_closed D k W :
  scoped_ctx 0 (skipn k D) ->
  k <= length D ->
  dependency_closed (original_dependencies (skipn k D)) W ->
  dependency_closed (original_dependencies D) (map (Nat.add k) W).
Proof.
  intros scope bound closed x used d dependency.
  apply in_map_iff in used as (i & <- & in_W).
  unfold original_dependencies in dependency. rewrite type_at_suffix in dependency.
  replace (length D) with (k + length (skipn k D)) in dependency by (rewrite length_skipn; lia).
  apply weakened_type_names in dependency; [|now apply tyat_scoped].
  apply in_map_iff in dependency as (j & <- & in_type).
  apply in_map. exact (closed _ in_W _ in_type).
Qed.

Lemma endpoint_support_weakening D k B u x :
  let tail := skipn k D in
  k <= length D ->
  scoped_ty (length tail) B ->
  scoped_tm (length tail) u ->
  (In x (endpoint_support D (wk_ty k B) (wk k u)) <->
   In x (map (Nat.add k) (endpoint_support tail B u))).
Proof.
  intros tail bound base term. unfold endpoint_support.
  replace (length D) with (k + length tail) by (unfold tail; rewrite length_skipn; lia).
  now rewrite map_app, !in_app_iff, weakened_type_names, weakened_term_names.
Qed.

Theorem original_endpoints_closed_from_typed_support Σ D :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  (forall Γ B u, derivable Σ (j_ty Γ B) -> derivable Σ (j_tm Γ u B) ->
    dependency_closed (original_dependencies Γ) (endpoint_support Γ B u)) ->
  original_endpoint_closure D.
Proof.
  intros checked formed support c g B l r declaration.
  unfold tyat in declaration.
  destruct (nth_error D c) as [[|Xs Z|[|] h A t u]|] eqn:looked; try discriminate.
  change (cell Eq h (wk_ty (S c) A) (wk (S c) t) (wk (S c) u) =
    cell Eq g B l r) in declaration.
  injection declaration as <- <- <- <-.
  pose proof (typed_declaration_suffix Σ D c _ formed looked) as typed.
  set (Γ := skipn (S c) D) in *.
  assert (typed_A : derivable Σ (j_ty Γ A)).
  { inversion typed as [? ? rule premises]; subst. inversion rule; subst. exact (Forall_inv premises). }
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ typed) as [left right].
  assert (bound : S c <= length D) by (apply Nat.le_succ_l, nth_error_Some; congruence).
  pose proof (derivable_context_suffix Σ (j_ty Γ A) [] Γ typed_A (or_introl eq_refl)) as ctx.
  pose proof (checked_context_scope Σ checked Γ ctx) as ctx_scope.
  destruct (checked_type_scope Σ checked Γ A typed_A) as [_ base_scope].
  assert (transfer : forall v, derivable Σ (j_tm Γ v A) ->
    dependency_closed (original_dependencies D) (endpoint_support D (wk_ty (S c) A) (wk (S c) v))).
  { intros v typed_v x has_x dep depends.
    destruct (checked_term_scope Σ checked Γ v A typed_v) as [_ [term_scope _]].
    apply (Logic.proj2 (endpoint_support_weakening D (S c) A v dep bound base_scope term_scope)).
    apply (weakening_dependency_closed D (S c) _ ctx_scope bound (support _ _ _ typed_A typed_v) x);
      [|exact depends].
    exact (Logic.proj1 (endpoint_support_weakening D (S c) A v x bound base_scope term_scope) has_x). }
  now split; apply transfer.
Qed.

Definition typed_term_support Γ t A :=
  dependency_closed (original_dependencies Γ) (endpoint_support Γ A t).

Definition typed_type_support Γ A :=
  dependency_closed (original_dependencies Γ) (ty_names (length Γ) A).

Definition typed_context_support Γ :=
  forall x, x < length Γ -> typed_type_support Γ (tyat Γ x).

Definition argument_names n (s : list tm) := flat_map (tm_names n) s.

Definition ambient_type_names n k A :=
  flat_map (fun i => if i <? k then [] else [i - k]) (ty_names (k + n) A).

Fixpoint ambient_context_names n Δ :=
  match Δ with [] => []
  | A :: Δ' => ambient_type_names n (length Δ') A ++ ambient_context_names n Δ'
  end.

Definition typed_argument_support Γ s Δ :=
  scoped_ctx (length Γ) Δ ->
  forall W,
    dependency_closed (original_dependencies Γ) W ->
    List.incl (ambient_context_names (length Γ) Δ) W ->
    dependency_closed (original_dependencies Γ) (W ++ argument_names (length Γ) s).

Lemma dependency_closed_extend deps W V U :
  dependency_closed deps W ->
  dependency_closed deps (V ++ U) ->
  List.incl V W ->
  dependency_closed deps (W ++ U).
Proof.
  intros closed_W closed_pair included x present y depends.
  apply in_app_or in present as [in_W|in_U].
  - apply in_or_app. left. exact (closed_W _ in_W _ depends).
  - destruct (in_app_or _ _ _ (closed_pair x (in_or_app _ _ _ (or_intror in_U)) y depends))
      as [in_V|in_U'];
      apply in_or_app; [left; exact (included _ in_V)|now right].
Qed.

Lemma instantiation_support n s A :
  scoped_ty (length s + n) A ->
  List.incl (ty_names n (A[^ s])) (argument_names n s ++ ambient_type_names n (length s) A).
Proof.
  intros scope x used.
  apply (names_after_type_substitution (length s + n)) in used; [|exact scope].
  apply in_flat_map in used as (i & at_i & image).
  unfold at_ in image. destruct (Nat.lt_ge_cases i (length s)) as [bound|outside].
  - apply in_or_app. left. apply in_flat_map. exists (nth i s (var (i - length s))).
    split; [now apply nth_In|exact image].
  - rewrite nth_overflow in image by exact outside.
    apply variable_names in image. destruct image as [<-|[]].
    apply in_or_app. right. apply in_flat_map. exists i. split; [exact at_i|].
    now rewrite (Logic.proj2 (Nat.ltb_ge _ _) outside); left.
Qed.

Lemma typed_argument_support_cons Γ s Δ t A :
  length s = length Δ ->
  typed_argument_support Γ s Δ ->
  typed_term_support Γ t (A[^ s]) ->
  typed_argument_support Γ (t :: s) (A :: Δ).
Proof.
  intros width tail head [scope_A scope_Δ] W closed_W included.
  assert (tail_closed : dependency_closed (original_dependencies Γ) (W ++ argument_names (length Γ) s)).
  { apply tail; try assumption. intros x used. apply included. apply in_or_app. now right. }
  assert (head_type_support : List.incl (ty_names (length Γ) (A[^ s])) (W ++ argument_names (length Γ) s)).
  { intros x used. apply instantiation_support in used; [|now rewrite width].
    apply in_app_or in used as [in_args|external].
    - apply in_or_app. now right.
    - apply in_or_app. left. apply included. apply in_or_app. left. now rewrite <- width. }
  pose proof (dependency_closed_extend _ _ _ _ tail_closed head head_type_support) as closed.
  intros x used y depends. cbn [argument_names flat_map] in used |- *.
  repeat rewrite in_app_iff in used |- *.
  assert (inside : In x ((W ++ argument_names (length Γ) s) ++ tm_names (length Γ) t)).
  { repeat rewrite in_app_iff. tauto. }
  pose proof (closed x inside y depends) as found.
  repeat rewrite in_app_iff in found. tauto.
Qed.

Local Lemma ambient_names_closed_ctx n Δ :
  scoped_ctx 0 Δ -> ambient_context_names n Δ = [].
Proof.
  induction Δ as [|A Δ IH]; [reflexivity|].
  intros [scope_A scope_Δ]. cbn [ambient_context_names].
  rewrite IH by exact scope_Δ. rewrite app_nil_r.
  unfold ambient_type_names.
  destruct (flat_map _ _) as [|i indices] eqn:names; [reflexivity|exfalso].
  assert (used : In i (flat_map (fun j => if j <? length Δ then [] else [j - length Δ])
      (ty_names (length Δ + n) A))) by (rewrite names; now left).
  apply in_flat_map in used as (j & name & external).
  destruct (j <? length Δ) eqn:bound; [exact external|].
  apply Nat.ltb_ge in bound.
  assert (within : j < length Δ + n) by exact (ty_name_bound _ _ _ name).
  apply (Logic.proj2 (ty_name_detection (length Δ + n) A j within)); [|exact name].
  transitivity (sub_ty var A); [|now apply sub_ty_identity].
  apply (substitute_agree_on_ty_names (length Δ)).
  - now rewrite Nat.add_0_r in scope_A.
  - intros i' earlier. change (omit_name j i' = var i'). unfold omit_name.
    pose proof (ty_name_bound (length Δ) A i' earlier) as earlier_range.
    now rewrite (Logic.proj2 (Nat.eqb_neq i' j) ltac:(lia)).
Qed.

Local Lemma weaken_scoped_context n m Δ :
  n <= m -> scoped_ctx n Δ -> scoped_ctx m Δ.
Proof.
  intros le. induction Δ as [|A Δ IH]; [exact (fun _ => I)|].
  intros [head tail]. split; [|now apply IH].
  eapply scoped_ty_weaken_depth; [|exact head]. lia.
Qed.

Local Lemma typed_argument_names_closed Γ s Δ :
  scoped_ctx 0 Δ ->
  typed_argument_support Γ s Δ ->
  dependency_closed (original_dependencies Γ) (argument_names (length Γ) s).
Proof.
  intros scope args.
  pose proof (ambient_names_closed_ctx (length Γ) Δ scope) as none.
  apply (args (weaken_scoped_context 0 (length Γ) Δ (Nat.le_0_l _) scope) []);
    [now intros x []|now rewrite none].
Qed.

Lemma argument_name_detection n s x :
  x < n ->
  (~ In x (argument_names n s) <-> sub_args (omit_name x) s = s).
Proof.
  intro within. induction s as [|t s IH]; [split; [reflexivity|tauto]|].
  cbn [sub_args map argument_names flat_map].
  rewrite in_app_iff.
  split.
  - intros not_used. f_equal.
    + apply (Logic.proj1 (tm_name_detection n t x within)). tauto.
    + apply (Logic.proj1 IH). tauto.
  - intros equal. injection equal as head tail. intros [used|used].
    + exact (Logic.proj2 (tm_name_detection n t x within) head used).
    + exact (Logic.proj2 IH tail used).
Qed.

Lemma argument_name_bound n s x : In x (argument_names n s) -> x < n.
Proof. intros used. apply in_flat_map in used as (t & _ & image). exact (tm_name_bound _ _ _ image). Qed.

Lemma coherence_names n T A s x :
  In x (tm_names n (coh T A s)) <-> In x (argument_names n s).
Proof.
  split.
  - intros used. destruct (in_dec Nat.eq_dec x (argument_names n s)) as [here|not_here]; [exact here|].
    exfalso. pose proof (tm_name_bound _ _ _ used) as within.
    apply (Logic.proj2 (tm_name_detection n (coh T A s) x within)); [|exact used].
    change (coh T A (sub_args (omit_name x) s) = coh T A s).
    now rewrite (Logic.proj1 (argument_name_detection n s x within) not_here).
  - intros used. destruct (in_dec Nat.eq_dec x (tm_names n (coh T A s))) as [here|not_here]; [exact here|].
    exfalso. pose proof (argument_name_bound _ _ _ used) as within.
    pose proof (Logic.proj1 (tm_name_detection n (coh T A s) x within) not_here) as fixed.
    change (coh T A (sub_args (omit_name x) s) = coh T A s) in fixed.
    injection fixed as args. exact (Logic.proj2 (argument_name_detection _ _ _ within) args used).
Qed.

Lemma operation_names n h s x :
  In x (tm_names n (op h s)) <-> In x (argument_names n s).
Proof.
  split.
  - intros used. destruct (in_dec Nat.eq_dec x (argument_names n s)) as [here|not_here]; [exact here|].
    exfalso. pose proof (tm_name_bound _ _ _ used) as within.
    apply (Logic.proj2 (tm_name_detection n (op h s) x within)); [|exact used].
    change (op h (sub_args (omit_name x) s) = op h s).
    now rewrite (Logic.proj1 (argument_name_detection n s x within) not_here).
  - intros used. destruct (in_dec Nat.eq_dec x (tm_names n (op h s))) as [here|not_here]; [exact here|].
    exfalso. pose proof (argument_name_bound _ _ _ used) as within.
    pose proof (Logic.proj1 (tm_name_detection n (op h s) x within) not_here) as fixed.
    change (op h (sub_args (omit_name x) s) = op h s) in fixed.
    injection fixed as args. exact (Logic.proj2 (argument_name_detection _ _ _ within) args used).
Qed.

Local Lemma closed_instantiation_names n s A :
  scoped_ty (length s) A ->
  List.incl (ty_names n (A[^ s])) (argument_names n s).
Proof.
  intros scope x used.
  apply (names_after_type_substitution (length s)) in used; [|exact scope].
  apply in_flat_map in used as (i & name & occurs).
  apply in_flat_map. exists (at_ s i). split; [|exact occurs].
  unfold at_. apply nth_In. exact (ty_name_bound _ _ _ name).
Qed.

Lemma full_application_support Γ T s A t :
  scoped_ctx 0 T ->
  length s = length T ->
  scoped_ty (length T) A ->
  typed_argument_support Γ s T ->
  (forall x, In x (tm_names (length Γ) t) <-> In x (argument_names (length Γ) s)) ->
  typed_term_support Γ t (A[^ s]).
Proof.
  intros scope width annotation arguments only_args x used dep depends.
  assert (in_args : In x (argument_names (length Γ) s)).
  { apply in_app_or in used as [type_support|term_support].
    - apply (closed_instantiation_names (length Γ) s A ltac:(now rewrite width) x type_support).
    - exact (Logic.proj1 (only_args _) term_support). }
  apply in_or_app. right. apply (Logic.proj2 (only_args _)).
  exact (typed_argument_names_closed _ _ _ scope arguments _ in_args _ depends).
Qed.

Lemma dependency_closed_equiv deps L R :
  (forall x, In x L <-> In x R) ->
  dependency_closed deps L -> dependency_closed deps R.
Proof.
  intros same closed x in_R dep depends.
  apply (Logic.proj1 (same dep)).
  exact (closed x (Logic.proj2 (same x) in_R) dep depends).
Qed.

Lemma dependency_closed_union deps names others :
  dependency_closed deps names -> dependency_closed deps others ->
  dependency_closed deps (names ++ others).
Proof.
  intros first second x has_x dep depends. apply in_app_or in has_x as [in_first|in_second].
  - apply in_or_app. left. exact (first _ in_first _ depends).
  - apply in_or_app. right. exact (second _ in_second _ depends).
Qed.

Local Lemma star_names_empty n : ty_names n star = [].
Proof. unfold ty_names. induction (seq 0 n) as [|i indices IH]; [reflexivity|exact IH]. Qed.

Lemma cell_support n k g A t u x :
  In x (ty_names n (cell k g A t u)) <->
  In x (ty_names n A ++ tm_names n t ++ tm_names n u).
Proof.
  repeat rewrite in_app_iff.
  destruct (in_dec Nat.eq_dec x (ty_names n (cell k g A t u))) as [has|missing].
  - split; [|trivial]. intros _.
    destruct (in_dec Nat.eq_dec x (ty_names n A)) as [base|no_base]; [now left|].
    destruct (in_dec Nat.eq_dec x (tm_names n t)) as [source|no_source]; [now right; left|].
    destruct (in_dec Nat.eq_dec x (tm_names n u)) as [target|no_target]; [now right; right|].
    exfalso. pose proof (ty_name_bound _ _ _ has) as within.
    apply (Logic.proj2 (ty_name_detection n (cell k g A t u) x within)); [|exact has].
    change (cell k g (sub_ty (omit_name x) A) (sub (omit_name x) t) (sub (omit_name x) u) =
      cell k g A t u).
    now rewrite (Logic.proj1 (ty_name_detection _ _ _ within) no_base),
      (Logic.proj1 (tm_name_detection _ _ _ within) no_source),
      (Logic.proj1 (tm_name_detection _ _ _ within) no_target).
  - split; [tauto|]. intros relevant.
    assert (within : x < n).
    { destruct relevant as [used|[used|used]].
      - exact (ty_name_bound _ _ _ used).
      - exact (tm_name_bound _ _ _ used).
      - exact (tm_name_bound _ _ _ used). }
    pose proof (Logic.proj1 (ty_name_detection n (cell k g A t u) x within) missing) as fixed.
    change (cell k g (sub_ty (omit_name x) A) (sub (omit_name x) t) (sub (omit_name x) u) =
      cell k g A t u) in fixed.
    injection fixed as base source target. exfalso.
    destruct relevant as [used|[used|used]].
    + exact (Logic.proj2 (ty_name_detection n A x within) base used).
    + exact (Logic.proj2 (tm_name_detection n _ x within) source used).
    + exact (Logic.proj2 (tm_name_detection n _ x within) target used).
Qed.

Lemma maps_support n Xs Z x :
  In x (ty_names n (maps Xs Z)) <-> In x (argument_names n (Z :: Xs)).
Proof.
  split.
  - intros has. destruct (in_dec Nat.eq_dec x (argument_names n (Z :: Xs))) as [inside|missing]; [exact inside|].
    exfalso. pose proof (ty_name_bound _ _ _ has) as within.
    apply (Logic.proj2 (ty_name_detection n (maps Xs Z) x within)); [|exact has].
    pose proof (Logic.proj1 (argument_name_detection n _ x within) missing) as fixed.
    change (sub (omit_name x) Z :: sub_args (omit_name x) Xs = Z :: Xs) in fixed.
    injection fixed as target inputs.
    change (maps (sub_args (omit_name x) Xs) (sub (omit_name x) Z) = maps Xs Z).
    now rewrite inputs, target.
  - intros has. destruct (in_dec Nat.eq_dec x (ty_names n (maps Xs Z))) as [inside|missing]; [exact inside|].
    exfalso. pose proof (argument_name_bound _ _ _ has) as within.
    apply (Logic.proj2 (argument_name_detection n (Z :: Xs) x within)); [|exact has].
    pose proof (Logic.proj1 (ty_name_detection n (maps Xs Z) x within) missing) as fixed.
    change (maps (sub_args (omit_name x) Xs) (sub (omit_name x) Z) = maps Xs Z) in fixed.
    injection fixed as inputs target.
    change (sub (omit_name x) Z :: sub_args (omit_name x) Xs = Z :: Xs).
    now rewrite inputs, target.
Qed.

Lemma typed_cell_support Γ k g A t u :
  typed_term_support Γ t A ->
  typed_term_support Γ u A ->
  typed_type_support Γ (cell k g A t u).
Proof.
  intros left right.
  eapply dependency_closed_equiv with (L := endpoint_support Γ A t ++ endpoint_support Γ A u).
  - intros x. unfold endpoint_support. rewrite cell_support, !in_app_iff. tauto.
  - exact (dependency_closed_union _ _ _ left right).
Qed.

Lemma typed_maps_support Γ Xs Z :
  Forall (fun t => typed_term_support Γ t star) (Z :: Xs) ->
  typed_type_support Γ (maps Xs Z).
Proof.
  intros typings. eapply dependency_closed_equiv with (L := argument_names (length Γ) (Z :: Xs));
    [intros x; symmetry; apply maps_support|].
  induction typings as [|t ts head rest IH].
  - intros x [].
  - cbn [argument_names flat_map]. apply dependency_closed_union; [|exact IH].
    unfold typed_term_support, endpoint_support in head. now rewrite star_names_empty in head.
Qed.

Lemma typed_variable_support Γ x :
  typed_context_support Γ ->
  typed_term_support Γ (var x) (tyat Γ x).
Proof.
  intros ctx i used j depends.
  apply in_app_or in used as [type_support|term_support].
  - assert (in_range : x < length Γ).
    { unfold tyat in type_support. destruct (nth_error Γ x) eqn:found.
      - apply nth_error_Some. congruence.
      - now rewrite star_names_empty in type_support. }
    apply in_or_app. left. exact (ctx x in_range _ type_support _ depends).
  - apply variable_names in term_support. destruct term_support as [->|[]].
    now apply in_or_app; left.
Qed.


Lemma typed_context_support_cons Γ A :
  scoped_ctx 0 Γ ->
  typed_context_support Γ ->
  scoped_ty (length Γ) A ->
  typed_type_support Γ A ->
  typed_context_support (A :: Γ).
Proof.
  intros scope context a_scope closed.
  assert (lift_support : forall B, scoped_ty (length Γ) B -> typed_type_support Γ B ->
    typed_type_support (A :: Γ) (wk_ty 1 B)).
  { intros B base support.
    eapply dependency_closed_equiv with (L := map (Nat.add 1) (ty_names (length Γ) B)).
    - intro x. symmetry. exact (weakened_type_names 1 (length Γ) B x base).
    - apply (weakening_dependency_closed (A :: Γ) 1); [exact scope|cbn [length]; lia|exact support]. }
  intros [|x] within.
  - exact (lift_support A a_scope closed).
  - change (S x) with (1 + x).
    rewrite type_at_suffix. cbn [skipn].
    apply lift_support.
    + now apply tyat_scoped.
    + apply context. cbn [length] in within. lia.
Qed.

Definition natural_premise_support J :=
  match J with
  | j_tm Ω t A => typed_term_support Ω t A
  | _ => True
  end.

Definition derivation_support J :=
  match J with
  | j_ctx Γ => typed_context_support Γ
  | j_ty Γ A => typed_type_support Γ A
  | j_tm Γ t A => typed_term_support Γ t A
  | j_args Γ s Δ => typed_argument_support Γ s Δ
  | j_sub Γ s Δ => typed_argument_support Γ s Δ
  | j_side _ => True
  | j_natural Γ P C D =>
      displayed_natural P C D /\ Forall natural_premise_support (natural_data_ok Γ D)
  end.

Lemma ambient_type_name_membership n k A x :
  In x (ambient_type_names n k A) <-> In (k + x) (ty_names (k + n) A).
Proof.
  unfold ambient_type_names. split.
  - intros used. apply in_flat_map in used as (i & type_name & visible).
    destruct (i <? k) eqn:order; [contradiction|].
    destruct visible as [<-|[]]. apply Nat.ltb_ge in order.
    now replace (k + (i - k)) with i by lia.
  - intros used. apply in_flat_map. exists (k + x). split; [exact used|].
    rewrite (Logic.proj2 (Nat.ltb_ge (k + x) k) ltac:(lia)).
    replace (k + x - k) with x by lia. now left.
Qed.

Local Lemma omission_under_binder k x i : up_sub k (omit_name x) i = omit_name (k + x) i.
Proof.
  unfold up_sub, omit_name. destruct (i <? k) eqn:position.
  - apply Nat.ltb_lt in position. now rewrite (Logic.proj2 (Nat.eqb_neq i (k + x)) ltac:(lia)).
  - apply Nat.ltb_ge in position. destruct (i - k =? x) eqn:outside.
    + apply Nat.eqb_eq in outside. rewrite (Logic.proj2 (Nat.eqb_eq i (k + x)) ltac:(lia)).
      reflexivity.
    + apply Nat.eqb_neq in outside.
      rewrite (Logic.proj2 (Nat.eqb_neq i (k + x)) ltac:(lia)).
      change (var (k + (i - k)) = var i). f_equal. lia.
Qed.

Lemma ambient_type_name_detection n k A x :
  x < n ->
  (~ In x (ambient_type_names n k A) <-> sub_ty (up_sub k (omit_name x)) A = A).
Proof.
  intros within. rewrite ambient_type_name_membership.
  rewrite (sub_ty_ext _ _ _ (omission_under_binder k x)).
  apply ty_name_detection. lia.
Qed.

Lemma ambient_context_name_detection n Δ x :
  x < n ->
  (~ In x (ambient_context_names n Δ) <-> sub_ctx (omit_name x) Δ = Δ).
Proof.
  intros within. induction Δ as [|A Δ IH]; [split; [reflexivity|tauto]|].
  cbn [ambient_context_names sub_ctx]. rewrite in_app_iff.
  split.
  - intros absent. f_equal.
    + apply (Logic.proj1 (ambient_type_name_detection n (length Δ) A x within)). tauto.
    + apply (Logic.proj1 IH). tauto.
  - intros equal. injection equal as head tail.
    intros [used|used].
    + exact (Logic.proj2 (ambient_type_name_detection n (length Δ) A x within) head used).
    + exact (Logic.proj2 IH tail used).
Qed.

Lemma ambient_type_support Γ Δ A :
  scoped_ctx 0 Γ ->
  typed_type_support (Δ ++ Γ) A ->
  dependency_closed (original_dependencies Γ) (ambient_type_names (length Γ) (length Δ) A).
Proof.
  intros scope support x occurs d depends.
  apply ambient_type_name_membership in occurs. apply ambient_type_name_membership.
  rewrite <- length_app in occurs |- *.
  apply (support _ occurs).
  unfold original_dependencies.
  rewrite length_app, type_at_suffix, skipn_app, Nat.sub_diag.
  rewrite skipn_all. cbn [app skipn].
  apply (Logic.proj2 (weakened_type_names _ _ _ _ (tyat_scoped Γ x scope))).
  now apply in_map.
Qed.
