From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GrayMarks GrayMarksSubst
  CoreOperations CoreOperationScope CoreOperationMarks.
Import ListNotations.

Section Substitution.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (heads : K -> option (operation_interface K)).
Context (coh_case op_case : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Local Notation mctx := (marked_ctx sig heads coh_case op_case).
Local Notation mty := (marked_ty sig heads coh_case op_case).
Local Notation mtm := (marked_tm sig heads coh_case op_case).
Local Notation msub := (marked_sub sig heads coh_case op_case).
Local Notation observe := (marked_judge sig heads coh_case op_case).
Local Notation observe_sub := (marked_judge_sub sig heads coh_case op_case).
Local Notation requirement := (satisfies_mark sig heads coh_case op_case).
Local Notation parameters := (satisfies_parameters sig heads coh_case op_case).
Hypothesis closed_constants : forall k, scoped_ty 0 (const_ty sig k).

Lemma marked_context_closed ms D : mctx ms D -> closed_context sig D.
Proof.
  intros formed i A found.
  exact (marked_lookup_scope sig heads coh_case op_case closed_constants ms D formed i A found).
Qed.

Lemma marked_sub_term ms G s D ns :
  msub ms G s D ns -> forall i, i < sub_len K s ->
  { A : Ty K & mtm ms G (sub_lookup K s i) A }.
Proof.
  intros typed. induction typed as [ms G ns ctx params|ms G s D t A ns prefix IH term params]; intros i bound.
  - cbn [sub_len] in bound. lia.
  - cbn [sub_lookup]. destruct (Nat.eqb i (sub_len K s)) eqn:at_end.
    + now exists (subst_ty A s).
    + apply Nat.eqb_neq in at_end. apply IH. cbn [sub_len] in bound. lia.
Qed.

Lemma marked_parameters_compose ms ms' D r E ns G s :
  msub ms D r E ns -> msub ms' G s D ms ->
  parameters ms' G (compose K r s) ns = true.
Proof.
  intros inner outer.
  pose proof (marked_sub_parameters sig heads coh_case op_case ms D r E ns inner) as old.
  pose proof (marked_sub_parameters sig heads coh_case op_case ms' G s D ms outer) as verified.
  unfold satisfies_parameters. rewrite forallb_forall. intros [i tag] present.
  destruct (parameter_at sig heads coh_case op_case ms D r ns i tag old present) as [bound marked].
  cbn [fst snd]. rewrite compose_length, lookup_compose by exact bound.
  apply andb_true_iff. split; [now apply Nat.ltb_lt|].
  destruct (marked_sub_term ms D r E ns inner i bound) as [A typed].
  destruct (marked_judge_substitute sig heads coh_case op_case closed_constants ms ms' G s D _ A typed outer)
    as [invertible pseudo].
  destruct tag; cbn [satisfies_mark] in *.
  - exact (invertible marked).
  - exact (pseudo marked).
  - now apply (marked_object_subst sig heads coh_case op_case ms ms' G s verified).
  - now apply (marked_object_subst sig heads coh_case op_case ms ms' G s verified).
Qed.

Fixpoint marked_substitute_tm ms D t A (d : mtm ms D t A) {struct d} :
  forall ms' G s, msub ms' G s D ms -> mtm ms' G (subst_tm K t s) (subst_ty A s)
with marked_substitute_sub ms D r E ns (d : msub ms D r E ns) {struct d} :
  closed_context sig E ->
  forall ms' G s, msub ms' G s D ms -> msub ms' G (compose K r s) E ns.
Proof.
  - destruct d as [D i A w found|D name w valid|D E A t u r p w a test args|D name head r found args];
      intros ms' G s sub.
    + exact (marked_lookup_sub sig heads coh_case op_case closed_constants ms' G s D ms sub
        (marked_context_closed ms D w) i A found).
    + cbn [subst_tm]. rewrite (proj1 subst_closed (const_ty sig name) s (closed_constants name)).
      apply marked_cst; [eapply marked_sub_ambient; exact sub|exact valid].
    + cbn [subst_tm].
      assert (scope : scoped_ty (sub_len K r) (arr A t u)).
      { rewrite (proj2 (marked_sub_scope sig heads coh_case op_case closed_constants ms D r E [] args)).
        exact (marked_ty_scope sig heads coh_case op_case closed_constants [] E _ a). }
      rewrite subst_ty_assoc by exact scope.
      exact (marked_coh sig heads coh_case op_case ms' G E A t u (compose K r s) p w a test
        (marked_substitute_sub ms D r E [] args (marked_context_closed [] E w) ms' G s sub)).
    + cbn [subst_tm].
      assert (scope : scoped_ty (sub_len K r) (operation_result head)).
      { rewrite (proj2 (marked_sub_scope sig heads coh_case op_case closed_constants ms D r _ _ args)).
        exact (operation_result_scoped head). }
      rewrite subst_ty_assoc by exact scope.
      exact (marked_operation sig heads coh_case op_case ms' G name head (compose K r s) found
        (marked_substitute_sub ms D r _ _ args (operation_arity_scoped head) ms' G s sub)).
  - intros wE ms' G s sub.
    pose proof (marked_parameters_compose ms ms' D r E ns G s d sub) as composed.
    destruct d as [D ns w marks_ok|D r E t A ns prefix term marks_ok].
    + exact (marked_nil sig heads coh_case op_case ms' G ns
        (marked_sub_ambient sig heads coh_case op_case ms' G s D ms sub) composed).
    + cbn [compose]. apply marked_cons.
      * exact (marked_substitute_sub ms D r E [] prefix (closed_context_prefix sig E A wE) ms' G s sub).
      * rewrite <- subst_ty_assoc.
        -- exact (marked_substitute_tm ms D t (subst_ty A r) term ms' G s sub).
        -- rewrite (proj2 (marked_sub_scope sig heads coh_case op_case closed_constants ms D r E [] prefix)).
           exact (closed_context_last sig E A wE).
      * exact composed.
Qed.

Theorem marked_substitute_ty ms D A (d : mty ms D A) ms' G s :
  msub ms' G s D ms -> mty ms' G (subst_ty A s).
Proof.
  destruct d as [D w|D A t u dt du]; intros ds.
  - apply marked_star. eapply marked_sub_ambient. exact ds.
  - cbn [subst_ty]. apply marked_arr.
    + exact (marked_substitute_tm ms D t A dt ms' G s ds).
    + exact (marked_substitute_tm ms D u A du ms' G s ds).
Qed.

Fixpoint marked_judge_weaken ms G B t (scope : scoped_tm (len G) t) {struct t} :
  observe ms (extend G B) t = observe ms G t
with marked_judges_weaken ms G B s (scope : scoped_sub (len G) s) {struct s} :
  observe_sub ms (extend G B) s = observe_sub ms G s.
Proof.
  - destruct t as [i|D A s|name|name D ns A s]; cbn [marked_judge]; try reflexivity.
    + cbn [judge lookup]. cbn [scoped_tm] in scope.
      assert (test : Nat.eqb i (len G) = false) by (apply Nat.eqb_neq; lia).
      now rewrite test.
    + exact (f_equal (fun args => marked_coherence sig coh_case op_case ms D A args s)
        (marked_judges_weaken ms G B s scope)).
  - destruct s as [|s t]; [reflexivity|].
    destruct scope as [prefix term].
    exact (f_equal2 (fun args last => args ++ [last])
      (marked_judges_weaken ms G B s prefix) (marked_judge_weaken ms G B t term)).
Qed.

Lemma marked_parameters_weaken ms G B s ns :
  scoped_sub (len G) s -> parameters ms G s ns = true ->
  parameters ms (extend G B) s ns = true.
Proof.
  intros scoped verified. unfold satisfies_parameters. rewrite forallb_forall. intros [i tag] present.
  destruct (parameter_at sig heads coh_case op_case ms G s ns i tag verified present) as [bound old].
  apply andb_true_iff. split; [now apply Nat.ltb_lt|].
  pose proof (marked_judge_weaken ms G B _ (scoped_lookup (len G) s i bound scoped)) as same.
  destruct tag; cbn [satisfies_mark] in *; try exact old; now rewrite same.
Qed.

Fixpoint marked_weaken_ty ms G A (d : mty ms G A) {struct d} :
  forall B, mctx ms (extend G B) -> mty ms (extend G B) A
with marked_weaken_tm ms G t A (d : mtm ms G t A) {struct d} :
  forall B, mctx ms (extend G B) -> mtm ms (extend G B) t A
with marked_weaken_sub ms G s D ns (d : msub ms G s D ns) {struct d} :
  forall B, mctx ms (extend G B) -> msub ms (extend G B) s D ns.
Proof.
  - destruct d as [G w|G A t u l r]; intros B extended.
    + now constructor.
    + apply marked_arr; [exact (marked_weaken_tm ms G t A l B extended)|
                         exact (marked_weaken_tm ms G u A r B extended)].
  - destruct d as [G i A w found|G name w valid|G D A t u s p w a test args|G name head s found args];
      intros B extended.
    + apply marked_var; [exact extended|now apply lookup_extend].
    + now apply marked_cst.
    + apply marked_coh; try assumption. exact (marked_weaken_sub ms G s D [] args B extended).
    + apply marked_operation; [exact found|]. exact (marked_weaken_sub ms G s _ _ args B extended).
  - intros B extended.
    pose proof (proj1 (marked_sub_scope sig heads coh_case op_case closed_constants ms G s D ns d)) as scope.
    pose proof (marked_sub_parameters sig heads coh_case op_case ms G s D ns d) as marks_ok.
    pose proof (marked_parameters_weaken ms G B s ns scope marks_ok) as preserved.
    destruct d as [G ns w verified|G r D t A ns prefix term verified].
    + now apply marked_nil.
    + apply marked_cons; [exact (marked_weaken_sub ms G r D [] prefix B extended)|
                         exact (marked_weaken_tm ms G t _ term B extended)|exact preserved].
Qed.

End Substitution.
