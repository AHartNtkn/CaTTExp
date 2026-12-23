From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia PArith.BinPos.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  DerivedWithBase Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing.
Import ListNotations.

(* Weakening, monotonicity in the marks and substitution, for every table of
   formers. No former has an obligation here. *)
Section Scoping.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).
Local Notation head := (head (rule_of kit)).
Local Notation observe := (kernel_judge sig kit).
Local Notation observes := (kernel_judges sig kit).
Local Notation satisfies := (satisfies_marks sig kit).
Local Notation requirement := (satisfies_mark sig kit).
Local Notation premises_at := (premises_at sig kit).
Local Notation world_le := (world_le sig kit).
Local Notation room := (room sig).
Local Notation okctx := (ok_ctx sig kit).
Local Notation okty := (ok_ty sig kit).
Local Notation oktm := (ok_tm sig kit).
Local Notation oksub := (ok_sub sig kit).
Local Notation okpremises := (ok_premises sig kit).

(* Scope *)
Fixpoint ok_lookup_scope w G (d : okctx w G) i A
    (found : lookup G i = Some A) {struct d} : scoped_ty i A
with ok_ty_scope w G A (d : okty w G A) {struct d} : scoped_ty (len G) A
with ok_tm_scope w G t A (d : oktm w G t A) {struct d} : scoped_tm (len G) t /\ scoped_ty (len G) A
with ok_sub_scope w G s D ns (d : oksub w G s D ns) {struct d} :
    scoped_sub (len G) s /\ sub_len K s = len D.
Proof.
  - destruct d as [|G B wf b]; [discriminate|]. cbn [lookup] in found.
    destruct (Nat.eqb i (len G)) eqn:test.
    + apply Nat.eqb_eq in test. subst i. injection found as <-. exact (ok_ty_scope w G B b).
    + exact (ok_lookup_scope w G wf i A found).
  - destruct d as [G wf|G A t u dt du]; [exact I|].
    destruct (ok_tm_scope w G t A dt), (ok_tm_scope w G u A du). now repeat split.
  - destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs].
    + pose proof (lookup_bound G i A found) as bound. split; [exact bound|].
      exact (proj1 (scoped_mono i (len G)) A (ok_lookup_scope w G wf i A found) ltac:(lia)).
    + destruct (ok_sub_scope w G s D [] ds) as [scope len_s]. split; [exact scope|].
      apply (proj1 (subst_scoped (len G) s scope)). rewrite len_s.
      exact (ok_ty_scope (top sig [] (len D)) D (arr A t u) a).
    + destruct (ok_sub_scope w G s _ _ ds) as [scope len_s]. split; [exact scope|].
      apply (proj1 (subst_scoped (len G) s scope)). rewrite len_s.
      now apply (head_scope (rule_of kit) k ix r).
  - destruct d as [G ns wf marked|G s D t A ns ds dt marked]; [now split|].
    destruct (ok_sub_scope w G s D [] ds) as [scope len_s].
    split; [exact (conj scope (proj1 (ok_tm_scope w G t _ dt)))|].
    cbn [sub_len len]. now rewrite len_s.
Qed.

Lemma ok_ctx_closed w G : okctx w G -> closed_context G.
Proof. intros wf i A. now apply (ok_lookup_scope w G). Qed.

Lemma parameters_bound w G s k ix r :
  head k ix = Some r -> oksub w G s (arity r) (arity_marks r) -> parameters r <= sub_len K s.
Proof.
  intros found ds. rewrite (proj2 (ok_sub_scope _ _ _ _ _ ds)).
  now apply (head_scope (rule_of kit) k ix r).
Qed.

Lemma ok_lookup_sub w G s D ns (ds : oksub w G s D ns) : closed_context D ->
  forall i A, lookup D i = Some A -> oktm w G (sub_lookup K s i) (subst_ty A s).
Proof.
  induction ds as [w G ns wf marked|w G s D t B ns ds IH dt marked]; intros closed i A found; [discriminate|].
  cbn [lookup] in found. cbn [sub_lookup].
  pose proof (closed_context_prefix D B closed) as prefix.
  rewrite (proj2 (ok_sub_scope w G s D [] ds)).
  assert (bound : i <= len D).
  { destruct (Nat.eqb i (len D)) eqn:test; [apply Nat.eqb_eq in test; lia|].
    pose proof (lookup_bound D i A found). lia. }
  destruct (Nat.eqb i (len D)) eqn:test.
  - injection found as <-. rewrite subst_ty_extend; [exact dt|].
    rewrite (proj2 (ok_sub_scope w G s D [] ds)). exact (closed_context_last D B closed).
  - rewrite subst_ty_extend; [exact (IH prefix i A found)|].
    rewrite (proj2 (ok_sub_scope w G s D [] ds)).
    exact (proj1 (scoped_mono i (len D)) A (prefix i A found) bound).
Qed.

Lemma ok_sub_term w G s D ns : oksub w G s D ns -> forall i, i < sub_len K s ->
  { A : Ty K & oktm w G (sub_lookup K s i) A }.
Proof.
  intros typed. induction typed as [w G ns wf marked|w G s D t A ns prefix IH term marked]; intros i bound.
  - cbn [sub_len] in bound. lia.
  - cbn [sub_lookup]. destruct (Nat.eqb i (sub_len K s)) eqn:last; [now exists (subst_ty A s)|].
    apply Nat.eqb_neq in last. apply IH. cbn [sub_len] in bound. lia.
Qed.

Lemma scoped_room w (G : Ctx K) (s : Sub K) : len G <= room w -> scoped_sub (len G) s -> scoped_sub (room w) s.
Proof. intros fits scope. now apply (scoped_mono (len G)). Qed.

Lemma premises_at_room w G s k ix r :
  head k ix = Some r -> oksub w G s (arity r) (arity_marks r) -> parameters r <= room (premises_at w G s r).
Proof.
  intros found ds. unfold Typing.premises_at, argument_world, Worlds.room. cbn [values].
  rewrite compose_length. exact (parameters_bound w G s k ix r found ds).
Qed.

Lemma premise_room p env ns D : len D <= room (premise_world sig p env ns D).
Proof. unfold premise_world, viewed, Worlds.room. cbn [values]. now rewrite view_len. Qed.

(* A world for the context G *)
Definition fitting w (G : Ctx K) := len G <= room w /\ scoped_sub (size w) (values w).
Lemma fitting_top ms (G : Ctx K) : fitting (top sig ms (len G)) G.
Proof. split; [unfold Worlds.room; cbn [top values]; now rewrite id_sub_len|now apply id_sub_scoped]. Qed.

End Scoping.

(* From one kernel to a larger one. The evidence may differ: a substituted
   derivation needs substituted evidence. *)
Section Metatheory.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit kit' : formers K) (grows : kernel_le sig kit kit') (stable : hook_stable (hook kit')).
Local Notation head := (head (rule_of kit)).
Local Notation observe := (kernel_judge sig kit).
Local Notation observes := (kernel_judges sig kit).
Local Notation observe' := (kernel_judge sig kit').
Local Notation observes' := (kernel_judges sig kit').
Local Notation satisfies := (satisfies_marks sig kit).
Local Notation satisfies' := (satisfies_marks sig kit').
Local Notation requirement := (satisfies_mark sig kit).
Local Notation requirement' := (satisfies_mark sig kit').
Local Notation premises_at := (premises_at sig kit).
Local Notation premises_at' := (Typing.premises_at sig kit').
Local Notation world_le := (world_le sig kit').
Local Notation room := (room sig).
Local Notation okctx := (ok_ctx sig kit).
Local Notation okty := (ok_ty sig kit).
Local Notation oktm := (ok_tm sig kit).
Local Notation oksub := (ok_sub sig kit).
Local Notation okpremises := (ok_premises sig kit).
Local Notation okctx' := (ok_ctx sig kit').
Local Notation okty' := (ok_ty sig kit').
Local Notation oktm' := (ok_tm sig kit').
Local Notation oksub' := (ok_sub sig kit').
Local Notation okpremises' := (ok_premises sig kit').
Local Notation ok_sub_scope := (ok_sub_scope sig kit).
Local Notation ok_ty_scope := (ok_ty_scope sig kit).
Local Notation ok_ctx_closed := (ok_ctx_closed sig kit).
Local Notation parameters_bound := (parameters_bound sig kit).
Local Notation premises_at_room := (premises_at_room sig kit).
Local Notation premise_room := (premise_room sig).
Local Notation scoped_room := (scoped_room sig).
Local Notation ok_sub_term := (ok_sub_term sig kit).
Local Notation fitting := (fitting sig).

(* A larger kernel and a stronger world: the same derivations. Terms are read in worlds that have
   room for their variables. *)
Lemma requirement_mono w w' G t tag : world_le w w' ->
  requirement w G t tag = true -> requirement' w' G t tag = true.
Proof.
  intros le. destruct (proj1 (proj2 (judge_mono sig kit kit' grows stable)) t w w' G le) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|
    exact (object_ok_le sig kit kit' w w' (fun t => t) grade t (objects_mono sig kit kit' grows stable w w' le))| |].
  - cbn [satisfies_mark]. destruct t; cbn [scheme_ok]; try discriminate.
    exact (granted_mono _ _ _ (scheme name) (given_le _ _ _ _ le)).
  - cbn [satisfies_mark]. destruct t; cbn [mix_ok]; try discriminate.
    exact (granted_mono _ _ _ (mix lo gap hi) (given_le _ _ _ _ le)).
Qed.

Lemma requirements_mono w w' G t tags : world_le w w' ->
  forallb (requirement w G t) tags = true -> forallb (requirement' w' G t) tags = true.
Proof. intros le. rewrite !forallb_forall. intros all tag present. eauto using requirement_mono. Qed.

Lemma satisfies_mono w w' G s ks : world_le w w' ->
  satisfies w G s ks = true -> satisfies' w' G s ks = true.
Proof.
  intros le. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. exact (requirement_mono w w' G _ tag le marked).
Qed.

Lemma premises_at_mono w w' G s k ix r : world_le w w' -> len G <= room w ->
  head k ix = Some r -> oksub w G s (arity r) (arity_marks r) ->
  world_le (premises_at w G s r) (premises_at' w' G s r).
Proof.
  intros le fits found ds. apply argument_world_le; [exact le| | |].
  - exact (scoped_room w G s fits (proj1 (ok_sub_scope _ _ _ _ _ ds))).
  - exact (parameters_bound w G s k ix r found ds).
  - now apply (judge_mono sig kit kit' grows stable).
Qed.

Fixpoint ok_ctx_mono w G (d : okctx w G) {struct d} :
  forall w', len G <= room w -> world_le w w' -> okctx' w' G
with ok_ty_mono w G A (d : okty w G A) {struct d} :
  forall w', len G <= room w -> world_le w w' -> okty' w' G A
with ok_tm_mono w G t A (d : oktm w G t A) {struct d} :
  forall w', len G <= room w -> world_le w w' -> oktm' w' G t A
with ok_sub_mono w G s D ks (d : oksub w G s D ks) {struct d} :
  forall w', len G <= room w -> world_le w w' -> oksub' w' G s D ks
with ok_premises_mono w p ix hs (d : okpremises w p ix hs) {struct d} :
  forall w', p <= room w -> world_le w w' -> okpremises' w' p ix hs.
Proof.
  - destruct d as [|G A wf a]; intros w' fits le; [constructor|]. cbn [len] in fits.
    apply ok_extend; [apply (ok_ctx_mono w G wf w')|apply (ok_ty_mono w G A a w')]; solve [lia|exact le].
  - destruct d as [G wf|G A t u dt du]; intros w' fits le.
    + apply ok_star. exact (ok_ctx_mono w G wf w' fits le).
    + apply ok_arr; [exact (ok_tm_mono w G t A dt w' fits le)|exact (ok_tm_mono w G u A du w' fits le)].
  - destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs]; intros w' fits le.
    + apply ok_var; [exact (ok_ctx_mono w G wf w' fits le)|exact found].
    + pose proof (fitting_top sig [] D) as [wide good]. pose proof (world_le_refl sig kit' _ good) as same.
      apply ok_coh; [exact p|exact (ok_ctx_mono _ D wf _ wide same)|exact (ok_ty_mono _ D _ a _ wide same)| |].
      * exact (or_le _ _ _ _ (extended_side sig kit kit' grows _ D A t u) (extended_side sig kit kit' grows _ D A t u) allowed).
      * exact (ok_sub_mono w G s D [] ds w' fits le).
    + apply ok_former; [exact (extended_head sig kit kit' grows k ix r found)|exact (ok_sub_mono w G s _ _ ds w' fits le)|].
      exact (ok_premises_mono _ _ _ _ hs _ (premises_at_room w G s k ix r found ds)
        (premises_at_mono w w' G s k ix r le fits found ds)).
  - destruct d as [G ks wf marked|G s D t A ks ds dt marked]; intros w' fits le;
      pose proof (satisfies_mono w w' G _ ks le marked) as still.
    + apply ok_nil; [exact (ok_ctx_mono w G wf w' fits le)|exact still].
    + apply ok_snoc; [exact (ok_sub_mono w G s D [] ds w' fits le)|
                      exact (ok_tm_mono w G t _ dt w' fits le)|exact still].
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs];
      intros w' fits le; [constructor|..];
      pose proof (premise_world_le sig kit' stable p w w' ks D fits le) as le';
      pose proof (premise_room p w ks D) as fits'.
    + apply premise_ctx; [exact (ok_ctx_mono _ _ a _ fits' le')|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply premise_ty; [exact (ok_ty_mono _ _ _ a _ fits' le')|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply premise_tm; [exact (ok_tm_mono _ _ _ _ a _ fits' le')|
        exact (requirements_mono _ _ D t tags le' marked)|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply premise_sub; [exact (ok_sub_mono _ _ _ _ _ a _ fits' le')|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply (premise_item sig kit' w' p ix D ks n t); [exact found|exact (ok_tm_mono _ _ _ _ a _ fits' le')|
        exact (requirements_mono _ _ D t tags le' marked)|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
Qed.


(* Substitution into a world w' of the larger kernel, whose instance s carries
   along. Evidence for a term has to hold for the substituted term. *)
Definition evidence_moves w w' (D G : Ctx K) (s : Sub K) := forall t A, oktm w D t A ->
  verdict_le (evidence kit w D t) (observe' w' G (subst_tm K t s)).

(* Closed judgments in the larger kernel *)
Lemma grown_ctx D : okctx (top sig [] (len D)) D -> okctx' (top sig [] (len D)) D.
Proof.
  intros wf. destruct (fitting_top sig [] D) as [wide good].
  exact (ok_ctx_mono _ D wf _ wide (world_le_refl sig kit' _ good)).
Qed.
Lemma grown_ty D A : okty (top sig [] (len D)) D A -> okty' (top sig [] (len D)) D A.
Proof.
  intros a. destruct (fitting_top sig [] D) as [wide good].
  exact (ok_ty_mono _ D A a _ wide (world_le_refl sig kit' _ good)).
Qed.
Lemma grown_side D A t u : kernel_side (rule_of kit) D A t u = true -> kernel_side (rule_of kit') D A t u = true.
Proof. exact (or_le _ _ _ _ (extended_side sig kit kit' grows _ D A t u) (extended_side sig kit kit' grows _ D A t u)). Qed.

Lemma object_rule_subst w w' s A : carries sig kit' w s w' ->
  bool_implies (object_rule sig kit w A) (object_rule sig kit' w' (subst_ty A s)).
Proof.
  intros moved. apply (object_rule_le sig kit kit' w w' (fun t => subst_tm K t s)).
  - now apply objects_carry.
  - now rewrite (subst_dim sig).
  - intros a b ends. eexists. exact (subst_endpoints sig A s a b ends).
Qed.

Lemma premises_at_subst w w' G D s x r :
  carries sig kit' w s w' -> scoped_sub (room w) x ->
  Forall2 verdict_le (observes w D x) (observes' w' G (compose K x s)) ->
  world_le (premises_at w D x r) (premises_at' w' G (compose K x s) r).
Proof.
  intros moved scope related. split; [now apply parameter_marks_le|].
  now apply (arguments_move sig kit' w w' s moved).
Qed.

Section JudgeSubstitution.
Context (w w' : world K) (D G : Ctx K) (s : Sub K) (moved : carries sig kit' w s w')
  (sub : oksub' w' G s D (given w))
  (moves : evidence_moves w w' D G s).
Let marked := ok_sub_marks sig kit' w' G s D _ sub.

Lemma judge_subst_own t A : oktm w D t A ->
  verdict_le (own_marks sig kit w D t) (observe' w' G (subst_tm K t s)) ->
  verdict_le (observe w D t) (observe' w' G (subst_tm K t s)).
Proof.
  intros d own. pose proof (ok_candidate sig kit w D t A d) as found.
  rewrite judge_unfolds, found.
  assert (typed : candidate sig kit' G (subst_tm K t s) = Some (subst_ty A s)).
  { destruct d as [D i A wf at_i|D E A t u x p wf a allowed dx|D k ix r x at_k dx hs]; cbn [subst_tm].
    - exact (ok_candidate sig kit' w' G _ _ (ok_lookup_sub sig kit' w' G s D _ sub (ok_ctx_closed w D wf) i A at_i)).
    - cbn [candidate]. now rewrite subst_ty_assoc
        by (rewrite (proj2 (ok_sub_scope w D x E [] dx)); exact (ok_ty_scope _ E _ a)).
    - cbn [candidate]. rewrite (extended_head sig kit kit' grows k ix r at_k). now rewrite subst_ty_assoc
        by (rewrite (proj2 (ok_sub_scope w D x _ _ dx)); now apply (head_scope (rule_of kit) k ix r)). }
  apply (verdict_trans _ _ _) with (2 := absorb_object sig kit' w' G _ _ _ typed (verdict_le_refl _)).
  apply object_verdict_le; [now rewrite (subst_dim sig)|now apply object_rule_subst|].
  apply join_least; [exact own|].
  apply join_least.
  - eapply verdict_trans; [now apply (hooked_carry sig kit kit' grows stable w w' s)|now apply absorb_hook].
  - exact (moves t A d).
Qed.

Fixpoint judge_subst t A (d : oktm w D t A) {struct t} :
  verdict_le (observe w D t) (observe' w' G (subst_tm K t s))
with judges_subst x E ks (d : oksub w D x E ks) {struct x} :
  Forall2 verdict_le (observes w D x) (observes' w' G (compose K x s)).
Proof.
  - apply (judge_subst_own t A d).
    pose proof (ok_candidate sig kit w D _ A d) as found.
    destruct t as [i|E B x|k|k ix x].
    + cbn [own_marks subst_tm]. split; cbn [jinv jps]; intros yes;
        apply has_mark_at in yes as (tag & present & test); destruct tag; try discriminate.
      * exact (proj2 (satisfied_at sig kit' w' G s _ i inv marked present)).
      * exact (proj2 (satisfied_at sig kit' w' G s _ i ps_mark marked present)).
    + assert (parts : { E' : Ctx K & oksub w D x E' [] } * (sub_len K x = len E) * scoped_ty (len E) B).
      { inversion d; subst. split; [split|].
        - now exists E.
        - now apply (ok_sub_scope w D x E []).
        - eapply ok_ty_scope; eassumption. }
      destruct parts as [[[E' dx] size] scope]. cbn [candidate subst_tm] in *. injection found as <-.
      eapply verdict_trans; [|eapply absorb_own; reflexivity]. cbn [own_marks].
      apply (coherence_grows sig kit kit' grows w w' (fun t => subst_tm K t s)).
      * exact (judges_subst x E' [] dx).
      * apply (sub_terms_compose sig).
      * now apply objects_carry.
    + apply verdict_no_marks.
    + cbn [candidate subst_tm own_marks] in *. destruct (head k ix) as [r|] eqn:at_k; [|apply verdict_no_marks].
      assert (dx : oksub w D x (arity r) (arity_marks r)).
      { inversion d as [| |? ? ? r' ? found' dx]; subst. rewrite at_k in found'.
        now injection found' as <-. }
      pose proof (judges_subst x _ _ dx) as related.
      eapply verdict_trans; [|eapply absorb_own; cbn [candidate]; now rewrite (extended_head sig kit kit' grows k ix r at_k)].
      cbn [own_marks]. rewrite (extended_head sig kit kit' grows k ix r at_k). split; cbn [jinv jps]; [|apply le_same].
      apply or_le; [apply le_same|]. unfold lifts_inv, bool_implies. rewrite !andb_true_iff.
      intros [[lift [bound scope]] all].
      apply (proj2 (proj2 (proj2 (scope_test (room w))))) in scope.
      rewrite compose_length. split; [split; [exact lift|]; split; [exact bound|]|].
      * apply (scope_test (room w')), (lookups_scoped sig). rewrite compose_length. intros i below.
        rewrite lookup_compose by exact below. apply (moved_scope sig kit' w w' s moved).
        now apply scoped_lookup.
      * rewrite !forallb_forall in *. intros h present.
        specialize (all h present). destruct h as [| | | |E' ks' n A' tags []]; try exact all.
        refine (proj1 (proj2 (proj2 (proj2 (proj2 (judge_mono sig kit kit' grows stable)))) ix _ _ _ _ _) all).
        apply premise_world_le; [exact stable|exact (premises_at_room w D x k ix r at_k dx)|].
        now apply premises_at_subst.
  - destruct x as [|x t]; [constructor|]. cbn [kernel_judges compose].
    assert (parts : { E' : Ctx K & oksub w D x E' [] } * { A : Ty K & oktm w D t A }).
    { inversion d; subst. split; eexists; eassumption. }
    destruct parts as [[E' dx] [A dt]].
    apply Forall2_app; [exact (judges_subst x E' [] dx)|].
    constructor; [exact (judge_subst t A dt)|constructor].
Qed.
End JudgeSubstitution.

Lemma requirement_subst w w' D G s t A tag : carries sig kit' w s w' -> evidence_moves w w' D G s ->
  oktm w D t A -> oksub' w' G s D (given w) ->
  requirement w D t tag = true -> requirement' w' G (subst_tm K t s) tag = true.
Proof.
  intros moved moves typed sub. destruct (judge_subst w w' D G s moved sub moves t A typed) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo| | |].
  - exact (object_ok_le sig kit kit' w w' _ grade t (objects_carry sig kit kit' grows stable w w' s moved)).
  - (* A scheme mark of a variable comes from the context, so the substitution supplies it. *)
    cbn [satisfies_mark]. destruct t as [x| | |]; cbn [scheme_ok]; try discriminate.
    intros held. apply has_mark_at in held as (tag & present & test).
    destruct tag; try discriminate. cbn [is_scheme] in test. apply Pos.eqb_eq in test. subst name0.
    destruct (satisfied_at sig kit' w' G s (given w) x (scheme name)
      (ok_sub_marks sig kit' w' G s D (given w) sub) present) as [_ marked].
    exact marked.
  - (* A gap mark of a variable likewise comes from the context. *)
    cbn [satisfies_mark]. destruct t as [x| | |]; cbn [mix_ok]; try discriminate.
    intros held. apply has_mark_at in held as (tag & present & test).
    destruct tag; try discriminate. cbn [is_mix] in test.
    rewrite !andb_true_iff, !Nat.eqb_eq in test. destruct test as (-> & -> & ->).
    destruct (satisfied_at sig kit' w' G s (given w) x (mix lo0 gap0 hi0)
      (ok_sub_marks sig kit' w' G s D (given w) sub) present) as [_ marked].
    exact marked.
Qed.

Lemma satisfies_compose w w' D x E ks G s : carries sig kit' w s w' -> evidence_moves w w' D G s ->
  oksub w D x E ks -> oksub' w' G s D (given w) -> satisfies' w' G (compose K x s) ks = true.
Proof.
  intros moved moves inner outer. pose proof (ok_sub_marks sig kit w D x E ks inner) as old.
  unfold satisfies_marks. rewrite forallb_forall. intros [i tag] present.
  destruct (satisfied_at sig kit w D x ks i tag old present) as [bound marked].
  rewrite compose_length, lookup_compose by exact bound.
  apply andb_true_iff. split; [now apply Nat.ltb_lt|].
  destruct (ok_sub_term w D x E ks inner i bound) as [A typed].
  exact (requirement_subst w w' D G s _ A tag moved moves typed outer marked).
Qed.

Fixpoint ok_tm_carry w D t A (d : oktm w D t A) {struct d} : len D <= room w ->
  forall w' G s, carries sig kit' w s w' -> evidence_moves w w' D G s -> oksub' w' G s D (given w) ->
  oktm' w' G (subst_tm K t s) (subst_ty A s)
with ok_sub_carry w D x E ks (d : oksub w D x E ks) {struct d} : len D <= room w -> closed_context E ->
  forall w' G s, carries sig kit' w s w' -> evidence_moves w w' D G s -> oksub' w' G s D (given w) ->
  oksub' w' G (compose K x s) E ks.
Proof.
  - destruct d as [D i A wf found|D E A t u x p wf a allowed dx|D k ix r x found dx hs]; intros fits w' G s moved moves sub.
    + exact (ok_lookup_sub sig kit' w' G s D _ sub (ok_ctx_closed w D wf) i A found).
    + cbn [subst_tm]. rewrite subst_ty_assoc.
      * exact (ok_coh sig kit' w' G E A t u (compose K x s) p (grown_ctx E wf) (grown_ty E _ a) (grown_side E A t u allowed)
          (ok_sub_carry w D x E [] dx fits (ok_ctx_closed _ E wf) w' G s moved moves sub)).
      * rewrite (proj2 (ok_sub_scope w D x E [] dx)). exact (ok_ty_scope _ E _ a).
    + destruct (head_scope (rule_of kit) k ix r found) as [bound [closed scope]].
      pose proof (ok_sub_scope w D x _ _ dx) as [scope_x size].
      cbn [subst_tm]. rewrite subst_ty_assoc by (now rewrite size).
      apply ok_former; [exact (extended_head sig kit kit' grows k ix r found)|exact (ok_sub_carry w D x _ _ dx fits closed w' G s moved moves sub)|].
      refine (ok_premises_mono _ _ _ _ hs _ (premises_at_room w D x k ix r found dx) _).
      apply premises_at_subst; [exact moved|exact (scoped_room w D x fits scope_x)|].
      exact (judges_subst w w' D G s moved sub moves x _ _ dx).
  - intros fits closed w' G s moved moves sub.
    pose proof (satisfies_compose w w' D x E ks G s moved moves d sub) as marked.
    destruct d as [D ks wf old|D x E t A ks dx dt old].
    + exact (ok_nil sig kit' w' G ks (ok_sub_ambient sig kit' w' G s D _ sub) marked).
    + cbn [compose]. apply ok_snoc.
      * exact (ok_sub_carry w D x E [] dx fits (closed_context_prefix E A closed) w' G s moved moves sub).
      * rewrite <- subst_ty_assoc; [exact (ok_tm_carry w D t _ dt fits w' G s moved moves sub)|].
        rewrite (proj2 (ok_sub_scope w D x E [] dx)). exact (closed_context_last E A closed).
      * exact marked.
Qed.

Theorem ok_ty_carry w D A (d : okty w D A) : len D <= room w ->
  forall w' G s, carries sig kit' w s w' -> evidence_moves w w' D G s -> oksub' w' G s D (given w) -> okty' w' G (subst_ty A s).
Proof.
  destruct d as [D wf|D A t u dt du]; intros fits w' G s moved moves sub.
  - apply ok_star. exact (ok_sub_ambient sig kit' w' G s D _ sub).
  - cbn [subst_ty]. apply ok_arr;
      [exact (ok_tm_carry w D t A dt fits w' G s moved moves sub)|exact (ok_tm_carry w D u A du fits w' G s moved moves sub)].
Qed.

(* Typing with marked variables: substitution *)
Lemma substitution_carries w G s D ms : fitting w G -> oksub' w G s D ms ->
  carries sig kit' (top sig ms (len D)) s w.
Proof.
  intros [fits good] ds. destruct (Kernel.Substitution.ok_sub_scope sig kit' w G s D ms ds) as [scope size].
  pose proof (scoped_room w G s fits scope) as scope'.
  apply carries_top; [now rewrite size|exact scope'|exact good|].
  intros i g below here.
  destruct (satisfied_at sig kit' w G s ms i _ (ok_sub_marks _ _ _ _ _ _ _ ds) here) as [bound marked].
  apply object_ok_at in marked as (g' & le & marked). exists g'. split; [exact le|].
  unfold grades in marked.
  now rewrite (proj2 (proj1 (proj2 (scope_test (room w))) _) (scoped_lookup _ s i bound scope')) in marked.
Qed.

Theorem ok_tm_subst ms D t A : oktm (top sig ms (len D)) D t A ->
  forall w G s, fitting w G -> evidence_moves (top sig ms (len D)) w D G s -> oksub' w G s D ms ->
  oktm' w G (subst_tm K t s) (subst_ty A s).
Proof.
  intros d w G s fits moves ds. eapply ok_tm_carry; [exact d|apply fitting_top| |exact moves|exact ds].
  exact (substitution_carries w G s D ms fits ds).
Qed.
Theorem ok_ty_subst ms D A : okty (top sig ms (len D)) D A ->
  forall w G s, fitting w G -> evidence_moves (top sig ms (len D)) w D G s -> oksub' w G s D ms ->
  okty' w G (subst_ty A s).
Proof.
  intros d w G s fits moves ds. eapply ok_ty_carry; [exact d|apply fitting_top| |exact moves|exact ds].
  exact (substitution_carries w G s D ms fits ds).
Qed.
Theorem ok_sub_compose ms D x E ks : oksub (top sig ms (len D)) D x E ks -> closed_context E ->
  forall w G s, fitting w G -> evidence_moves (top sig ms (len D)) w D G s -> oksub' w G s D ms ->
  oksub' w G (compose K x s) E ks.
Proof.
  intros d closed w G s fits moves ds. eapply ok_sub_carry; [exact d|apply fitting_top|exact closed| |exact moves|exact ds].
  exact (substitution_carries w G s D ms fits ds).
Qed.
End Metatheory.

(* Weakening. Levels do not move, so the terms stay the same. *)
Section Weakening.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (grows : kernel_le sig kit kit) (stable : hook_stable (hook kit)).
Definition evidence_weakens := forall w G B t A, fitting sig w G -> ok_tm sig kit w G t A ->
  verdict_le (evidence kit w G t) (evidence kit w (extend G B) t).
Hypothesis weakens : evidence_weakens.
Local Notation observe := (kernel_judge sig kit).
Local Notation observes := (kernel_judges sig kit).
Local Notation satisfies := (satisfies_marks sig kit).
Local Notation okctx := (ok_ctx sig kit).
Local Notation okty := (ok_ty sig kit).
Local Notation oktm := (ok_tm sig kit).
Local Notation oksub := (ok_sub sig kit).
Local Notation fitting := (fitting sig).

Lemma premises_at_weaken w G B s k ix r : fitting w G -> head (rule_of kit) k ix = Some r ->
  oksub w G s (arity r) (arity_marks r) -> Forall2 verdict_le (observes w G s) (observes w (extend G B) s) ->
  world_le sig kit (premises_at sig kit w G s r) (premises_at sig kit w (extend G B) s r).
Proof.
  intros [fits good] found ds related. apply argument_world_le; [now apply world_le_refl| | |exact related].
  - exact (scoped_room sig w G s fits (proj1 (ok_sub_scope sig kit _ _ _ _ _ ds))).
  - exact (parameters_bound sig kit w G s k ix r found ds).
Qed.

Fixpoint judge_weaken w G t A (d : oktm w G t A) {struct t} : forall B, fitting w G ->
  verdict_le (observe w G t) (observe w (extend G B) t)
with judges_weaken w G s D ns (d : oksub w G s D ns) {struct s} : forall B, fitting w G ->
  Forall2 verdict_le (observes w G s) (observes w (extend G B) s).
Proof.
  - intros B fits. pose proof (ok_candidate sig kit w G t A d) as here.
    assert (there : candidate sig kit (extend G B) t = Some A)
      by (destruct t; try exact here; cbn [candidate] in *; now apply lookup_extend).
    enough (own : verdict_le (own_marks sig kit w G t) (own_marks sig kit w (extend G B) t)).
    { rewrite !judge_unfolds, here, there. apply object_verdict_le; [reflexivity|apply le_same|].
      apply join_le; [exact own|]. apply join_le; [apply verdict_le_refl|exact (weakens w G B t A fits d)]. }
    destruct t as [i|D E s|k|k ix s]; try apply verdict_le_refl.
    + assert (args : { D' : Ctx K & oksub w G s D' [] }) by (inversion d; subst; eauto).
      destruct args as [D' args]. apply (coherence_grows sig kit kit grows w w (fun t => t)).
      * exact (judges_weaken w G s D' [] args B fits).
      * now rewrite map_id.
      * apply extended_objects. exact grows.
    + cbn [own_marks candidate] in *. destruct (head (rule_of kit) k ix) as [r|] eqn:found; [|discriminate].
      assert (args : oksub w G s (arity r) (arity_marks r)).
      { inversion d as [| |? ? ? r' ? found' args]; subst. rewrite found in found'. now injection found' as <-. }
      pose proof (premises_at_weaken w G B s k ix r fits found args (judges_weaken w G s _ _ args B fits)) as more.
      split; cbn [jinv jps]; [|apply le_same]. apply or_le; [apply le_same|]. apply and_le; [apply le_same|].
      unfold bool_implies. rewrite !forallb_forall. intros all h present. specialize (all h present).
      destruct h as [| | | |D ks n C tags []]; try exact all.
      refine (proj1 (proj2 (proj2 (proj2 (proj2 (judge_mono sig kit kit grows stable)))) ix _ _ _ _ _) all).
      apply premise_world_le; [exact stable|exact (premises_at_room sig kit w G s k ix r found args)|exact more].
  - intros B fits. destruct s as [|s t]; [constructor|]. cbn [kernel_judges].
    assert (parts : { D' : Ctx K & oksub w G s D' [] } * { A : Ty K & oktm w G t A })
      by (inversion d; subst; split; eexists; eassumption).
    destruct parts as [[D' ds] [A dt]]. apply Forall2_app; [exact (judges_weaken w G s D' [] ds B fits)|].
    constructor; [exact (judge_weaken w G t A dt B fits)|constructor].
Qed.

Lemma satisfies_weaken w G B s D ns : fitting w G -> oksub w G s D ns -> satisfies w (extend G B) s ns = true.
Proof.
  intros fits ds. pose proof (ok_sub_marks sig kit w G s D ns ds) as old.
  unfold satisfies_marks. rewrite forallb_forall. intros [i tag] present.
  destruct (satisfied_at sig kit w G s ns i tag old present) as [bound marked].
  apply andb_true_iff. split; [now apply Nat.ltb_lt|].
  destruct (ok_sub_term sig kit w G s D ns ds i bound) as [A typed].
  destruct (judge_weaken w G _ A typed B fits) as [invertible pseudo].
  destruct tag; [exact (invertible marked)|exact (pseudo marked)|exact marked|exact marked|exact marked].
Qed.

Fixpoint ok_ty_weaken w G A (d : okty w G A) {struct d} :
  forall B, fitting w G -> okctx w (extend G B) -> okty w (extend G B) A
with ok_tm_weaken w G t A (d : oktm w G t A) {struct d} :
  forall B, fitting w G -> okctx w (extend G B) -> oktm w (extend G B) t A
with ok_sub_weaken w G s D ns (d : oksub w G s D ns) {struct d} :
  forall B, fitting w G -> okctx w (extend G B) -> oksub w (extend G B) s D ns.
Proof.
  - destruct d as [G wf|G A t u l r]; intros B fits extended; [now constructor|].
    apply ok_arr; [exact (ok_tm_weaken w G t A l B fits extended)|exact (ok_tm_weaken w G u A r B fits extended)].
  - destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs]; intros B fits extended.
    + apply ok_var; [exact extended|now apply lookup_extend].
    + apply ok_coh; try assumption. exact (ok_sub_weaken w G s D [] ds B fits extended).
    + apply ok_former; [exact found|exact (ok_sub_weaken w G s _ _ ds B fits extended)|].
      refine (ok_premises_mono sig kit kit grows stable _ _ _ _ hs _ (premises_at_room sig kit w G s k ix r found ds) _).
      exact (premises_at_weaken w G B s k ix r fits found ds (judges_weaken w G s _ _ ds B fits)).
  - intros B fits extended. pose proof (satisfies_weaken w G B s D ns fits d) as marked.
    destruct d as [G ns wf old|G s D t A ns ds dt old]; [now apply ok_nil|].
    apply ok_snoc; [exact (ok_sub_weaken w G s D [] ds B fits extended)|
                    exact (ok_tm_weaken w G t _ dt B fits extended)|exact marked].
Qed.
End Weakening.

(* A kernel whose evidence does not depend on a particular derivation: it holds
   in every stronger world, longer context and substitution instance. *)
Record evidence_good (sig : Signature) (kit : formers (constants sig)) : Prop := {
  good_grows : kernel_le sig kit kit;
  good_weakens : evidence_weakens sig kit;
  good_moves : forall w w' D G s, carries sig kit w s w' -> evidence_moves sig kit kit w w' D G s
}.

(* Without evidence of its own a kernel is no problem for any of these. *)
Section NoEvidence.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K) (none : evidence kit = no_evidence).

Lemma plain_grows (larger : formers K) : (forall k ix r, rule_of kit k ix = Some r -> rule_of larger k ix = Some r) ->
  hook_le (hook kit) (hook larger) -> kernel_le sig kit larger.
Proof. intros rules hooks. split; [exact rules|exact hooks|]. intros w w' G t _. rewrite none. apply verdict_no_marks. Qed.
Lemma plain_moves larger w w' D G s : evidence_moves sig kit larger w w' D G s.
Proof. intros t A _. rewrite none. apply verdict_no_marks. Qed.
Lemma plain_weakens : evidence_weakens sig kit.
Proof. intros w G B t A _ _. rewrite none. apply verdict_no_marks. Qed.
Lemma plain_good : evidence_good sig kit.
Proof. split; [apply plain_grows; [auto|apply hook_le_refl]|apply plain_weakens|intros; apply plain_moves]. Qed.
End NoEvidence.
