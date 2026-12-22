From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  DerivedWithBase Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing.
Import ListNotations.

(* Weakening, monotonicity in the marks and substitution, for every table of
   formers. No former has an obligation here. *)
Section Metatheory.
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

(* Weakening. Levels do not move, so terms and marks are unchanged. *)
Fixpoint judge_weaken w G B t (scope : scoped_tm (len G) t) {struct t} :
  observe w (extend G B) t = observe w G t
with judges_weaken w G B s (scope : scoped_sub (len G) s) {struct s} :
  observes w (extend G B) s = observes w G s.
Proof.
  - destruct t as [i|D A s|k|k ix s]; try reflexivity.
    + rewrite !judge_unfolds. cbn [candidate own_marks lookup]. cbn [scoped_tm] in scope.
      assert (test : Nat.eqb i (len G) = false) by (apply Nat.eqb_neq; lia).
      now rewrite test.
    + rewrite !judge_unfolds. cbn [candidate own_marks]. now rewrite (judges_weaken w G B s scope).
    + rewrite !judge_unfolds. cbn [candidate own_marks]. now rewrite (judges_weaken w G B s scope).
  - destruct s as [|s t]; [reflexivity|]. destruct scope as [prefix term].
    exact (f_equal2 (fun args last => args ++ [last])
      (judges_weaken w G B s prefix) (judge_weaken w G B t term)).
Qed.

Lemma satisfies_weaken w G B s ns :
  scoped_sub (len G) s -> satisfies w G s ns = true -> satisfies w (extend G B) s ns = true.
Proof.
  intros scoped. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. apply Nat.ltb_lt in bound.
  pose proof (judge_weaken w G B _ (scoped_lookup (len G) s i bound scoped)) as same.
  destruct tag; cbn [satisfies_mark] in *; now rewrite ?same.
Qed.

Fixpoint ok_ty_weaken w G A (d : okty w G A) {struct d} :
  forall B, okctx w (extend G B) -> okty w (extend G B) A
with ok_tm_weaken w G t A (d : oktm w G t A) {struct d} :
  forall B, okctx w (extend G B) -> oktm w (extend G B) t A
with ok_sub_weaken w G s D ns (d : oksub w G s D ns) {struct d} :
  forall B, okctx w (extend G B) -> oksub w (extend G B) s D ns.
Proof.
  - destruct d as [G wf|G A t u l r]; intros B extended; [now constructor|].
    apply ok_arr; [exact (ok_tm_weaken w G t A l B extended)|exact (ok_tm_weaken w G u A r B extended)].
  - destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs]; intros B extended.
    + apply ok_var; [exact extended|now apply lookup_extend].
    + apply ok_coh; try assumption. exact (ok_sub_weaken w G s D [] ds B extended).
    + apply ok_former; [exact found|exact (ok_sub_weaken w G s _ _ ds B extended)|].
      unfold Typing.premises_at.
      now rewrite judges_weaken by exact (proj1 (ok_sub_scope w G s _ _ ds)).
  - intros B extended.
    pose proof (satisfies_weaken w G B s ns (proj1 (ok_sub_scope w G s D ns d))
      (ok_sub_marks sig kit w G s D ns d)) as marked.
    destruct d as [G ns wf old|G s D t A ns ds dt old]; [now apply ok_nil|].
    apply ok_snoc; [exact (ok_sub_weaken w G s D [] ds B extended)|
                    exact (ok_tm_weaken w G t _ dt B extended)|exact marked].
Qed.

(* Substitution *)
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

(* A stronger world: the same derivations. Terms are read in worlds that have
   room for their variables. *)
Section Stable.
Context (stable : hook_stable (hook kit)).

Lemma requirement_mono w w' G t tag : world_le w w' ->
  requirement w G t tag = true -> requirement w' G t tag = true.
Proof.
  intros le. destruct (proj1 (proj2 (judge_mono sig kit stable)) t w w' G le) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|
    exact (object_ok_le sig kit kit w w' (fun t => t) grade t (objects_mono sig kit stable w w' le))].
Qed.

Lemma requirements_mono w w' G t tags : world_le w w' ->
  forallb (requirement w G t) tags = true -> forallb (requirement w' G t) tags = true.
Proof. intros le. rewrite !forallb_forall. intros all tag present. eauto using requirement_mono. Qed.

Lemma satisfies_mono w w' G s ks : world_le w w' ->
  satisfies w G s ks = true -> satisfies w' G s ks = true.
Proof.
  intros le. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. exact (requirement_mono w w' G _ tag le marked).
Qed.

Lemma scoped_room w (G : Ctx K) (s : Sub K) : len G <= room w -> scoped_sub (len G) s -> scoped_sub (room w) s.
Proof. intros fits scope. now apply (scoped_mono (len G)). Qed.

Lemma premises_at_mono w w' G s k ix r : world_le w w' -> len G <= room w ->
  head k ix = Some r -> oksub w G s (arity r) (arity_marks r) ->
  world_le (premises_at w G s r) (premises_at w' G s r).
Proof.
  intros le fits found ds. apply argument_world_le; [exact le| | |].
  - exact (scoped_room w G s fits (proj1 (ok_sub_scope _ _ _ _ _ ds))).
  - exact (parameters_bound w G s k ix r found ds).
  - now apply (judge_mono sig kit stable).
Qed.

Lemma premises_at_room w G s k ix r :
  head k ix = Some r -> oksub w G s (arity r) (arity_marks r) -> parameters r <= room (premises_at w G s r).
Proof.
  intros found ds. unfold Typing.premises_at, argument_world, Worlds.room. cbn [values].
  rewrite compose_length. exact (parameters_bound w G s k ix r found ds).
Qed.

Lemma premise_room p env ns D : len D <= room (premise_world sig p env ns D).
Proof. unfold premise_world, viewed, Worlds.room. cbn [values]. now rewrite view_len. Qed.

Fixpoint ok_ctx_mono w G (d : okctx w G) {struct d} :
  forall w', len G <= room w -> world_le w w' -> okctx w' G
with ok_ty_mono w G A (d : okty w G A) {struct d} :
  forall w', len G <= room w -> world_le w w' -> okty w' G A
with ok_tm_mono w G t A (d : oktm w G t A) {struct d} :
  forall w', len G <= room w -> world_le w w' -> oktm w' G t A
with ok_sub_mono w G s D ks (d : oksub w G s D ks) {struct d} :
  forall w', len G <= room w -> world_le w w' -> oksub w' G s D ks
with ok_premises_mono w p ix hs (d : okpremises w p ix hs) {struct d} :
  forall w', p <= room w -> world_le w w' -> okpremises w' p ix hs.
Proof.
  - destruct d as [|G A wf a]; intros w' fits le; [constructor|]. cbn [len] in fits.
    apply ok_extend; [apply (ok_ctx_mono w G wf w')|apply (ok_ty_mono w G A a w')]; solve [lia|exact le].
  - destruct d as [G wf|G A t u dt du]; intros w' fits le.
    + apply ok_star. exact (ok_ctx_mono w G wf w' fits le).
    + apply ok_arr; [exact (ok_tm_mono w G t A dt w' fits le)|exact (ok_tm_mono w G u A du w' fits le)].
  - destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs]; intros w' fits le.
    + apply ok_var; [exact (ok_ctx_mono w G wf w' fits le)|exact found].
    + apply ok_coh; try assumption. exact (ok_sub_mono w G s D [] ds w' fits le).
    + apply ok_former; [exact found|exact (ok_sub_mono w G s _ _ ds w' fits le)|].
      exact (ok_premises_mono _ _ _ _ hs _ (premises_at_room w G s k ix r found ds)
        (premises_at_mono w w' G s k ix r le fits found ds)).
  - destruct d as [G ks wf marked|G s D t A ks ds dt marked]; intros w' fits le;
      pose proof (satisfies_mono w w' G _ ks le marked) as still.
    + apply ok_nil; [exact (ok_ctx_mono w G wf w' fits le)|exact still].
    + apply ok_snoc; [exact (ok_sub_mono w G s D [] ds w' fits le)|
                      exact (ok_tm_mono w G t _ dt w' fits le)|exact still].
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs];
      intros w' fits le; [constructor|..];
      pose proof (premise_world_le sig kit stable p w w' ks D fits le) as le';
      pose proof (premise_room p w ks D) as fits'.
    + apply premise_ctx; [exact (ok_ctx_mono _ _ a _ fits' le')|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply premise_ty; [exact (ok_ty_mono _ _ _ a _ fits' le')|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply premise_tm; [exact (ok_tm_mono _ _ _ _ a _ fits' le')|
        exact (requirements_mono _ _ D t tags le' marked)|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply premise_sub; [exact (ok_sub_mono _ _ _ _ _ a _ fits' le')|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
    + apply (premise_item sig kit w' p ix D ks n t); [exact found|exact (ok_tm_mono _ _ _ _ a _ fits' le')|
        exact (requirements_mono _ _ D t tags le' marked)|exact (ok_premises_mono _ _ _ _ hs w' fits le)].
Qed.


(* Substitution into a world w', whose instance s carries along *)
Lemma object_rule_subst w w' s A : carries sig kit w s w' ->
  bool_implies (object_rule sig kit w A) (object_rule sig kit w' (subst_ty A s)).
Proof.
  intros moved. apply (object_rule_le sig kit kit w w' (fun t => subst_tm K t s)).
  - now apply grades_move.
  - now rewrite (subst_dim sig).
  - intros a b ends. eexists. exact (subst_endpoints sig A s a b ends).
Qed.

Lemma premises_at_subst w w' G D s x r :
  carries sig kit w s w' -> scoped_sub (room w) x ->
  Forall2 verdict_le (observes w D x) (observes w' G (compose K x s)) ->
  world_le (premises_at w D x r) (premises_at w' G (compose K x s) r).
Proof.
  intros moved scope related. split; [now apply parameter_marks_le|].
  now apply (arguments_move sig kit w w' s moved).
Qed.

Section JudgeSubstitution.
Context (w w' : world sig) (D G : Ctx K) (s : Sub K) (moved : carries sig kit w s w')
  (sub : oksub w' G s D (given sig w)).
Let marked := ok_sub_marks sig kit w' G s D _ sub.

Lemma judge_subst_own t A : oktm w D t A ->
  verdict_le (own_marks sig kit w D t) (observe w' G (subst_tm K t s)) ->
  verdict_le (observe w D t) (observe w' G (subst_tm K t s)).
Proof.
  intros d own. pose proof (ok_candidate sig kit w D t A d) as found.
  rewrite judge_unfolds, found.
  assert (typed : candidate sig kit G (subst_tm K t s) = Some (subst_ty A s)).
  { destruct d as [D i A wf at_i|D E A t u x p wf a allowed dx|D k ix r x at_k dx hs]; cbn [subst_tm].
    - exact (ok_candidate sig kit w' G _ _ (ok_lookup_sub w' G s D _ sub (ok_ctx_closed w D wf) i A at_i)).
    - cbn [candidate]. now rewrite subst_ty_assoc
        by (rewrite (proj2 (ok_sub_scope w D x E [] dx)); exact (ok_ty_scope _ E _ a)).
    - cbn [candidate]. rewrite at_k. now rewrite subst_ty_assoc
        by (rewrite (proj2 (ok_sub_scope w D x _ _ dx)); now apply (head_scope (rule_of kit) k ix r)). }
  apply (verdict_trans _ _ _) with (2 := absorb_object sig kit w' G _ _ _ typed (verdict_le_refl _)).
  apply object_verdict_le; [now rewrite (subst_dim sig)|now apply object_rule_subst|].
  apply join_least; [exact own|].
  eapply verdict_trans; [now apply (hooked_moves sig kit stable w w' s moved)|now apply absorb_hook].
Qed.

Fixpoint judge_subst t A (d : oktm w D t A) {struct t} :
  verdict_le (observe w D t) (observe w' G (subst_tm K t s))
with judges_subst x E ks (d : oksub w D x E ks) {struct x} :
  Forall2 verdict_le (observes w D x) (observes w' G (compose K x s)).
Proof.
  - apply (judge_subst_own t A d).
    pose proof (ok_candidate sig kit w D _ A d) as found.
    destruct t as [i|E B x|k|k ix x].
    + cbn [own_marks subst_tm]. split; cbn [jinv jps]; intros yes;
        apply has_mark_at in yes as (tag & present & test); destruct tag; try discriminate.
      * exact (proj2 (satisfied_at sig kit w' G s _ i inv marked present)).
      * exact (proj2 (satisfied_at sig kit w' G s _ i ps_mark marked present)).
    + assert (parts : { E' : Ctx K & oksub w D x E' [] } * (sub_len K x = len E) * scoped_ty (len E) B).
      { inversion d; subst. split; [split|].
        - now exists E.
        - now apply (ok_sub_scope w D x E []).
        - eapply ok_ty_scope; eassumption. }
      destruct parts as [[[E' dx] size] scope]. cbn [candidate subst_tm] in *. injection found as <-.
      eapply verdict_trans; [|eapply absorb_own; reflexivity]. cbn [own_marks].
      apply (coherence_le sig kit w w' (fun t => subst_tm K t s)).
      * exact (judges_subst x E' [] dx).
      * apply (sub_terms_compose sig).
      * now apply grades_move.
    + apply verdict_no_marks.
    + cbn [candidate subst_tm own_marks] in *. destruct (head k ix) as [r|] eqn:at_k; [|apply verdict_no_marks].
      assert (dx : oksub w D x (arity r) (arity_marks r)).
      { inversion d as [| |? ? ? r' ? found' dx]; subst. rewrite at_k in found'.
        now injection found' as <-. }
      pose proof (judges_subst x _ _ dx) as related.
      eapply verdict_trans; [|eapply absorb_own; cbn [candidate]; now rewrite at_k].
      cbn [own_marks]. rewrite at_k. split; cbn [jinv jps]; [|apply le_same].
      apply or_le; [apply le_same|]. unfold lifts_inv, bool_implies. rewrite !andb_true_iff.
      intros [[lift [bound scope]] all].
      apply (proj2 (proj2 (proj2 (scope_test (room w))))) in scope.
      rewrite compose_length. split; [split; [exact lift|]; split; [exact bound|]|].
      * apply (scope_test (room w')), (lookups_scoped sig). rewrite compose_length. intros i below.
        rewrite lookup_compose by exact below. apply (moved_scope sig kit w w' s moved).
        now apply scoped_lookup.
      * rewrite !forallb_forall in *. intros h present.
        specialize (all h present). destruct h as [| | | |E' ks' n A' tags []]; try exact all.
        refine (proj1 (proj2 (proj2 (proj2 (proj2 (judge_mono sig kit stable)))) ix _ _ _ _ _) all).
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

Lemma ok_sub_term w G s D ns : oksub w G s D ns -> forall i, i < sub_len K s ->
  { A : Ty K & oktm w G (sub_lookup K s i) A }.
Proof.
  intros typed. induction typed as [w G ns wf marked|w G s D t A ns prefix IH term marked]; intros i bound.
  - cbn [sub_len] in bound. lia.
  - cbn [sub_lookup]. destruct (Nat.eqb i (sub_len K s)) eqn:last; [now exists (subst_ty A s)|].
    apply Nat.eqb_neq in last. apply IH. cbn [sub_len] in bound. lia.
Qed.

Lemma requirement_subst w w' D G s t A tag : carries sig kit w s w' ->
  oktm w D t A -> oksub w' G s D (given sig w) ->
  requirement w D t tag = true -> requirement w' G (subst_tm K t s) tag = true.
Proof.
  intros moved typed sub. destruct (judge_subst w w' D G s moved sub t A typed) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|].
  exact (object_ok_le sig kit kit w w' _ grade t (grades_move sig kit stable w w' s moved)).
Qed.

Lemma satisfies_compose w w' D x E ks G s : carries sig kit w s w' ->
  oksub w D x E ks -> oksub w' G s D (given sig w) -> satisfies w' G (compose K x s) ks = true.
Proof.
  intros moved inner outer. pose proof (ok_sub_marks sig kit w D x E ks inner) as old.
  unfold satisfies_marks. rewrite forallb_forall. intros [i tag] present.
  destruct (satisfied_at sig kit w D x ks i tag old present) as [bound marked].
  rewrite compose_length, lookup_compose by exact bound.
  apply andb_true_iff. split; [now apply Nat.ltb_lt|].
  destruct (ok_sub_term w D x E ks inner i bound) as [A typed].
  exact (requirement_subst w w' D G s _ A tag moved typed outer marked).
Qed.

Fixpoint ok_tm_carry w D t A (d : oktm w D t A) {struct d} : len D <= room w ->
  forall w' G s, carries sig kit w s w' -> oksub w' G s D (given sig w) ->
  oktm w' G (subst_tm K t s) (subst_ty A s)
with ok_sub_carry w D x E ks (d : oksub w D x E ks) {struct d} : len D <= room w -> closed_context E ->
  forall w' G s, carries sig kit w s w' -> oksub w' G s D (given sig w) ->
  oksub w' G (compose K x s) E ks.
Proof.
  - destruct d as [D i A wf found|D E A t u x p wf a allowed dx|D k ix r x found dx hs]; intros fits w' G s moved sub.
    + exact (ok_lookup_sub w' G s D _ sub (ok_ctx_closed w D wf) i A found).
    + cbn [subst_tm]. rewrite subst_ty_assoc.
      * exact (ok_coh sig kit w' G E A t u (compose K x s) p wf a allowed
          (ok_sub_carry w D x E [] dx fits (ok_ctx_closed _ E wf) w' G s moved sub)).
      * rewrite (proj2 (ok_sub_scope w D x E [] dx)). exact (ok_ty_scope _ E _ a).
    + destruct (head_scope (rule_of kit) k ix r found) as [bound [closed scope]].
      pose proof (ok_sub_scope w D x _ _ dx) as [scope_x size].
      cbn [subst_tm]. rewrite subst_ty_assoc by (now rewrite size).
      apply ok_former; [exact found|exact (ok_sub_carry w D x _ _ dx fits closed w' G s moved sub)|].
      refine (ok_premises_mono _ _ _ _ hs _ (premises_at_room w D x k ix r found dx) _).
      apply premises_at_subst; [exact moved|exact (scoped_room w D x fits scope_x)|].
      exact (judges_subst w w' D G s moved sub x _ _ dx).
  - intros fits closed w' G s moved sub.
    pose proof (satisfies_compose w w' D x E ks G s moved d sub) as marked.
    destruct d as [D ks wf old|D x E t A ks dx dt old].
    + exact (ok_nil sig kit w' G ks (ok_sub_ambient sig kit w' G s D _ sub) marked).
    + cbn [compose]. apply ok_snoc.
      * exact (ok_sub_carry w D x E [] dx fits (closed_context_prefix E A closed) w' G s moved sub).
      * rewrite <- subst_ty_assoc; [exact (ok_tm_carry w D t _ dt fits w' G s moved sub)|].
        rewrite (proj2 (ok_sub_scope w D x E [] dx)). exact (closed_context_last E A closed).
      * exact marked.
Qed.

Theorem ok_ty_carry w D A (d : okty w D A) : len D <= room w ->
  forall w' G s, carries sig kit w s w' -> oksub w' G s D (given sig w) -> okty w' G (subst_ty A s).
Proof.
  destruct d as [D wf|D A t u dt du]; intros fits w' G s moved sub.
  - apply ok_star. exact (ok_sub_ambient sig kit w' G s D _ sub).
  - cbn [subst_ty]. apply ok_arr;
      [exact (ok_tm_carry w D t A dt fits w' G s moved sub)|exact (ok_tm_carry w D u A du fits w' G s moved sub)].
Qed.

(* A world for the context G *)
Definition fitting w (G : Ctx K) := len G <= room w /\ scoped_sub (size sig w) (values sig w).
Lemma fitting_top ms (G : Ctx K) : fitting (top sig ms (len G)) G.
Proof. split; [unfold Worlds.room; cbn [top values]; now rewrite id_sub_len|now apply id_sub_scoped]. Qed.

(* Typing with marked variables: substitution *)
Lemma substitution_carries w G s D ms : fitting w G -> oksub w G s D ms ->
  carries sig kit (top sig ms (len D)) s w.
Proof.
  intros [fits good] ds. destruct (ok_sub_scope w G s D ms ds) as [scope size].
  pose proof (scoped_room w G s fits scope) as scope'.
  apply carries_top; [now rewrite size|exact scope'|exact good|].
  intros i g below here.
  destruct (satisfied_at sig kit w G s ms i _ (ok_sub_marks _ _ _ _ _ _ _ ds) here) as [bound marked].
  apply object_ok_at in marked as (g' & le & marked). exists g'. split; [exact le|].
  unfold grades in marked.
  now rewrite (proj2 (proj1 (proj2 (scope_test (room w))) _) (scoped_lookup _ s i bound scope')) in marked.
Qed.

Theorem ok_tm_subst ms D t A : oktm (top sig ms (len D)) D t A ->
  forall w G s, fitting w G -> oksub w G s D ms -> oktm w G (subst_tm K t s) (subst_ty A s).
Proof.
  intros d w G s fits ds. eapply ok_tm_carry; [exact d|apply fitting_top| |exact ds].
  exact (substitution_carries w G s D ms fits ds).
Qed.
Theorem ok_ty_subst ms D A : okty (top sig ms (len D)) D A ->
  forall w G s, fitting w G -> oksub w G s D ms -> okty w G (subst_ty A s).
Proof.
  intros d w G s fits ds. eapply ok_ty_carry; [exact d|apply fitting_top| |exact ds].
  exact (substitution_carries w G s D ms fits ds).
Qed.
Theorem ok_sub_compose ms D x E ks : oksub (top sig ms (len D)) D x E ks -> closed_context E ->
  forall w G s, fitting w G -> oksub w G s D ms -> oksub w G (compose K x s) E ks.
Proof.
  intros d closed w G s fits ds. eapply ok_sub_carry; [exact d|apply fitting_top|exact closed| |exact ds].
  exact (substitution_carries w G s D ms fits ds).
Qed.
End Stable.
End Metatheory.
