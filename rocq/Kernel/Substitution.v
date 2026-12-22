From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Marks Kernel.Typing.
Import ListNotations.

(* Weakening, monotonicity in the marks and substitution, for every table of
   formers. No former has an obligation here. *)
Section Metatheory.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (rule_of : K -> Data K -> option (rule K)).
Local Notation head := (head rule_of).
Local Notation observe := (kernel_judge sig rule_of).
Local Notation observes := (kernel_judges sig rule_of).
Local Notation satisfies := (satisfies_marks sig rule_of).
Local Notation requirement := (satisfies_mark sig rule_of).
Local Notation argument_marks := (argument_marks sig rule_of).
Local Notation okctx := (ok_ctx sig rule_of).
Local Notation okty := (ok_ty sig rule_of).
Local Notation oktm := (ok_tm sig rule_of).
Local Notation oksub := (ok_sub sig rule_of).
Local Notation okpremises := (ok_premises sig rule_of).

(* Scope *)
Fixpoint ok_lookup_scope ms G (d : okctx ms G) i A
    (found : lookup G i = Some A) {struct d} : scoped_ty i A
with ok_ty_scope ms G A (d : okty ms G A) {struct d} : scoped_ty (len G) A
with ok_tm_scope ms G t A (d : oktm ms G t A) {struct d} : scoped_tm (len G) t /\ scoped_ty (len G) A
with ok_sub_scope ms G s D ns (d : oksub ms G s D ns) {struct d} :
    scoped_sub (len G) s /\ sub_len K s = len D.
Proof.
  - destruct d as [|G B w b]; [discriminate|]. cbn [lookup] in found.
    destruct (Nat.eqb i (len G)) eqn:test.
    + apply Nat.eqb_eq in test. subst i. injection found as <-. exact (ok_ty_scope ms G B b).
    + exact (ok_lookup_scope ms G w i A found).
  - destruct d as [G w|G A t u dt du]; [exact I|].
    destruct (ok_tm_scope ms G t A dt), (ok_tm_scope ms G u A du). now repeat split.
  - destruct d as [G i A w found|G D A t u s p w a allowed ds|G k ix r s found ds hs].
    + pose proof (lookup_bound G i A found) as bound. split; [exact bound|].
      exact (proj1 (scoped_mono i (len G)) A (ok_lookup_scope ms G w i A found) ltac:(lia)).
    + destruct (ok_sub_scope ms G s D [] ds) as [scope len_s]. split; [exact scope|].
      apply (proj1 (subst_scoped (len G) s scope)). rewrite len_s.
      exact (ok_ty_scope [] D (arr A t u) a).
    + destruct (ok_sub_scope ms G s _ _ ds) as [scope len_s]. split; [exact scope|].
      apply (proj1 (subst_scoped (len G) s scope)). rewrite len_s.
      now apply (head_scope rule_of k ix r).
  - destruct d as [G ns w marked|G s D t A ns ds dt marked]; [now split|].
    destruct (ok_sub_scope ms G s D [] ds) as [scope len_s].
    split; [exact (conj scope (proj1 (ok_tm_scope ms G t _ dt)))|].
    cbn [sub_len len]. now rewrite len_s.
Qed.

Lemma ok_ctx_closed ms G : okctx ms G -> closed_context G.
Proof. intros w i A. now apply (ok_lookup_scope ms G). Qed.

Lemma parameters_bound ms G s k ix r :
  head k ix = Some r -> oksub ms G s (arity r) (arity_marks r) -> parameters r <= sub_len K s.
Proof.
  intros found ds. rewrite (proj2 (ok_sub_scope _ _ _ _ _ ds)).
  now apply (head_scope rule_of k ix r).
Qed.

(* More marks in the context: the same derivations *)
Lemma requirement_mono ms ns G t tag : marks_le ms ns ->
  requirement ms G t tag = true -> requirement ns G t tag = true.
Proof.
  intros le. destruct (proj1 (proj2 (judge_mono sig rule_of)) t ms ns G le) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|exact (object_mono sig ms ns le grade t)].
Qed.

Lemma satisfies_mono ms ns G s ks : marks_le ms ns ->
  satisfies ms G s ks = true -> satisfies ns G s ks = true.
Proof.
  intros le. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. exact (requirement_mono ms ns G _ tag le marked).
Qed.

Lemma argument_marks_mono ms ns G s r : marks_le ms ns ->
  marks_le (argument_marks ms G s r) (argument_marks ns G s r).
Proof.
  intros le. apply (parameter_marks_le sig ms ns (fun t => t)); [|reflexivity|now apply object_mono].
  now apply (judge_mono sig rule_of).
Qed.

Fixpoint ok_ctx_mono ms G (d : okctx ms G) {struct d} : forall ns, marks_le ms ns -> okctx ns G
with ok_ty_mono ms G A (d : okty ms G A) {struct d} : forall ns, marks_le ms ns -> okty ns G A
with ok_tm_mono ms G t A (d : oktm ms G t A) {struct d} : forall ns, marks_le ms ns -> oktm ns G t A
with ok_sub_mono ms G s D ks (d : oksub ms G s D ks) {struct d} :
  forall ns, marks_le ms ns -> oksub ns G s D ks
with ok_premises_mono ms p ix hs (d : okpremises ms p ix hs) {struct d} :
  forall ns, marks_le ms ns -> okpremises ns p ix hs.
Proof.
  - destruct d as [|G A w a]; intros ns le; [constructor|].
    apply ok_extend; [exact (ok_ctx_mono ms G w ns le)|exact (ok_ty_mono ms G A a ns le)].
  - destruct d as [G w|G A t u dt du]; intros ns le.
    + apply ok_star. exact (ok_ctx_mono ms G w ns le).
    + apply ok_arr; [exact (ok_tm_mono ms G t A dt ns le)|exact (ok_tm_mono ms G u A du ns le)].
  - destruct d as [G i A w found|G D A t u s p w a allowed ds|G k ix r s found ds hs]; intros ns le.
    + apply ok_var; [exact (ok_ctx_mono ms G w ns le)|exact found].
    + apply ok_coh; try assumption. exact (ok_sub_mono ms G s D [] ds ns le).
    + apply ok_former; [exact found|exact (ok_sub_mono ms G s _ _ ds ns le)|].
      exact (ok_premises_mono _ _ _ _ hs _ (argument_marks_mono ms ns G s r le)).
  - destruct d as [G ks w marked|G s D t A ks ds dt marked]; intros ns le;
      pose proof (satisfies_mono ms ns G _ ks le marked) as still.
    + apply ok_nil; [exact (ok_ctx_mono ms G w ns le)|exact still].
    + apply ok_snoc; [exact (ok_sub_mono ms G s D [] ds ns le)|
                      exact (ok_tm_mono ms G t _ dt ns le)|exact still].
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs];
      intros ns le; [constructor|..];
      pose proof (premise_marks_le p ms ns ks le) as le'.
    + apply premise_ctx; [exact (ok_ctx_mono _ _ a _ le')|exact (ok_premises_mono _ _ _ _ hs ns le)].
    + apply premise_ty; [exact (ok_ty_mono _ _ _ a _ le')|exact (ok_premises_mono _ _ _ _ hs ns le)].
    + apply premise_tm; [exact (ok_tm_mono _ _ _ _ a _ le')| |exact (ok_premises_mono _ _ _ _ hs ns le)].
      rewrite forallb_forall in *. intros tag present.
      exact (requirement_mono _ _ D t tag le' (marked tag present)).
    + apply premise_sub; [exact (ok_sub_mono _ _ _ _ _ a _ le')|exact (ok_premises_mono _ _ _ _ hs ns le)].
    + apply (premise_item sig rule_of ns p ix D ks n t); [exact found|exact (ok_tm_mono _ _ _ _ a _ le')| |
        exact (ok_premises_mono _ _ _ _ hs ns le)].
      rewrite forallb_forall in *. intros tag present.
      exact (requirement_mono _ _ D t tag le' (marked tag present)).
Qed.

(* Weakening. Levels do not move, so terms and marks are unchanged. *)
Fixpoint judge_weaken ms G B t (scope : scoped_tm (len G) t) {struct t} :
  observe ms (extend G B) t = observe ms G t
with judges_weaken ms G B s (scope : scoped_sub (len G) s) {struct s} :
  observes ms (extend G B) s = observes ms G s.
Proof.
  - destruct t as [i|D A s|k|k ix s]; try reflexivity.
    + cbn [kernel_judge judge lookup]. cbn [scoped_tm] in scope.
      assert (test : Nat.eqb i (len G) = false) by (apply Nat.eqb_neq; lia).
      now rewrite test.
    + exact (f_equal (fun args => kernel_coherence sig rule_of ms D A args s)
        (judges_weaken ms G B s scope)).
    + rewrite !judge_former. now rewrite (judges_weaken ms G B s scope).
  - destruct s as [|s t]; [reflexivity|]. destruct scope as [prefix term].
    exact (f_equal2 (fun args last => args ++ [last])
      (judges_weaken ms G B s prefix) (judge_weaken ms G B t term)).
Qed.

Lemma satisfies_weaken ms G B s ns :
  scoped_sub (len G) s -> satisfies ms G s ns = true -> satisfies ms (extend G B) s ns = true.
Proof.
  intros scoped. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. apply Nat.ltb_lt in bound.
  pose proof (judge_weaken ms G B _ (scoped_lookup (len G) s i bound scoped)) as same.
  destruct tag; cbn [satisfies_mark] in *; now rewrite ?same.
Qed.

Fixpoint ok_ty_weaken ms G A (d : okty ms G A) {struct d} :
  forall B, okctx ms (extend G B) -> okty ms (extend G B) A
with ok_tm_weaken ms G t A (d : oktm ms G t A) {struct d} :
  forall B, okctx ms (extend G B) -> oktm ms (extend G B) t A
with ok_sub_weaken ms G s D ns (d : oksub ms G s D ns) {struct d} :
  forall B, okctx ms (extend G B) -> oksub ms (extend G B) s D ns.
Proof.
  - destruct d as [G w|G A t u l r]; intros B extended; [now constructor|].
    apply ok_arr; [exact (ok_tm_weaken ms G t A l B extended)|exact (ok_tm_weaken ms G u A r B extended)].
  - destruct d as [G i A w found|G D A t u s p w a allowed ds|G k ix r s found ds hs]; intros B extended.
    + apply ok_var; [exact extended|now apply lookup_extend].
    + apply ok_coh; try assumption. exact (ok_sub_weaken ms G s D [] ds B extended).
    + apply ok_former; [exact found|exact (ok_sub_weaken ms G s _ _ ds B extended)|].
      unfold Typing.argument_marks.
      now rewrite judges_weaken by exact (proj1 (ok_sub_scope ms G s _ _ ds)).
  - intros B extended.
    pose proof (satisfies_weaken ms G B s ns (proj1 (ok_sub_scope ms G s D ns d))
      (ok_sub_marks sig rule_of ms G s D ns d)) as marked.
    destruct d as [G ns w old|G s D t A ns ds dt old]; [now apply ok_nil|].
    apply ok_snoc; [exact (ok_sub_weaken ms G s D [] ds B extended)|
                    exact (ok_tm_weaken ms G t _ dt B extended)|exact marked].
Qed.

(* Substitution *)
Lemma ok_lookup_sub ms G s D ns (ds : oksub ms G s D ns) : closed_context D ->
  forall i A, lookup D i = Some A -> oktm ms G (sub_lookup K s i) (subst_ty A s).
Proof.
  induction ds as [ms G ns w marked|ms G s D t B ns ds IH dt marked]; intros closed i A found; [discriminate|].
  cbn [lookup] in found. cbn [sub_lookup].
  pose proof (closed_context_prefix D B closed) as prefix.
  rewrite (proj2 (ok_sub_scope ms G s D [] ds)).
  assert (bound : i <= len D).
  { destruct (Nat.eqb i (len D)) eqn:test; [apply Nat.eqb_eq in test; lia|].
    pose proof (lookup_bound D i A found). lia. }
  destruct (Nat.eqb i (len D)) eqn:test.
  - injection found as <-. rewrite subst_ty_extend; [exact dt|].
    rewrite (proj2 (ok_sub_scope ms G s D [] ds)). exact (closed_context_last D B closed).
  - rewrite subst_ty_extend; [exact (IH prefix i A found)|].
    rewrite (proj2 (ok_sub_scope ms G s D [] ds)).
    exact (proj1 (scoped_mono i (len D)) A (prefix i A found) bound).
Qed.

Lemma satisfied_objects ms ns G s : satisfies ns G s ms = true ->
  obj_le sig ms ns (fun t => subst_tm K t s).
Proof.
  intros marked h t yes. apply object_grade in yes as (x & -> & yes).
  apply has_mark_at in yes as (tag & present & test).
  destruct (satisfied_at sig rule_of ns G s ms x tag marked present) as [_ given].
  destruct tag as [| |k]; try discriminate. cbn [satisfies_mark subst_tm] in *.
  apply object_grade in given as (y & -> & given). apply object_grade. exists y. split; [reflexivity|].
  apply has_mark_at in given as (tag & at_y & test'). apply has_mark_at. exists tag.
  split; [exact at_y|]. exact (mark_test_trans (grpd h) (grpd k) tag test test').
Qed.

Lemma object_rule_subst ms ns G s A : satisfies ns G s ms = true ->
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ns (Some (subst_ty A s))).
Proof.
  intros marked. cbn [obj_rule]. destruct (endpoints A) as [[t u]|] eqn:ends; [|discriminate].
  rewrite (subst_endpoints sig A s t u ends), (subst_dim sig).
  apply and_le; [apply (satisfied_objects ms ns G s marked)|apply le_same].
Qed.

Lemma object_rule_judge ms G t A : candidate sig rule_of G t = Some A ->
  bool_implies (obj_rule sig ms (Some A)) (jinv (observe ms G t)).
Proof.
  destruct t as [i|D B s|k|k ix s]; cbn [candidate].
  - intros found. cbn [kernel_judge judge jinv]. rewrite found. unfold bool_implies.
    rewrite orb_true_iff. tauto.
  - intros [= <-]. destruct B; [discriminate|]. cbn [kernel_judge kernel_coherence coherence_marks jinv].
    unfold bool_implies. rewrite !orb_true_iff. tauto.
  - discriminate.
  - rewrite judge_former. destruct (head k ix) as [r|]; [|discriminate]. intros [= <-].
    cbn [former_verdict object_verdict jinv]. unfold bool_implies. rewrite orb_true_iff. tauto.
Qed.

Lemma pseudo_of_inv ms G t A : candidate sig rule_of G t = Some A ->
  bool_implies (jinv (observe ms G t) && dim_at_least_two sig (Some A)) (jps (observe ms G t)).
Proof.
  destruct t as [i|D B s|k|k ix s]; cbn [candidate].
  - intros found. cbn [kernel_judge judge jinv jps]. rewrite found. unfold bool_implies.
    rewrite orb_true_iff. tauto.
  - intros [= <-]. destruct B; [discriminate|]. cbn [kernel_judge kernel_coherence coherence_marks jinv jps].
    unfold bool_implies. rewrite !andb_true_iff, !orb_true_iff. tauto.
  - discriminate.
  - rewrite judge_former. destruct (head k ix) as [r|]; [|discriminate]. intros [= <-].
    cbn [former_verdict object_verdict jinv jps]. unfold bool_implies. rewrite orb_true_iff. tauto.
Qed.

Lemma argument_marks_subst ms ns G D s x r :
  satisfies ns G s ms = true -> parameters r <= sub_len K x ->
  Forall2 verdict_le (observes ms D x) (observes ns G (compose K x s)) ->
  marks_le (argument_marks ms D x r) (argument_marks ns G (compose K x s) r).
Proof.
  intros marked bound related. apply (parameter_marks_le sig ms ns (fun t => subst_tm K t s)).
  - exact related.
  - intros i below. apply lookup_compose. lia.
  - now apply satisfied_objects with (G := G).
Qed.

Section JudgeSubstitution.
Context (ms ns : marks) (D G : Ctx K) (s : Sub K) (sub : oksub ns G s D ms).
Let marked := ok_sub_marks sig rule_of ns G s D ms sub.

Fixpoint judge_subst t A (d : oktm ms D t A) {struct t} :
  verdict_le (observe ms D t) (observe ns G (subst_tm K t s))
with judges_subst x E ks (d : oksub ms D x E ks) {struct x} :
  Forall2 verdict_le (observes ms D x) (observes ns G (compose K x s)).
Proof.
  - destruct t as [i|E B x|k|k ix x].
    + pose proof (ok_tm_ambient sig rule_of ms D _ A d) as w.
      pose proof (ok_candidate sig rule_of ms D _ A d) as found. cbn [candidate] in found.
      pose proof (ok_candidate sig rule_of ns G _ _
        (ok_lookup_sub ns G s D ms sub (ok_ctx_closed ms D w) i A found)) as typed.
      cbn [subst_tm].
      assert (kept : bool_implies (jinv (observe ms D (var i))) (jinv (observe ns G (sub_lookup K s i)))).
      { cbn [kernel_judge judge jinv]. rewrite found. intros yes. apply orb_true_iff in yes as [direct|object].
        - apply has_mark_at in direct as (tag & present & test). destruct tag; try discriminate.
          exact (proj2 (satisfied_at sig rule_of ns G s ms i inv marked present)).
        - apply (object_rule_judge ns G _ _ typed). now apply (object_rule_subst ms ns G s A marked). }
      split; [exact kept|]. cbn [kernel_judge judge jps]. rewrite found. intros yes.
      apply orb_true_iff in yes as [direct|derived].
      * apply has_mark_at in direct as (tag & present & test). destruct tag; try discriminate.
        exact (proj2 (satisfied_at sig rule_of ns G s ms i ps_mark marked present)).
      * apply andb_true_iff in derived as [invertible grade]. apply (pseudo_of_inv ns G _ _ typed).
        apply andb_true_iff. split.
        -- apply kept. cbn [kernel_judge judge jinv]. now rewrite found.
        -- cbn [dim_at_least_two] in *. now rewrite (subst_dim sig).
    + assert (parts : { E' : Ctx K & oksub ms D x E' [] } * (sub_len K x = len E) * scoped_ty (len E) B).
      { inversion d; subst. split; [split|].
        - now exists E.
        - now apply (ok_sub_scope ms D x E []).
        - eapply ok_ty_scope; eassumption. }
      destruct parts as [[[E' dx] size] scope]. cbn [subst_tm kernel_judge].
      apply (coherence_le sig rule_of ms ns (fun t => subst_tm K t s)).
      * exact (judges_subst x E' [] dx).
      * apply (sub_terms_compose sig).
      * exact (satisfied_objects ms ns G s marked).
      * rewrite <- subst_ty_assoc by (now rewrite size). now apply (object_rule_subst ms ns G s).
    + apply verdict_no_marks.
    + cbn [subst_tm]. rewrite !judge_former. destruct (head k ix) as [r|] eqn:found; [|apply verdict_no_marks].
      assert (dx : oksub ms D x (arity r) (arity_marks r)).
      { inversion d as [| |? ? ? r' ? found' dx]; subst. rewrite found in found'.
        now injection found' as <-. }
      pose proof (judges_subst x _ _ dx) as related.
      assert (scope : scoped_ty (sub_len K x) (result r)).
      { rewrite (proj2 (ok_sub_scope ms D x _ _ dx)). now apply (head_scope rule_of k ix r). }
      apply object_verdict_le.
      * now rewrite !(subst_dim sig).
      * rewrite <- subst_ty_assoc by exact scope. now apply (object_rule_subst ms ns G s).
      * split; cbn [jinv jps]; [|apply le_same].
        apply or_le; [apply le_same|]. apply and_le; [apply le_same|].
        unfold bool_implies. rewrite !forallb_forall. intros all h present.
        specialize (all h present). destruct h as [| | | |E' ks' n A' tags []]; try exact all.
        refine (proj1 (proj2 (proj2 (proj2 (proj2 (judge_mono sig rule_of)))) ix _ _ _ _ _) all).
        apply premise_marks_le.
        apply (argument_marks_subst ms ns G D s x r marked); [|exact related].
        exact (parameters_bound ms D x k ix r found dx).
  - destruct x as [|x t]; [constructor|]. cbn [kernel_judges compose].
    assert (parts : { E' : Ctx K & oksub ms D x E' [] } * { A : Ty K & oktm ms D t A }).
    { inversion d; subst. split; eexists; eassumption. }
    destruct parts as [[E' dx] [A dt]].
    apply Forall2_app; [exact (judges_subst x E' [] dx)|].
    constructor; [exact (judge_subst t A dt)|constructor].
Qed.
End JudgeSubstitution.

Lemma ok_sub_term ms G s D ns : oksub ms G s D ns -> forall i, i < sub_len K s ->
  { A : Ty K & oktm ms G (sub_lookup K s i) A }.
Proof.
  intros typed. induction typed as [ms G ns w marked|ms G s D t A ns prefix IH term marked]; intros i bound.
  - cbn [sub_len] in bound. lia.
  - cbn [sub_lookup]. destruct (Nat.eqb i (sub_len K s)) eqn:last; [now exists (subst_ty A s)|].
    apply Nat.eqb_neq in last. apply IH. cbn [sub_len] in bound. lia.
Qed.

Lemma requirement_subst ms ns D G s t A tag : oktm ms D t A -> oksub ns G s D ms ->
  requirement ms D t tag = true -> requirement ns G (subst_tm K t s) tag = true.
Proof.
  intros typed sub. destruct (judge_subst ms ns D G s sub t A typed) as [invertible pseudo].
  destruct tag; [exact invertible|exact pseudo|].
  exact (satisfied_objects ms ns G s (ok_sub_marks _ _ _ _ _ _ _ sub) grade t).
Qed.

Lemma satisfies_compose ms ns D x E ks G s :
  oksub ms D x E ks -> oksub ns G s D ms -> satisfies ns G (compose K x s) ks = true.
Proof.
  intros inner outer. pose proof (ok_sub_marks sig rule_of ms D x E ks inner) as old.
  unfold satisfies_marks. rewrite forallb_forall. intros [i tag] present.
  destruct (satisfied_at sig rule_of ms D x ks i tag old present) as [bound marked].
  rewrite compose_length, lookup_compose by exact bound.
  apply andb_true_iff. split; [now apply Nat.ltb_lt|].
  destruct (ok_sub_term ms D x E ks inner i bound) as [A typed].
  exact (requirement_subst ms ns D G s _ A tag typed outer marked).
Qed.

Fixpoint ok_tm_subst ms D t A (d : oktm ms D t A) {struct d} :
  forall ns G s, oksub ns G s D ms -> oktm ns G (subst_tm K t s) (subst_ty A s)
with ok_sub_compose ms D x E ks (d : oksub ms D x E ks) {struct d} : closed_context E ->
  forall ns G s, oksub ns G s D ms -> oksub ns G (compose K x s) E ks.
Proof.
  - destruct d as [D i A w found|D E A t u x p w a allowed dx|D k ix r x found dx hs]; intros ns G s sub.
    + exact (ok_lookup_sub ns G s D ms sub (ok_ctx_closed ms D w) i A found).
    + cbn [subst_tm]. rewrite subst_ty_assoc.
      * exact (ok_coh sig rule_of ns G E A t u (compose K x s) p w a allowed
          (ok_sub_compose ms D x E [] dx (ok_ctx_closed [] E w) ns G s sub)).
      * rewrite (proj2 (ok_sub_scope ms D x E [] dx)). exact (ok_ty_scope [] E _ a).
    + destruct (head_scope rule_of k ix r found) as [bound [closed scope]].
      pose proof (proj2 (ok_sub_scope ms D x _ _ dx)) as size.
      cbn [subst_tm]. rewrite subst_ty_assoc by (now rewrite size).
      apply ok_former; [exact found|exact (ok_sub_compose ms D x _ _ dx closed ns G s sub)|].
      refine (ok_premises_mono _ _ _ _ hs _ _). apply argument_marks_subst.
      * exact (ok_sub_marks sig rule_of ns G s D ms sub).
      * now rewrite size.
      * exact (judges_subst ms ns D G s sub x _ _ dx).
  - intros closed ns G s sub.
    pose proof (satisfies_compose ms ns D x E ks G s d sub) as marked.
    destruct d as [D ks w old|D x E t A ks dx dt old].
    + exact (ok_nil sig rule_of ns G ks (ok_sub_ambient sig rule_of ns G s D ms sub) marked).
    + cbn [compose]. apply ok_snoc.
      * exact (ok_sub_compose ms D x E [] dx (closed_context_prefix E A closed) ns G s sub).
      * rewrite <- subst_ty_assoc; [exact (ok_tm_subst ms D t _ dt ns G s sub)|].
        rewrite (proj2 (ok_sub_scope ms D x E [] dx)). exact (closed_context_last E A closed).
      * exact marked.
Qed.

Theorem ok_ty_subst ms D A (d : okty ms D A) ns G s :
  oksub ns G s D ms -> okty ns G (subst_ty A s).
Proof.
  destruct d as [D w|D A t u dt du]; intros sub.
  - apply ok_star. exact (ok_sub_ambient sig rule_of ns G s D ms sub).
  - cbn [subst_ty]. apply ok_arr;
      [exact (ok_tm_subst ms D t A dt ns G s sub)|exact (ok_tm_subst ms D u A du ns G s sub)].
Qed.

End Metatheory.
