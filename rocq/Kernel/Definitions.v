From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Weakening Subst GraySupport GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* Opaque definitions (spec 1.6). An application shows its arity, type and marks,
   and no rule reads the body. Unfolding every definition gives a derivation in
   the kernel without definitions, with the same type and at least the marks. *)
Section Definitions.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (base : K -> Data K -> option (rule K)).

Record definition := {
  def_arity : Ctx K;
  def_marks : marks;
  def_result : Ty K;
  def_declared : verdict;
  def_body : Tm K                    (* with earlier definitions unfolded *)
}.
Definition definitions := K -> option definition.

Definition def_rule (d : definition) : rule K :=
  {| parameters := 0; premises := []; arity := def_arity d; arity_marks := def_marks d;
     result := def_result d; declared := def_declared d; is_lift := false; shape := None |}.

Definition rule_with (defs : definitions) k ix : option (rule K) :=
  match defs k with
  | Some d => match ix with d_nil => Some (def_rule d) | _ => None end
  | None => base k ix
  end.

Section Unfold.
Context (defs : definitions).

Fixpoint unfold_ty (A : Ty K) : Ty K :=
  match A with
  | star => star
  | arr B t u => arr (unfold_ty B) (unfold_tm t) (unfold_tm u)
  end
with unfold_tm (t : Tm K) : Tm K :=
  match t with
  | var i => var i
  | cst k => cst k
  | coh D A s => coh (unfold_ctx D) (unfold_ty A) (unfold_sub s)
  | former k ix s =>
      let kept := former k (unfold_data ix) (unfold_sub s) in
      match defs k with
      | Some d => if Nat.eqb (sub_len K s) (len (def_arity d))
                  then subst_tm K (def_body d) (unfold_sub s) else kept
      | None => kept
      end
  end
with unfold_ctx (G : Ctx K) : Ctx K :=
  match G with
  | empty => empty
  | extend G A => extend (unfold_ctx G) (unfold_ty A)
  end
with unfold_sub (s : Sub K) : Sub K :=
  match s with
  | sub_empty => sub_empty
  | sub_extend r t => sub_extend (unfold_sub r) (unfold_tm t)
  end
with unfold_data (ix : Data K) : Data K :=
  match ix with
  | d_nil => d_nil
  | d_ctx G ms rest => d_ctx (unfold_ctx G) ms (unfold_data rest)
  | d_ty A rest => d_ty (unfold_ty A) (unfold_data rest)
  | d_tm t rest => d_tm (unfold_tm t) (unfold_data rest)
  | d_sub s rest => d_sub (unfold_sub s) (unfold_data rest)
  end.

Definition unfold_premise (h : premise K) : premise K :=
  match h with
  | has_ctx D ms => has_ctx (unfold_ctx D) ms
  | has_ty D ms A => has_ty (unfold_ctx D) ms (unfold_ty A)
  | has_tm D ms t A tags => has_tm (unfold_ctx D) ms (unfold_tm t) (unfold_ty A) tags
  | has_sub D ms s E ns => has_sub (unfold_ctx D) ms (unfold_sub s) (unfold_ctx E) ns
  | has_item D ms n A tags lifted => has_item (unfold_ctx D) ms n (unfold_ty A) tags lifted
  end.

Definition unfold_rule (r : rule K) : rule K :=
  {| parameters := parameters r; premises := map unfold_premise (premises r);
     arity := unfold_ctx (arity r); arity_marks := arity_marks r; result := unfold_ty (result r);
     declared := declared r; is_lift := is_lift r; shape := shape r |}.
End Unfold.

(* The one obligation of the other formers: a rule computed from unfolded data is
   the unfolded rule. It says that no rule looks for a definition in its index. *)
Definition plain (defs : definitions) := forall k ix r, base k ix = Some r -> defs k = None.
(* Bodies mention only their arity's variables; every registered table has
   this (body_scope below). Rules that test which variables their index uses
   need it. *)
Definition scoped_bodies (defs : definitions) :=
  forall k d, defs k = Some d -> scoped_tm (len (def_arity d)) (def_body d).
Definition natural := forall defs k ix r, plain defs -> scoped_bodies defs -> base k ix = Some r ->
  base k (unfold_data defs ix) = Some (unfold_rule defs r).

Record entry_ok (defs : definitions) (d : definition) : Type := {
  entry_body : ok_tm sig base (def_marks d) (unfold_ctx defs (def_arity d)) (def_body d)
    (unfold_ty defs (def_result d));
  entry_marks : verdict_le (def_declared d)
    (kernel_judge sig base (def_marks d) (unfold_ctx defs (def_arity d)) (def_body d))
}.

Section Conservative.
Context (naturality : natural) (defs : definitions) (separate : plain defs).
Context (entries : forall k d, defs k = Some d -> entry_ok defs d).
Local Notation uty := (unfold_ty defs).
Local Notation utm := (unfold_tm defs).
Local Notation uctx := (unfold_ctx defs).
Local Notation usub := (unfold_sub defs).
Local Notation udata := (unfold_data defs).
Local Notation full := (rule_with defs).

Lemma unfold_len G : len (uctx G) = len G.
Proof. induction G; cbn [unfold_ctx len]; congruence. Qed.

Lemma unfold_sub_len s : sub_len K (usub s) = sub_len K s.
Proof. induction s; cbn [unfold_sub sub_len]; congruence. Qed.

Lemma unfold_lookup G i : lookup (uctx G) i = option_map uty (lookup G i).
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [unfold_ctx lookup]. rewrite unfold_len.
  now destruct (Nat.eqb i (len G)).
Qed.

Lemma unfold_sub_lookup s i : sub_lookup K (usub s) i = utm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; [reflexivity|]. cbn [unfold_sub sub_lookup]. rewrite unfold_sub_len.
  now destruct (Nat.eqb i (sub_len K s)).
Qed.

Lemma unfold_dim A : dim K (uty A) = dim K A.
Proof. induction A; cbn [unfold_ty dim]; congruence. Qed.

Lemma body_scope k d : defs k = Some d -> scoped_tm (len (def_arity d)) (def_body d).
Proof.
  intros found. pose proof (ok_tm_scope sig base _ _ _ _ (entry_body defs d (entries k d found))) as [scope _].
  now rewrite unfold_len in scope.
Qed.

Lemma unfold_subst :
  (forall A s, uty (subst_ty A s) = subst_ty (uty A) (usub s)) /\
  (forall t s, utm (subst_tm K t s) = subst_tm K (utm t) (usub s)) /\
  (forall G : Ctx K, True) /\
  (forall r s, usub (compose K r s) = compose K (usub r) (usub s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose unfold_ty unfold_tm unfold_sub];
    try exact I; try (f_equal; auto; fail).
  - symmetry. apply unfold_sub_lookup.
  - rewrite compose_length. destruct (defs k) as [d|] eqn:found; [|cbn [subst_tm]; now rewrite H].
    destruct (Nat.eqb (sub_len K s) (len (def_arity d))) eqn:size; [|cbn [subst_tm]; now rewrite H].
    apply Nat.eqb_eq in size. rewrite H. symmetry. apply subst_tm_assoc.
    rewrite unfold_sub_len, size. exact (body_scope k d found).
Qed.

Lemma unfold_scope n :
  (forall A, scoped_ty n A -> scoped_ty n (uty A)) /\
  (forall t, scoped_tm n t -> scoped_tm n (utm t)) /\
  (forall G : Ctx K, True) /\
  (forall s, scoped_sub n s -> scoped_sub n (usub s)).
Proof.
  apply syntax_ind; cbn [scoped_ty scoped_tm scoped_sub unfold_ty unfold_tm unfold_sub]; intros; try tauto.
  destruct (defs k) as [d|] eqn:found; [|cbn [scoped_tm]; tauto].
  destruct (Nat.eqb (sub_len K s) (len (def_arity d))) eqn:size; [|cbn [scoped_tm]; tauto].
  apply Nat.eqb_eq in size. apply (subst_scoped n (usub s)); [tauto|].
  rewrite unfold_sub_len, size. exact (body_scope k d found).
Qed.

Lemma unfold_closed D : closed_context D -> closed_context (uctx D).
Proof.
  intros closed i A. rewrite unfold_lookup. destruct (lookup D i) as [B|] eqn:found; [|discriminate].
  intros [= <-]. apply (unfold_scope i). exact (closed i B found).
Qed.

Lemma unfold_head k ix r : defs k = None -> head full k ix = Some r ->
  head base k (udata ix) = Some (unfold_rule defs r).
Proof.
  intros other found. pose proof (head_scope full k ix r found) as [bound [closed scope]].
  apply head_rule in found. unfold rule_with in found. rewrite other in found.
  unfold head. rewrite (naturality defs k ix r separate body_scope found).
  assert (ok : rule_scoped (unfold_rule defs r) = true).
  { unfold rule_scoped, unfold_rule. cbn [parameters arity result].
    rewrite !andb_true_iff, Nat.leb_le, ctx_scope_test, (proj1 (scope_test _)), unfold_len.
    split; [exact bound|]. split; [now apply unfold_closed|now apply (unfold_scope (len (arity r)))]. }
  now rewrite ok.
Qed.

(* Pasting contexts contain only variables, so a definition never occurs in one. *)
Lemma unfold_dangling G i A : dangling G i A -> uctx G = G /\ uty A = A.
Proof.
  intros d. induction d as [|G x A d [ctx ty]|G f A x y d [ctx ty]]; [now split| |].
  - cbn [unfold_ctx unfold_ty unfold_tm]. now rewrite ctx, !ty.
  - cbn [unfold_ty unfold_tm] in ty. injection ty as ty. now split.
Qed.

Lemma unfold_pasting D : pasting D -> uctx D = D.
Proof. intros p. destruct p as [G i d]. exact (proj1 (unfold_dangling _ _ _ d)). Qed.

Lemma unfold_item n ix : item n (udata ix) = option_map utm (item n ix).
Proof.
  revert n. induction ix; intros n; cbn [unfold_data item]; auto. destruct n; [reflexivity|apply IHix].
Qed.

(* A coherence's data that passes the side condition mentions no definition. *)
Lemma unfold_shape :
  (forall A B, shape_ty full A = Some B -> shape_ty base (uty A) = Some B) /\
  (forall t u, shape_tm full t = Some u -> shape_tm base (utm t) = Some u) /\
  (forall G D, shape_ctx full G = Some D -> shape_ctx base (uctx G) = Some D) /\
  (forall s r, shape_sub full s = Some r -> shape_sub base (usub s) = Some r).
Proof.
  apply syntax_ind; simpl; intros; try assumption.
  - destruct (shape_ty full A), (shape_tm full t), (shape_tm full u); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (shape_ctx full G), (shape_ty full A), (shape_sub full s); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (head full k ix) as [r|] eqn:found; [|discriminate].
    destruct (defs k) as [d|] eqn:defined.
    + apply head_rule in found. unfold rule_with in found. rewrite defined in found.
      destruct ix; try discriminate. now injection found as <-.
    + simpl. rewrite (unfold_head k ix r defined found). simpl.
      destruct (shape r); [|discriminate]. destruct (shape_sub full s); [|discriminate].
      now rewrite (H _ eq_refl).
  - destruct (shape_ctx full G), (shape_ty full A); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
  - destruct (shape_sub full s), (shape_tm full t); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
Qed.

Lemma unfold_side case D A t u : shape_side full case D A t u = true ->
  shape_side base case (uctx D) (uty A) (utm t) (utm u) = true.
Proof.
  unfold shape_side. destruct unfold_shape as [tys [tms [ctxs _]]].
  destruct (shape_ctx full D) eqn:one; [|discriminate]. destruct (shape_ty full A) eqn:two; [|discriminate].
  destruct (shape_tm full t) eqn:three; [|discriminate]. destruct (shape_tm full u) eqn:four; [|discriminate].
  now rewrite (ctxs _ _ one), (tys _ _ two), (tms _ _ three), (tms _ _ four).
Qed.

Lemma unfold_objects ms : obj_le sig ms ms utm.
Proof. intros h t yes. apply object_grade in yes as (x & -> & yes). exact yes. Qed.

Lemma unfold_endpoints A t u : endpoints A = Some (t, u) -> endpoints (uty A) = Some (utm t, utm u).
Proof.
  revert t u. induction A as [|A IH a b]; intros t u ends; [discriminate|].
  destruct A as [|B p q]; [now inversion ends|exact (IH t u ends)].
Qed.

Lemma unfold_object_rule ms A :
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ms (Some (uty A))).
Proof.
  cbn [obj_rule]. destruct (endpoints A) as [[t u]|] eqn:ends; [|discriminate].
  rewrite (unfold_endpoints A t u ends), unfold_dim. apply and_le; [apply unfold_objects|apply le_same].
Qed.

Lemma unfold_sub_terms s : sub_terms sig (usub s) = map utm (sub_terms sig s).
Proof. induction s; [reflexivity|]. cbn [unfold_sub sub_terms]. now rewrite map_app, IHs. Qed.

Lemma verdict_with_object ms G t A v : candidate sig base G t = Some A ->
  verdict_le v (kernel_judge sig base ms G t) ->
  verdict_le (object_verdict sig ms A v) (kernel_judge sig base ms G t).
Proof.
  intros typed [invertible pseudo].
  assert (kept : bool_implies (jinv v || obj_rule sig ms (Some A)) (jinv (kernel_judge sig base ms G t))).
  { intros yes. apply orb_true_iff in yes as [yes|yes]; [exact (invertible yes)|].
    exact (object_rule_judge sig base ms G t A typed yes). }
  split; [exact kept|]. cbn [object_verdict jps]. intros yes.
  apply orb_true_iff in yes as [yes|yes]; [exact (pseudo yes)|].
  apply andb_true_iff in yes as [yes dims]. apply (pseudo_of_inv sig base ms G t A typed).
  apply andb_true_iff. split; [exact (kept yes)|exact dims].
Qed.

Lemma unfold_satisfies ms G s ns :
  Forall2 verdict_le (kernel_judges sig full ms G s) (kernel_judges sig base ms (uctx G) (usub s)) ->
  satisfies_marks sig full ms G s ns = true ->
  satisfies_marks sig base ms (uctx G) (usub s) ns = true.
Proof.
  intros related. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. rewrite unfold_sub_len.
  apply andb_true_iff in all as [bound marked]. rewrite bound. apply Nat.ltb_lt in bound.
  destruct (nth_verdict _ _ i related) as [invertible pseudo].
  rewrite !judges_nth in invertible, pseudo by (rewrite ?unfold_sub_len; exact bound).
  rewrite unfold_sub_lookup in *. destruct tag; [exact (invertible marked)|exact (pseudo marked)|].
  exact (unfold_objects ms grade _ marked).
Qed.

(* The lifted premises keep their marks. *)
Definition lifted_le env env' p ix (hs : list (premise K)) : Prop :=
  forall D ns n A tags, In (has_item D ns n A tags true) hs ->
  bool_implies (jinv (judge_item sig full (premise_marks p env ns) D ix n))
    (jinv (judge_item sig base (premise_marks p env' ns) (uctx D) (udata ix) n)).

Lemma lifted_skip env env' p ix h hs :
  (forall D ns n A tags, h <> has_item D ns n A tags true) ->
  lifted_le env env' p ix hs -> lifted_le env env' p ix (h :: hs).
Proof.
  intros other rest D ns n A tags [same|present]; [now destruct (other D ns n A tags)|].
  exact (rest D ns n A tags present).
Qed.

Local Notation bctx := (ok_ctx sig base).
Local Notation bty := (ok_ty sig base).
Local Notation btm := (ok_tm sig base).
Local Notation bsub := (ok_sub sig base).

Fixpoint unfold_ok_ctx ms G (d : ok_ctx sig full ms G) {struct d} : bctx ms (uctx G)
with unfold_ok_ty ms G A (d : ok_ty sig full ms G A) {struct d} : bty ms (uctx G) (uty A)
with unfold_ok_tm ms G t A (d : ok_tm sig full ms G t A) {struct d} :
  btm ms (uctx G) (utm t) (uty A) *
  verdict_le (kernel_judge sig full ms G t) (kernel_judge sig base ms (uctx G) (utm t))
with unfold_ok_sub ms G s D ns (d : ok_sub sig full ms G s D ns) {struct d} :
  bsub ms (uctx G) (usub s) (uctx D) ns *
  Forall2 verdict_le (kernel_judges sig full ms G s) (kernel_judges sig base ms (uctx G) (usub s))
with unfold_ok_premises ms p ix hs (d : ok_premises sig full ms p ix hs) {struct d} :
  forall ns, marks_le ms ns ->
  ok_premises sig base ns p (udata ix) (map (unfold_premise defs) hs) * lifted_le ms ns p ix hs.
Proof.
  - destruct d as [|G A w a]; [constructor|].
    exact (ok_extend sig base ms _ _ (unfold_ok_ctx ms G w) (unfold_ok_ty ms G A a)).
  - destruct d as [G w|G A t u dt du]; [exact (ok_star sig base ms _ (unfold_ok_ctx ms G w))|].
    exact (ok_arr sig base ms _ _ _ _ (fst (unfold_ok_tm ms G t A dt)) (fst (unfold_ok_tm ms G u A du))).
  - destruct d as [G i A w found|G D A t u s p w a allowed ds|G k ix r s found ds hs].
    + split.
      * apply ok_var; [exact (unfold_ok_ctx ms G w)|]. now rewrite unfold_lookup, found.
      * cbn [unfold_tm kernel_judge judge]. rewrite unfold_lookup, found. cbn [option_map].
        assert (yes : bool_implies (has_mark is_inv ms i || obj_rule sig ms (Some A))
          (has_mark is_inv ms i || obj_rule sig ms (Some (uty A))))
          by (apply or_le; [apply le_same|apply unfold_object_rule]).
        split; [exact yes|]. cbn [jps dim_at_least_two]. rewrite unfold_dim.
        apply or_le; [apply le_same|]. apply and_le; [exact yes|apply le_same].
    + destruct (unfold_ok_sub ms G s D [] ds) as [args related].
      pose proof (unfold_ok_ctx [] D w) as w'. pose proof (unfold_ok_ty [] D _ a) as a'.
      assert (cases : bool_implies (coherence_case full D A t u)
          (coherence_case base (uctx D) (uty A) (utm t) (utm u)) /\
        bool_implies (operation_case full D A t u)
          (operation_case base (uctx D) (uty A) (utm t) (utm u)))
        by (split; intros yes; now apply unfold_side).
      destruct cases as [coh_le op_le].
      assert (allowed' : kernel_side base (uctx D) (uty A) (utm t) (utm u) = true)
        by exact (or_le _ _ _ _ coh_le op_le allowed).
      cbn [unfold_tm]. rewrite (unfold_pasting D p) in *. split.
      * rewrite (proj1 unfold_subst). cbn [unfold_ty] in *.
        exact (ok_coh sig base ms _ D _ _ _ _ p w' a' allowed' args).
      * cbn [unfold_ty kernel_judge kernel_coherence].
        apply (coherence_marks_le sig ms ms utm); try assumption.
        -- now rewrite unfold_dim.
        -- apply unfold_sub_terms.
        -- apply unfold_objects.
        -- pose proof (unfold_object_rule ms (subst_ty (arr A t u) s)) as object.
           now rewrite (proj1 unfold_subst) in object.
    + destruct (unfold_ok_sub ms G s _ _ ds) as [args related].
      rewrite (proj1 unfold_subst). rewrite judge_former, found.
      cbn [unfold_tm]. destruct (defs k) as [d|] eqn:defined.
      * apply head_rule in found as same. unfold rule_with in same. rewrite defined in same.
        destruct ix; try discriminate. injection same as <-. cbn [def_rule arity arity_marks result] in *.
        assert (size : sub_len K s = len (def_arity d)) by exact (proj2 (ok_sub_scope sig full _ _ _ _ _ ds)).
        rewrite size, Nat.eqb_refl. destruct (entries k d defined) as [body body_marks].
        pose proof (ok_tm_subst sig base _ _ _ _ body ms (uctx G) (usub s) args) as typed.
        split; [exact typed|]. unfold former_verdict. cbn [def_rule result declared].
        eapply verdict_trans.
        -- apply (object_verdict_le sig ms ms _ (uty (subst_ty (def_result d) s))).
           ++ now rewrite unfold_dim.
           ++ apply unfold_object_rule.
           ++ apply verdict_le_refl.
        -- apply verdict_with_object.
           ++ rewrite (proj1 unfold_subst). exact (ok_candidate sig base _ _ _ _ typed).
           ++ unfold lifts_inv. cbn [def_rule is_lift andb]. rewrite orb_false_r.
              eapply verdict_trans; [|exact (judge_subst sig base _ _ _ _ _ args _ _ body)].
              now destruct (def_declared d).
      * pose proof (unfold_head k ix r defined found) as found'.
        assert (more : marks_le (argument_marks sig full ms G s r)
            (argument_marks sig base ms (uctx G) (usub s) (unfold_rule defs r))).
        { exact (parameter_marks_le sig ms ms utm _ _ s (usub s) r related
            (fun i _ => unfold_sub_lookup s i) (unfold_objects ms)). }
        destruct (unfold_ok_premises _ _ _ _ hs _ more) as [premises' lifted].
        split; [exact (ok_former sig base ms _ k _ _ _ found' args premises')|].
        rewrite judge_former, found'. unfold former_verdict. cbn [unfold_rule result declared].
        apply object_verdict_le.
        -- now rewrite !(subst_dim sig), unfold_dim.
        -- rewrite <- (proj1 unfold_subst). apply unfold_object_rule.
        -- split; cbn [jinv jps]; [|apply le_same]. apply or_le; [apply le_same|].
           unfold lifts_inv. cbn [unfold_rule is_lift premises parameters]. apply and_le; [apply le_same|].
           unfold bool_implies. rewrite !forallb_forall. intros all h present.
           apply in_map_iff in present as (h' & <- & present). specialize (all h' present).
           destruct h' as [| | | |D ns n A tags []]; try reflexivity.
           exact (lifted D ns n A tags present all).
  - destruct d as [G ns w marked|G s D t A ns ds dt marked].
    + split; [|constructor]. apply ok_nil; [exact (unfold_ok_ctx ms G w)|].
      exact (unfold_satisfies ms G sub_empty ns (Forall2_nil _) marked).
    + destruct (unfold_ok_sub ms G s D [] ds) as [args related].
      destruct (unfold_ok_tm ms G t _ dt) as [term verdicts].
      assert (all : Forall2 verdict_le (kernel_judges sig full ms G (sub_extend s t))
        (kernel_judges sig base ms (uctx G) (usub (sub_extend s t)))).
      { cbn [kernel_judges unfold_sub]. apply Forall2_app; [exact related|]. now constructor. }
      split; [|exact all]. rewrite (proj1 unfold_subst) in term.
      exact (ok_snoc sig base ms _ _ _ _ _ ns args term (unfold_satisfies ms G _ ns all marked)).
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|
        p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs]; intros ns le;
      [split; [constructor|intros ? ? ? ? ? []]|..];
      destruct (unfold_ok_premises _ _ _ _ hs ns le) as [rest' lifts'];
      pose proof (premise_marks_le p ms ns ks le) as le'; cbn [map unfold_premise].
    + split; [|now apply lifted_skip].
      apply premise_ctx; [exact (ok_ctx_mono _ _ _ _ (unfold_ok_ctx _ _ a) _ le')|exact rest'].
    + split; [|now apply lifted_skip].
      apply premise_ty; [exact (ok_ty_mono _ _ _ _ _ (unfold_ok_ty _ _ _ a) _ le')|exact rest'].
    + split; [|now apply lifted_skip]. destruct (unfold_ok_tm _ _ _ _ a) as [term verdicts].
      apply premise_tm; [exact (ok_tm_mono _ _ _ _ _ _ term _ le')| |exact rest'].
      rewrite forallb_forall in *. intros tag present.
      apply (requirement_mono _ _ _ _ _ _ tag le'). specialize (marked tag present).
      destruct verdicts as [invertible pseudo].
      destruct tag; [exact (invertible marked)|exact (pseudo marked)|exact (unfold_objects _ grade _ marked)].
    + split; [|now apply lifted_skip].
      apply premise_sub; [exact (ok_sub_mono _ _ _ _ _ _ _ (fst (unfold_ok_sub _ _ _ _ _ a)) _ le')|exact rest'].
    + destruct (unfold_ok_tm _ _ _ _ a) as [term verdicts]. split.
      * apply (premise_item sig base ns p _ _ ks n (utm t)).
        -- now rewrite unfold_item, found.
        -- exact (ok_tm_mono _ _ _ _ _ _ term _ le').
        -- rewrite forallb_forall in *. intros tag present.
           apply (requirement_mono _ _ _ _ _ _ tag le'). specialize (marked tag present).
           destruct verdicts as [invertible pseudo].
           destruct tag; [exact (invertible marked)|exact (pseudo marked)|exact (unfold_objects _ grade _ marked)].
        -- exact rest'.
      * intros D' ns' n' A' tags' [same|present]; [|exact (lifts' D' ns' n' A' tags' present)].
        injection same as -> -> -> -> -> ->.
        rewrite (judge_item_term sig full _ _ _ _ t found).
        rewrite (judge_item_term sig base _ _ _ _ (utm t)) by now rewrite unfold_item, found.
        intros yes. apply (proj1 (proj1 (proj2 (judge_mono sig base)) (utm t) _ _ (uctx D') le')).
        exact (proj1 verdicts yes).
Qed.

End Conservative.
End Definitions.
