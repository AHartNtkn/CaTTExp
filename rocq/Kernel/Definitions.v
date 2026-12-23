From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Weakening Subst GraySupport GrayMarks GrayMarksSubst DerivedWithBase
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* Opaque definitions (spec 1.6). An application shows its arity, type and marks,
   and no rule reads the body. Unfolding every definition gives a derivation in
   the kernel without definitions, with the same type and at least the marks. *)
Section Definitions.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (base : formers K).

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
  | None => rule_of base k ix
  end.
Definition with_definitions (defs : definitions) : formers K :=
  {| rule_of := rule_with defs; hook := hook base; evidence := no_evidence |}.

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

Lemma unfold_id_sub n : unfold_sub (id_sub_n K n) = id_sub_n K n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [id_sub_n unfold_sub unfold_tm]. now rewrite IH. Qed.

Definition unfold_world (w : world K) : world K :=
  {| given := given w; ambient := ambient w; size := size w; values := unfold_sub (values w) |}.
Lemma unfold_top ms n : unfold_world (top sig ms n) = top sig ms n.
Proof. unfold unfold_world, top. cbn [given ambient size values]. now rewrite unfold_id_sub. Qed.
End Unfold.

(* The obligations of the other formers. A rule computed from unfolded data is
   the unfolded rule: no rule looks for a definition in its index. A hook gives
   at least its marks after unfolding. *)
Definition plain (defs : definitions) := forall k ix r, rule_of base k ix = Some r -> defs k = None.
(* Bodies mention only their arity's variables; every registered table has
   this (body_scope below). Rules and hooks that test which variables occur
   need it. *)
Definition scoped_bodies (defs : definitions) :=
  forall k d, defs k = Some d -> scoped_tm (len (def_arity d)) (def_body d).
Definition natural := forall defs k ix r, plain defs -> scoped_bodies defs -> rule_of base k ix = Some r ->
  rule_of base k (unfold_data defs ix) = Some (unfold_rule defs r).
Record hook_natural : Prop := {
  cells_natural : forall defs t A, plain defs -> scoped_bodies defs ->
    verdict_le (cell_marks (hook base) t A) (cell_marks (hook base) (unfold_tm defs t) (unfold_ty defs A));
  objects_natural : forall defs ms t, plain defs -> scoped_bodies defs ->
    grades_le (object_grades (hook base) ms t) (object_grades (hook base) ms (unfold_tm defs t))
}.
Lemma no_hook_natural : hook base = None -> hook_natural.
Proof.
  intros none. split; rewrite none; intros defs; [intros t A _ _; split; intros yes; exact yes|].
  intros ms t _ _ g here. exists g. split; [reflexivity|]. unfold object_grades in *. rewrite app_nil_r in *.
  apply declared_at in here as (x & -> & here). apply declared_at. now exists x.
Qed.

(* Bodies are checked at the top, with the marks that the definition asks for
   and without evidence. *)
Definition body_world d : world K := top sig (def_marks d) (len (def_arity d)).
Record entry_ok (defs : definitions) (d : definition) : Type := {
  entry_body : ok_tm sig (without_evidence base) (body_world d) (unfold_ctx defs (def_arity d)) (def_body d)
    (unfold_ty defs (def_result d));
  entry_marks : verdict_le (def_declared d)
    (kernel_judge sig (without_evidence base) (body_world d) (unfold_ctx defs (def_arity d)) (def_body d))
}.

Section Conservative.
Context (naturality : natural) (stable : hook_stable (hook base)) (hooks_natural : hook_natural).
Context (grows : kernel_le sig base base).
Context (defs : definitions) (separate : plain defs).
Context (entries : forall k d, defs k = Some d -> entry_ok defs d).
Local Notation uty := (unfold_ty defs).
Local Notation utm := (unfold_tm defs).
Local Notation uctx := (unfold_ctx defs).
Local Notation usub := (unfold_sub defs).
Local Notation udata := (unfold_data defs).
(* The evidence of the kernel with definitions. The marks that it gives have to
   hold for the unfolded term, by the evidence of the other kernel. *)
Context (ex : world K -> Ctx K -> Tm K -> verdict).
Local Notation full := (with_evidence (with_definitions defs) ex).
Local Notation uworld := (unfold_world defs).
Local Notation good w := (scoped_sub (size w) (values w)).
Local Notation fits w G := (fitting sig w G).
Hypothesis evidence_unfolds : forall w G t A, fits w G -> ok_tm sig full w G t A ->
  verdict_le (ex w G t) (kernel_judge sig base (uworld w) (uctx G) (utm t)).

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
  intros found. pose proof (ok_tm_scope sig (without_evidence base) _ _ _ _ (entry_body defs d (entries k d found))) as [scope _].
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

Lemma unfold_head k ix r : defs k = None -> head (rule_with defs) k ix = Some r ->
  head (rule_of base) k (udata ix) = Some (unfold_rule defs r).
Proof.
  intros other found. pose proof (head_scope (rule_with defs) k ix r found) as [bound [closed scope]].
  apply head_rule in found. cbn [with_evidence with_definitions rule_of] in found. unfold rule_with in found. rewrite other in found.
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
  (forall A B, shape_ty (rule_with defs) A = Some B -> shape_ty (rule_of base) (uty A) = Some B) /\
  (forall t u, shape_tm (rule_with defs) t = Some u -> shape_tm (rule_of base) (utm t) = Some u) /\
  (forall G D, shape_ctx (rule_with defs) G = Some D -> shape_ctx (rule_of base) (uctx G) = Some D) /\
  (forall s r, shape_sub (rule_with defs) s = Some r -> shape_sub (rule_of base) (usub s) = Some r).
Proof.
  apply syntax_ind; simpl; intros; try assumption.
  - destruct (shape_ty (rule_with defs) A), (shape_tm (rule_with defs) t), (shape_tm (rule_with defs) u); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (shape_ctx (rule_with defs) G), (shape_ty (rule_with defs) A), (shape_sub (rule_with defs) s); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (head (rule_with defs) k ix) as [r|] eqn:found; [|discriminate].
    destruct (defs k) as [d|] eqn:defined.
    + apply head_rule in found. cbn [with_evidence with_definitions rule_of] in found. unfold rule_with in found. rewrite defined in found.
      destruct ix; try discriminate. now injection found as <-.
    + simpl. rewrite (unfold_head k ix r defined found). simpl.
      destruct (shape r); [|discriminate]. destruct (shape_sub (rule_with defs) s); [|discriminate].
      now rewrite (H _ eq_refl).
  - destruct (shape_ctx (rule_with defs) G), (shape_ty (rule_with defs) A); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
  - destruct (shape_sub (rule_with defs) s), (shape_tm (rule_with defs) t); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
Qed.

Lemma unfold_side case D A t u : shape_side (rule_with defs) case D A t u = true ->
  shape_side (rule_of base) case (uctx D) (uty A) (utm t) (utm u) = true.
Proof.
  unfold shape_side. destruct unfold_shape as [tys [tms [ctxs _]]].
  destruct (shape_ctx (rule_with defs) D) eqn:one; [|discriminate]. destruct (shape_ty (rule_with defs) A) eqn:two; [|discriminate].
  destruct (shape_tm (rule_with defs) t) eqn:three; [|discriminate]. destruct (shape_tm (rule_with defs) u) eqn:four; [|discriminate].
  now rewrite (ctxs _ _ one), (tys _ _ two), (tms _ _ three), (tms _ _ four).
Qed.

Lemma unfold_room w : room sig (uworld w) = room sig w.
Proof. apply unfold_sub_len. Qed.

Lemma unfold_objects w : objects_le sig full base w (uworld w) utm.
Proof.
  intros t. unfold grades. rewrite unfold_room.
  destruct (tm_scoped (room sig w) t) eqn:scope; [|intros g []].
  apply (scope_test (room sig w)) in scope.
  rewrite (proj2 (proj1 (proj2 (scope_test (room sig w))) _) (proj1 (proj2 (unfold_scope _)) t scope)).
  cbn [with_evidence with_definitions hook unfold_world ambient values]. rewrite <- (proj1 (proj2 unfold_subst)).
  exact (objects_natural hooks_natural defs _ _ separate body_scope).
Qed.

Lemma unfold_hooked w t A : verdict_le (hooked sig full w t A) (hooked sig base (uworld w) (utm t) (uty A)).
Proof.
  pose proof (cells_natural hooks_natural defs (subst_tm K t (values w)) (subst_ty A (values w)) separate body_scope) as le.
  unfold hooked, cell_marks in *. cbn [with_evidence with_definitions hook] in *. destruct (hook base); [|apply verdict_no_marks].
  rewrite unfold_room.
  destruct (tm_scoped (room sig w) t && ty_scoped (room sig w) A) eqn:scope; [|apply verdict_no_marks].
  apply andb_true_iff in scope as [one two].
  apply (scope_test (room sig w)) in one. apply (scope_test (room sig w)) in two.
  rewrite (proj2 (proj1 (proj2 (scope_test (room sig w))) _) (proj1 (proj2 (unfold_scope _)) t one)),
    (proj2 (proj1 (scope_test (room sig w)) _) (proj1 (unfold_scope _) A two)). cbn [andb unfold_world values].
  now rewrite <- (proj1 (proj2 unfold_subst)), <- (proj1 unfold_subst).
Qed.

Lemma unfold_endpoints A t u : endpoints A = Some (t, u) -> endpoints (uty A) = Some (utm t, utm u).
Proof.
  revert t u. induction A as [|A IH a b]; intros t u ends; [discriminate|].
  destruct A as [|B p q]; [now inversion ends|exact (IH t u ends)].
Qed.

Lemma unfold_object_rule w A :
  bool_implies (object_rule sig full w A) (object_rule sig base (uworld w) (uty A)).
Proof.
  apply (object_rule_le sig full base w (uworld w) utm); [apply unfold_objects|now rewrite unfold_dim|].
  intros a b ends. eexists. exact (unfold_endpoints A a b ends).
Qed.

(* The unfolded world of a premise is the world of the unfolded premise. *)
Lemma unfold_view n r p m : snd (view sig n (usub r) p m) = usub (snd (view sig n r p m)).
Proof.
  assert (same : view sig n (usub r) p m = (fst (view sig n r p m), usub (snd (view sig n r p m)))).
  { induction m as [|m IH]; [reflexivity|]. cbn [view]. rewrite IH. destruct (view sig n r p m) as [n' r'].
    cbn [fst snd]. destruct (Nat.ltb m p); cbn [fst snd unfold_sub unfold_tm]; [|reflexivity].
    now rewrite unfold_sub_lookup. }
  now rewrite same.
Qed.

Lemma unfold_premise_world p env ns D :
  uworld (premise_world sig p env ns D) = premise_world sig p (uworld env) ns (uctx D).
Proof.
  unfold unfold_world at 1. unfold premise_world, viewed. cbn [given ambient size values unfold_world].
  now rewrite !view_size, unfold_len, unfold_view.
Qed.

Lemma unfold_good w : good w -> good (uworld w).
Proof. apply (unfold_scope (size w)). Qed.

Lemma unfold_arguments w s vs vs' r : good w -> scoped_sub (room sig w) s -> Forall2 verdict_le vs vs' ->
  world_le sig base (uworld (argument_world sig w vs s r)) (argument_world sig (uworld w) vs' (usub s) (unfold_rule defs r)).
Proof.
  intros fit scope related. split; [exact (parameter_marks_le sig vs vs' r related)|].
  unfold argument_world, unfold_world. cbn [given ambient size values].
  rewrite <- (proj2 (proj2 (proj2 unfold_subst))).
  apply (stays_marked sig base _ {| given := parameter_marks sig vs' (unfold_rule defs r); ambient := ambient w;
    size := size w; values := usub (compose K s (values w)) |}).
  apply (unfold_scope (size w)). now apply (subst_scoped (size w) (values w)).
Qed.

Lemma unfold_sub_terms s : sub_terms sig (usub s) = map utm (sub_terms sig s).
Proof. induction s; [reflexivity|]. cbn [unfold_sub sub_terms]. now rewrite map_app, IHs. Qed.

(* The parts of a mark that come from the type and from the hook *)
Lemma unfold_whole w G t A : candidate sig full G t = Some A ->
  candidate sig base (uctx G) (utm t) = Some (uty A) ->
  verdict_le (own_marks sig full w G t) (kernel_judge sig base (uworld w) (uctx G) (utm t)) ->
  verdict_le (ex w G t) (kernel_judge sig base (uworld w) (uctx G) (utm t)) ->
  verdict_le (kernel_judge sig full w G t) (kernel_judge sig base (uworld w) (uctx G) (utm t)).
Proof.
  intros here there own supplied. rewrite judge_unfolds, here.
  apply (verdict_trans _ _ _) with (2 := absorb_object sig base (uworld w) (uctx G) _ _ _ there (verdict_le_refl _)).
  apply object_verdict_le; [now rewrite unfold_dim|apply unfold_object_rule|].
  apply join_least; [exact own|]. apply join_least; [|exact supplied].
  eapply verdict_trans; [apply unfold_hooked|now apply absorb_hook].
Qed.

Lemma unfold_requirement w G t tag :
  verdict_le (kernel_judge sig full w G t) (kernel_judge sig base (uworld w) (uctx G) (utm t)) ->
  satisfies_mark sig full w G t tag = true -> satisfies_mark sig base (uworld w) (uctx G) (utm t) tag = true.
Proof.
  intros [invertible pseudo]. destruct tag; [exact invertible|exact pseudo| | |].
  - exact (object_ok_le sig full base w (uworld w) utm grade t (unfold_objects w)).
  - (* A scheme mark is a context mark of a variable, which unfolding keeps. *)
    cbn [satisfies_mark]. destruct t; cbn [scheme_ok]; try discriminate. cbn [unfold_tm scheme_ok given unfold_world].
    exact (fun held => held).
  - (* A gap mark too. *)
    cbn [satisfies_mark]. destruct t; cbn [mix_ok]; try discriminate. cbn [unfold_tm mix_ok given unfold_world].
    exact (fun held => held).
Qed.

Lemma unfold_satisfies w G s ns :
  Forall2 verdict_le (kernel_judges sig full w G s) (kernel_judges sig base (uworld w) (uctx G) (usub s)) ->
  satisfies_marks sig full w G s ns = true ->
  satisfies_marks sig base (uworld w) (uctx G) (usub s) ns = true.
Proof.
  intros related. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. rewrite unfold_sub_len.
  apply andb_true_iff in all as [bound marked]. rewrite bound. apply Nat.ltb_lt in bound.
  pose proof (nth_verdict _ _ i related) as one.
  rewrite !judges_nth in one by (rewrite ?unfold_sub_len; exact bound).
  rewrite unfold_sub_lookup in *. exact (unfold_requirement w G _ tag one marked).
Qed.

(* The lifted premises keep their marks. *)
Definition lifted_le env env' p ix (hs : list (premise K)) : Prop :=
  forall D ns n A tags, In (has_item D ns n A tags true) hs ->
  bool_implies (jinv (judge_item sig full (premise_world sig p env ns D) D ix n))
    (jinv (judge_item sig base (premise_world sig p env' ns (uctx D)) (uctx D) (udata ix) n)).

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

Lemma core_grows : kernel_le sig (without_evidence base) base.
Proof. apply plain_grows; [reflexivity|auto|apply hook_le_refl]. Qed.

Lemma unfold_fits w G : fits w G -> fits (uworld w) (uctx G).
Proof. intros [wide fit]. split; [now rewrite unfold_len, unfold_room|now apply unfold_good]. Qed.

Fixpoint unfold_ok_ctx w G (d : ok_ctx sig full w G) {struct d} : fits w G -> bctx (uworld w) (uctx G)
with unfold_ok_ty w G A (d : ok_ty sig full w G A) {struct d} : fits w G -> bty (uworld w) (uctx G) (uty A)
with unfold_ok_tm w G t A (d : ok_tm sig full w G t A) {struct d} : fits w G ->
  btm (uworld w) (uctx G) (utm t) (uty A) *
  verdict_le (kernel_judge sig full w G t) (kernel_judge sig base (uworld w) (uctx G) (utm t))
with unfold_ok_sub w G s D ns (d : ok_sub sig full w G s D ns) {struct d} : fits w G ->
  bsub (uworld w) (uctx G) (usub s) (uctx D) ns *
  Forall2 verdict_le (kernel_judges sig full w G s) (kernel_judges sig base (uworld w) (uctx G) (usub s))
with unfold_ok_premises w p ix hs (d : ok_premises sig full w p ix hs) {struct d} : good w -> p <= room sig w ->
  forall w', world_le sig base (uworld w) w' ->
  ok_premises sig base w' p (udata ix) (map (unfold_premise defs) hs) * lifted_le w w' p ix hs.
Proof.
  - destruct d as [|G A wf a]; intros [wide fit]; [constructor|]. cbn [len] in wide.
    assert (small : fits w G) by (split; [lia|exact fit]).
    exact (ok_extend sig base _ _ _ (unfold_ok_ctx w G wf small) (unfold_ok_ty w G A a small)).
  - destruct d as [G wf|G A t u dt du]; intros fit; [exact (ok_star sig base _ _ (unfold_ok_ctx w G wf fit))|].
    exact (ok_arr sig base _ _ _ _ _ (fst (unfold_ok_tm w G t A dt fit)) (fst (unfold_ok_tm w G u A du fit))).
  - intros fit. pose proof (ok_candidate sig full w G t A d) as here.
    pose proof (evidence_unfolds w G t A fit d) as supplied.
    destruct d as [G i A wf found|G D A t u s p wf a allowed ds|G k ix r s found ds hs].
    + assert (typed : btm (uworld w) (uctx G) (utm (var i)) (uty A)).
      { apply ok_var; [exact (unfold_ok_ctx w G wf fit)|]. now rewrite unfold_lookup, found. }
      split; [exact typed|]. apply (unfold_whole w G _ A here (ok_candidate sig base _ _ _ _ typed)); [|exact supplied].
      exact (absorb_own sig base (uworld w) (uctx G) _ _ (ok_candidate sig base _ _ _ _ typed)).
    + destruct (unfold_ok_sub w G s D [] ds fit) as [args related].
      pose proof (unfold_ok_ctx _ D wf (fitting_top sig [] D)) as wf'.
      pose proof (unfold_ok_ty _ D _ a (fitting_top sig [] D)) as a'.
      assert (cases : bool_implies (coherence_case (rule_with defs) D A t u)
          (coherence_case (rule_of base) (uctx D) (uty A) (utm t) (utm u)) /\
        bool_implies (operation_case (rule_with defs) D A t u)
          (operation_case (rule_of base) (uctx D) (uty A) (utm t) (utm u)))
        by (split; intros yes; now apply unfold_side).
      destruct cases as [coh_le op_le].
      assert (allowed' : kernel_side (rule_of base) (uctx D) (uty A) (utm t) (utm u) = true)
        by exact (or_le _ _ _ _ coh_le op_le allowed).
      rewrite unfold_top in wf', a'.
      assert (typed : btm (uworld w) (uctx G) (utm (coh D (arr A t u) s)) (uty (subst_ty (arr A t u) s))).
      { cbn [unfold_tm]. rewrite (unfold_pasting D p) in *. rewrite (proj1 unfold_subst). cbn [unfold_ty] in *.
        exact (ok_coh sig base _ _ D _ _ _ _ p wf' a' allowed' args). }
      split; [exact typed|]. pose proof (ok_candidate sig base _ _ _ _ typed) as there.
      apply (unfold_whole w G _ _ here there); [|exact supplied].
      eapply verdict_trans; [|exact (absorb_own sig base _ _ _ _ there)].
      cbn [unfold_tm unfold_ty own_marks kernel_coherence]. rewrite (unfold_pasting D p) in *.
      apply (coherence_marks_le sig full base w (uworld w) utm); try assumption.
      * now rewrite unfold_dim.
      * apply unfold_sub_terms.
      * apply unfold_objects.
    + destruct (unfold_ok_sub w G s _ _ ds fit) as [args related].
      destruct (defs k) as [d|] eqn:defined.
      * apply head_rule in found as same. cbn [with_evidence with_definitions rule_of] in same.
        unfold rule_with in same. rewrite defined in same.
        destruct ix; try discriminate. injection same as <-. cbn [def_rule arity arity_marks result] in *.
        assert (size : sub_len K s = len (def_arity d)) by exact (proj2 (ok_sub_scope sig full _ _ _ _ _ ds)).
        destruct (entries k d defined) as [body body_marks].
        unfold body_world in *. rewrite <- (unfold_len (def_arity d)) in body, body_marks.
        pose proof (ok_tm_subst sig (without_evidence base) base core_grows stable _ _ _ _ body (uworld w) (uctx G) (usub s)
          (unfold_fits w G fit) (plain_moves sig (without_evidence base) eq_refl _ _ _ _ _ _) args) as typed.
        rewrite <- (proj1 unfold_subst) in typed.
        assert (unfolds : utm (former k d_nil s) = subst_tm K (def_body d) (usub s))
          by (cbn [unfold_tm]; now rewrite defined, size, Nat.eqb_refl).
        rewrite <- unfolds in typed. split; [exact typed|].
        apply (unfold_whole w G _ _ here (ok_candidate sig base _ _ _ _ typed)); [|exact supplied].
        cbn [own_marks]. rewrite found. rewrite unfolds.
        eapply verdict_trans; [|exact (judge_subst sig (without_evidence base) base core_grows stable _ _ _ _ _
          (substitution_carries sig base _ _ _ _ _ (unfold_fits w G fit) args) args
          (plain_moves sig (without_evidence base) eq_refl _ _ _ _ _ _) _ _ body)].
        unfold lifts_inv. cbn [def_rule is_lift andb declared]. rewrite orb_false_r.
        now destruct (def_declared d).
      * pose proof (unfold_head k ix r defined found) as found'.
        pose proof (premises_at_room sig full w G s k ix r found ds) as wide.
        pose proof (scoped_room sig w G s (proj1 fit) (proj1 (ok_sub_scope sig full w G s _ _ ds))) as scope.
        pose proof (unfold_arguments w s _ _ r (proj2 fit) scope related) as more.
        assert (within : good (argument_world sig w (kernel_judges sig full w G s) s r))
          by (now apply (subst_scoped (size w) (values w)); [exact (proj2 fit)|]).
        destruct (unfold_ok_premises _ _ _ _ hs within wide _ more) as [premises' lifted].
        assert (typed : btm (uworld w) (uctx G) (utm (former k ix s)) (uty (subst_ty (result r) s))).
        { cbn [unfold_tm]. rewrite defined, (proj1 unfold_subst).
          exact (ok_former sig base _ _ k _ _ _ found' args premises'). }
        split; [exact typed|]. pose proof (ok_candidate sig base _ _ _ _ typed) as there.
        apply (unfold_whole w G _ _ here there); [|exact supplied].
        eapply verdict_trans; [|exact (absorb_own sig base _ _ _ _ there)].
        cbn [unfold_tm own_marks]. rewrite defined. cbn [own_marks]. rewrite found, found'.
        split; cbn [jinv jps unfold_rule declared]; [|apply le_same]. apply or_le; [apply le_same|].
        unfold lifts_inv. cbn [unfold_rule is_lift premises parameters].
        unfold bool_implies. rewrite !andb_true_iff, unfold_sub_len, unfold_room.
        intros [[lift [bound scope']] all]. split; [split; [exact lift|split; [exact bound|]]|].
        -- apply (scope_test (room sig w)). now apply (unfold_scope (room sig w)).
        -- rewrite !forallb_forall in *. intros h present.
           apply in_map_iff in present as (h' & <- & present). specialize (all h' present).
           destruct h' as [| | | |D ns n A tags []]; try reflexivity.
           exact (lifted D ns n A tags present all).
  - destruct d as [G ns wf marked|G s D t A ns ds dt marked]; intros fit.
    + split; [|constructor]. apply ok_nil; [exact (unfold_ok_ctx w G wf fit)|].
      exact (unfold_satisfies w G sub_empty ns (Forall2_nil _) marked).
    + destruct (unfold_ok_sub w G s D [] ds fit) as [args related].
      destruct (unfold_ok_tm w G t _ dt fit) as [term verdicts].
      assert (all : Forall2 verdict_le (kernel_judges sig full w G (sub_extend s t))
        (kernel_judges sig base (uworld w) (uctx G) (usub (sub_extend s t)))).
      { cbn [kernel_judges unfold_sub]. apply Forall2_app; [exact related|]. now constructor. }
      split; [|exact all]. rewrite (proj1 unfold_subst) in term.
      exact (ok_snoc sig base _ _ _ _ _ _ ns args term (unfold_satisfies w G _ ns all marked)).
  - destruct d as [p ix|p ix D ks rest a hs|p ix D ks A rest a hs|p ix D ks t A tags rest a marked hs|
        p ix D ks s E js rest a hs|p ix D ks n t A tags lifted rest found a marked hs]; intros within wide w' le;
      [split; [constructor|intros ? ? ? ? ? []]|..];
      destruct (unfold_ok_premises _ _ _ _ hs within wide w' le) as [rest' lifts'];
      assert (fit : fits (premise_world sig p w ks D) D) by (split; [apply premise_room|now apply viewed_scoped]);
      pose proof (proj1 (unfold_fits _ _ fit)) as fit'; rewrite unfold_premise_world in fit';
      assert (wide' : p <= room sig (uworld w)) by (now rewrite unfold_room);
      pose proof (premise_world_le sig base stable p (uworld w) w' ks (uctx D) wide' le) as le';
      cbn [map unfold_premise].
    + split; [|now apply lifted_skip]. pose proof (unfold_ok_ctx _ _ a fit) as here. rewrite unfold_premise_world in here.
      apply premise_ctx; [exact (ok_ctx_mono sig base base grows stable _ _ here _ fit' le')|exact rest'].
    + split; [|now apply lifted_skip]. pose proof (unfold_ok_ty _ _ _ a fit) as here. rewrite unfold_premise_world in here.
      apply premise_ty; [exact (ok_ty_mono sig base base grows stable _ _ _ here _ fit' le')|exact rest'].
    + split; [|now apply lifted_skip]. destruct (unfold_ok_tm _ _ _ _ a fit) as [term verdicts].
      assert (tagged : forallb (satisfies_mark sig base (uworld (premise_world sig p w ks D)) (uctx D) (utm t)) tags = true)
        by (rewrite forallb_forall in *; intros tag present; exact (unfold_requirement _ _ _ tag verdicts (marked tag present))).
      rewrite unfold_premise_world in term, tagged.
      apply premise_tm; [exact (ok_tm_mono sig base base grows stable _ _ _ _ term _ fit' le')|
        exact (requirements_mono sig base base grows stable _ _ _ _ _ le' tagged)|exact rest'].
    + split; [|now apply lifted_skip]. pose proof (fst (unfold_ok_sub _ _ _ _ _ a fit)) as here.
      rewrite unfold_premise_world in here.
      apply premise_sub; [exact (ok_sub_mono sig base base grows stable _ _ _ _ _ here _ fit' le')|exact rest'].
    + destruct (unfold_ok_tm _ _ _ _ a fit) as [term verdicts].
      assert (tagged : forallb (satisfies_mark sig base (uworld (premise_world sig p w ks D)) (uctx D) (utm t)) tags = true)
        by (rewrite forallb_forall in *; intros tag present; exact (unfold_requirement _ _ _ tag verdicts (marked tag present))).
      rewrite unfold_premise_world in term, tagged, verdicts. split.
      * apply (premise_item sig base w' p _ _ ks n (utm t)).
        -- now rewrite unfold_item, found.
        -- exact (ok_tm_mono sig base base grows stable _ _ _ _ term _ fit' le').
        -- exact (requirements_mono sig base base grows stable _ _ _ _ _ le' tagged).
        -- exact rest'.
      * intros D' ns' n' A' tags' [same|present]; [|exact (lifts' D' ns' n' A' tags' present)].
        injection same as -> -> -> -> -> ->.
        rewrite (judge_item_term sig full _ _ _ _ t found).
        rewrite (judge_item_term sig base _ _ _ _ (utm t)) by now rewrite unfold_item, found.
        intros yes. apply (proj1 (proj1 (proj2 (judge_mono sig base base grows stable)) (utm t) _ _ (uctx D') le')).
        exact (proj1 verdicts yes).
Qed.

End Conservative.
End Definitions.
