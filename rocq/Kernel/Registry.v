From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Weakening Subst GrayMarks GrayMarksSubst
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Presupposition
  Kernel.Definitions.
Import ListNotations.

Definition includes_verdict actual expected :=
  (negb (jinv expected) || jinv actual) && (negb (jps expected) || jps actual).

Lemma includes_verdict_sound actual expected :
  includes_verdict actual expected = true -> verdict_le expected actual.
Proof.
  unfold includes_verdict, verdict_le, bool_implies. rewrite andb_true_iff.
  intros [invertible pseudo]. split; intros flag; now rewrite flag in *.
Qed.

(* Adding opaque definitions one at a time, each checked once against the
   earlier ones. Every table made this way is conservative. *)
Section Registry.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (base : formers K).
Context (reserved : K -> bool).          (* the names that definitions may take *)
Hypothesis naturality : natural sig base.
Hypothesis stable : hook_stable (hook base).
Hypothesis hooks_natural : hook_natural sig base.
(* The typing obligation of the other formers, in any kernel that contains them *)
Local Notation core := (without_evidence base).
Hypothesis results_typed : forall larger : formers K,
  kernel_le sig core larger -> hook_stable (hook larger) -> evidence_good sig larger ->
  forall k ix r, rule_of base k ix = Some r -> head (rule_of larger) k ix = Some r -> result_typed sig larger r ix.
Hypothesis name_refl : forall k, eqb_const sig k k = true.
Hypothesis base_plain : forall k ix r, rule_of base k ix = Some r -> reserved k = false.
Local Notation definitions := (definitions sig).
Local Notation definition := (definition sig).
Local Notation full := (with_definitions sig base).
(* Definitions are checked without evidence. *)
Local Notation full_good defs := (plain_good sig (full defs) eq_refl).

Definition is_some {A : Type} (x : option A) := match x with Some _ => true | None => false end.
Definition known (defs : definitions) k := negb (reserved k) || is_some (defs k).

Section Covered.
Context (defs : definitions).
Fixpoint covered_ty (A : Ty K) : bool :=
  match A with star => true | arr B t u => covered_ty B && (covered_tm t && covered_tm u) end
with covered_tm t :=
  match t with
  | var _ | cst _ => true
  | coh D A s => covered_ctx D && (covered_ty A && covered_sub s)
  | former k ix s => known defs k && (covered_data ix && covered_sub s)
  end
with covered_ctx G :=
  match G with empty => true | extend G A => covered_ctx G && covered_ty A end
with covered_sub s :=
  match s with sub_empty => true | sub_extend s t => covered_sub s && covered_tm t end
with covered_data ix :=
  match ix with
  | d_nil => true
  | d_ctx D _ rest => covered_ctx D && covered_data rest
  | d_ty A rest => covered_ty A && covered_data rest
  | d_tm t rest => covered_tm t && covered_data rest
  | d_sub s rest => covered_sub s && covered_data rest
  end.
End Covered.

Definition grows (defs next : definitions) := forall k d, defs k = Some d -> next k = Some d.
Definition proper (defs : definitions) := forall k d, defs k = Some d -> reserved k = true.

Lemma proper_plain defs : proper defs -> plain sig base defs.
Proof.
  intros ok k ix r found. destruct (defs k) as [d|] eqn:here; [|reflexivity].
  pose proof (base_plain k ix r found). now rewrite (ok k d here) in *.
Qed.

Lemma known_same defs next k : grows defs next -> proper next -> known defs k = true ->
  known next k = true /\ next k = defs k.
Proof.
  unfold known. intros more ok yes. destruct (defs k) as [d|] eqn:found.
  - now rewrite (more k d found), orb_true_r.
  - cbn [is_some] in yes. rewrite orb_false_r in yes. rewrite yes. split; [reflexivity|].
    destruct (next k) as [d|] eqn:there; [|reflexivity]. now rewrite (ok k d there) in yes.
Qed.

Lemma covered_same defs next : grows defs next -> proper next ->
  (forall A, covered_ty defs A = true -> covered_ty next A = true /\ unfold_ty sig next A = unfold_ty sig defs A) /\
  (forall t, covered_tm defs t = true -> covered_tm next t = true /\ unfold_tm sig next t = unfold_tm sig defs t) /\
  (forall G, covered_ctx defs G = true -> covered_ctx next G = true /\ unfold_ctx sig next G = unfold_ctx sig defs G) /\
  (forall s, covered_sub defs s = true -> covered_sub next s = true /\ unfold_sub sig next s = unfold_sub sig defs s) /\
  (forall ix, covered_data defs ix = true -> covered_data next ix = true /\ unfold_data sig next ix = unfold_data sig defs ix).
Proof.
  intros more ok. apply syntax_data_ind; simpl; intros;
    repeat match goal with H : _ && _ = true |- _ => apply andb_true_iff in H as [? ?] end;
    repeat match goal with
    | IH : ?p = true -> _ /\ _, H : ?p = true |- _ => destruct (IH H) as [? ?]; clear IH
    end; try (split; [reflexivity|reflexivity]).
  all: try match goal with
  | yes : known ?old ?k = true, more : grows ?old ?new, ok : proper ?new |- _ =>
      destruct (known_same old new k more ok yes) as [known_next same]; rewrite same;
      split; [now rewrite !andb_true_iff|]; destruct (old k); [destruct (Nat.eqb _ _)|]; congruence
  end.
  all: split; [now rewrite ?andb_true_iff|congruence].
Qed.

Record request := {
  asked_arity : Ctx K;
  asked_marks : marks;
  asked_result : Ty K;
  asked_declared : verdict;
  asked_body : Tm K
}.

Definition asked_world (q : request) : world K := top sig (asked_marks q) (len (asked_arity q)).

Definition accepts fuel defs (q : request) : bool :=
  covered_ctx defs (asked_arity q) && (covered_ty defs (asked_result q) &&
  (type_matches sig (infer_kernel sig (full defs) fuel (asked_world q) (asked_arity q) (asked_body q)) (asked_result q) &&
   includes_verdict (kernel_judge sig (full defs) (asked_world q) (asked_arity q) (asked_body q)) (asked_declared q))).

Definition added (defs : definitions) key q : definitions := fun k =>
  if eqb_const sig k key then
    Some {| def_arity := asked_arity q; def_marks := asked_marks q; def_result := asked_result q;
            def_declared := asked_declared q; def_body := unfold_tm sig defs (asked_body q) |}
  else defs k.

Definition define fuel defs key q : option definitions :=
  if reserved key && (negb (is_some (defs key)) && accepts fuel defs q)
  then Some (added defs key q) else None.

Inductive registered : definitions -> Type :=
| nothing_defined : registered (fun _ => None)
| define_one : forall fuel defs key q next,
    registered defs -> define fuel defs key q = Some next -> registered next.

Record entry_good (defs : definitions) k d : Type := {
  good_name : reserved k = true;
  good_arity : covered_ctx defs (def_arity sig d) = true;
  good_result : covered_ty defs (def_result sig d) = true;
  good_entry : entry_ok sig core defs d;
  good_interface : ok_ty sig (full defs) (body_world sig d) (def_arity sig d) (def_result sig d)
}.

Lemma full_extends defs next : grows defs next -> proper next ->
  forall k ix r, rule_of (full defs) k ix = Some r -> rule_of (full next) k ix = Some r.
Proof.
  intros more ok k ix r. cbn [with_definitions rule_of]. unfold rule_with. destruct (defs k) as [d|] eqn:here.
  - now rewrite (more k d here).
  - intros found. destruct (next k) as [d|] eqn:there; [|exact found].
    pose proof (base_plain k ix r found). now rewrite (ok k d there) in *.
Qed.

Lemma interface_grows ms D A defs next : grows defs next -> proper next ->
  ok_ty sig (full defs) (top sig ms (len D)) D A -> ok_ty sig (full next) (top sig ms (len D)) D A.
Proof.
  intros more ok d. destruct (fitting_top sig ms D) as [wide good].
  apply (ok_ty_mono sig (full defs) (full next)
    (plain_grows sig (full defs) eq_refl _ (full_extends defs next more ok) (hook_le_refl _)) stable _ _ _ d); [exact wide|].
  now apply world_le_refl.
Qed.

Lemma table_results defs : proper defs ->
  (forall k d, defs k = Some d -> ok_ty sig (full defs) (body_world sig d) (def_arity sig d) (def_result sig d)) ->
  forall k ix r, head (rule_of (full defs)) k ix = Some r -> result_typed sig (full defs) r ix.
Proof.
  intros ok interfaces k ix r found. pose proof (head_rule _ k ix r found) as rule_found.
  cbn [with_definitions rule_of] in rule_found. unfold rule_with in rule_found.
  destruct (defs k) as [d|] eqn:here.
  - destruct ix; try discriminate. injection rule_found as <-.
    apply (result_typed_top sig (full defs) stable (full_good defs)). exact (interfaces k d here).
  - refine (results_typed (full defs) _ stable (full_good defs) k ix r rule_found found).
    apply (plain_grows sig core eq_refl); [|apply hook_le_refl].
    intros k' ix' r' plain. cbn [with_definitions rule_of]. unfold rule_with.
    destruct (defs k') as [d|] eqn:there; [|exact plain].
    pose proof (base_plain k' ix' r' plain). now rewrite (ok k' d there) in *.
Qed.

(* Unfolding, when neither kernel has evidence *)
Lemma unfold_plain defs : plain sig base defs -> (forall k d, defs k = Some d -> entry_ok sig core defs d) ->
  forall w G t A, fitting sig w G -> ok_tm sig (full defs) w G t A ->
  ok_tm sig core (unfold_world sig defs w) (unfold_ctx sig defs G) (unfold_tm sig defs t) (unfold_ty sig defs A) *
  verdict_le (kernel_judge sig (full defs) w G t)
    (kernel_judge sig core (unfold_world sig defs w) (unfold_ctx sig defs G) (unfold_tm sig defs t)).
Proof.
  intros separate entries w G t A fits typed.
  assert (natural_core : hook_natural sig core) by (destruct hooks_natural; now split).
  apply (unfold_ok_tm sig core naturality stable natural_core (good_grows _ _ (plain_good sig core eq_refl))
    defs separate entries no_evidence); [|exact typed|exact fits].
  intros. apply verdict_no_marks.
Qed.

Theorem registered_good defs : registered defs -> forall k d, defs k = Some d -> entry_good defs k d.
Proof.
  intros made. induction made as [|fuel defs key q next made IH step]; [discriminate|].
  unfold define in step.
  destruct (reserved key && (negb (is_some (defs key)) && accepts fuel defs q)) eqn:tests; [|discriminate].
  injection step as <-. rewrite !andb_true_iff in tests. destruct tests as [name [fresh tests]].
  unfold accepts in tests. rewrite !andb_true_iff in tests. destruct tests as [ctx_ok [ty_ok [typed marked]]].
  apply type_matches_sound in typed. apply infer_kernel_sound in typed.
  apply includes_verdict_sound in marked.
  assert (undefined : defs key = None) by (destruct (defs key); [discriminate|reflexivity]).
  assert (more : grows defs (added defs key q)).
  { intros k d found. unfold added. destruct (eqb_const sig k key) eqn:same; [|exact found].
    apply eqb_const_sound in same. subst k. congruence. }
  assert (ok : proper (added defs key q)).
  { intros k d. unfold added. destruct (eqb_const sig k key) eqn:same.
    - apply eqb_const_sound in same. now subst k.
    - intros found. exact (good_name _ _ _ (IH k d found)). }
  destruct (covered_same defs _ more ok) as [tys [_ [ctxs _]]].
  assert (entries : forall k d, defs k = Some d -> entry_ok sig core defs d)
    by (intros k d found; exact (good_entry _ _ _ (IH k d found))).
  assert (before : proper defs) by (intros k d found; exact (good_name _ _ _ (IH k d found))).
  assert (interfaces : forall k d, defs k = Some d ->
    ok_ty sig (full defs) (body_world sig d) (def_arity sig d) (def_result sig d))
    by (intros k d found; exact (good_interface _ _ _ (IH k d found))).
  intros k d found. unfold added in found. destruct (eqb_const sig k key) eqn:same.
  - apply eqb_const_sound in same. subst k. injection found as <-.
    destruct (ctxs _ ctx_ok) as [ctx_next ctx_same]. destruct (tys _ ty_ok) as [ty_next ty_same].
    pose proof (fitting_top sig (asked_marks q) (asked_arity q)) as fits.
    destruct (unfold_plain defs (proper_plain defs before) entries _ _ _ _ fits typed)
      as [body verdicts]. unfold asked_world in body, verdicts, marked. rewrite unfold_top in body, verdicts.
    constructor; cbn [def_arity def_result def_marks]; try assumption.
    + constructor; unfold body_world; cbn [def_arity def_result def_marks def_body def_declared]; rewrite ?ctx_same, ?ty_same;
        [exact body|exact (verdict_trans _ _ _ marked verdicts)].
    + apply (interface_grows _ _ _ _ _ more ok).
      exact (ok_type sig (full defs) stable (full_good defs) (table_results defs before interfaces) _ _ _ _ fits typed).
  - destruct (IH k d found) as [name' arity' result' entry' interface'].
    destruct (ctxs _ arity') as [ctx_next ctx_same]. destruct (tys _ result') as [ty_next ty_same].
    constructor; try assumption.
    + destruct entry' as [body verdicts]. constructor; now rewrite ?ctx_same, ?ty_same.
    + exact (interface_grows _ _ _ _ _ more ok interface').
Qed.

(* The two theorems that a kernel with registered definitions satisfies *)
Theorem registered_type defs : registered defs -> forall w G t A, fitting sig w G ->
  ok_tm sig (full defs) w G t A -> ok_ty sig (full defs) w G A.
Proof.
  intros made. apply ok_type; [exact stable|exact (full_good defs)|]. apply table_results.
  - intros k d found. exact (good_name _ _ _ (registered_good defs made k d found)).
  - intros k d found. exact (good_interface _ _ _ (registered_good defs made k d found)).
Qed.

Theorem registered_conservative defs : registered defs -> forall w G t A, fitting sig w G ->
  ok_tm sig (full defs) w G t A ->
  ok_tm sig core (unfold_world sig defs w) (unfold_ctx sig defs G) (unfold_tm sig defs t) (unfold_ty sig defs A) *
  verdict_le (kernel_judge sig (full defs) w G t)
    (kernel_judge sig core (unfold_world sig defs w) (unfold_ctx sig defs G) (unfold_tm sig defs t)).
Proof.
  intros made w G t A fits typed.
  apply unfold_plain; [| |exact fits|exact typed].
  - apply proper_plain. intros k d found. exact (good_name _ _ _ (registered_good defs made k d found)).
  - intros k d found. exact (good_entry _ _ _ (registered_good defs made k d found)).
Qed.
End Registry.
