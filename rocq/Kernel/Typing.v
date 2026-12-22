From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith PastingCheck Subst GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks.
Import ListNotations.

(* The typing judgment of the kernel, for any table of formers, and its checker. *)
Section Typing.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).
Local Notation head := (head (rule_of kit)).
Local Notation side := (kernel_side (rule_of kit)).
Local Notation judges := (kernel_judges sig kit).
Local Notation satisfies := (satisfies_marks sig kit).
Local Notation has_marks w G t tags := (forallb (satisfies_mark sig kit w G t) tags).

Local Notation candidate := (candidate sig kit).
Local Notation world := (world sig).
Local Notation top := (top sig).
Local Notation inside := (premise_world sig).
Local Notation alone D := (top [] (len D)).

(* Where the premises of an application are judged *)
Definition premises_at (w : world) G s (r : rule K) := argument_world sig w (judges w G s) s r.

Inductive ok_ctx (w : world) : Ctx K -> Type :=
| ok_empty : ok_ctx w empty
| ok_extend : forall G A, ok_ctx w G -> ok_ty w G A -> ok_ctx w (extend G A)
with ok_ty (w : world) : Ctx K -> Ty K -> Type :=
| ok_star : forall G, ok_ctx w G -> ok_ty w G star
| ok_arr : forall G A t u, ok_tm w G t A -> ok_tm w G u A -> ok_ty w G (arr A t u)
with ok_tm (w : world) : Ctx K -> Tm K -> Ty K -> Type :=
| ok_var : forall G i A, ok_ctx w G -> lookup G i = Some A -> ok_tm w G (var i) A
| ok_coh : forall G D A t u s,
    pasting D -> ok_ctx (alone D) D -> ok_ty (alone D) D (arr A t u) ->
    side D A t u = true -> ok_sub w G s D [] ->
    ok_tm w G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| ok_former : forall G k ix r s,
    head k ix = Some r -> ok_sub w G s (arity r) (arity_marks r) ->
    ok_premises (premises_at w G s r) (parameters r) ix (premises r) ->
    ok_tm w G (former k ix s) (subst_ty (result r) s)
with ok_sub (w : world) : Ctx K -> Sub K -> Ctx K -> marks -> Type :=
| ok_nil : forall G ns, ok_ctx w G -> satisfies w G sub_empty ns = true ->
    ok_sub w G sub_empty empty ns
| ok_snoc : forall G s D t A ns,
    ok_sub w G s D [] -> ok_tm w G t (subst_ty A s) ->
    satisfies w G (sub_extend s t) ns = true ->
    ok_sub w G (sub_extend s t) (extend D A) ns
(* Here w is the world of the parameters, and p is their number. *)
with ok_premises (w : world) : nat -> Data K -> list (premise K) -> Type :=
| no_premise : forall p ix, ok_premises w p ix []
| premise_ctx : forall p ix D ns rest,
    ok_ctx (inside p w ns D) D ->
    ok_premises w p ix rest -> ok_premises w p ix (has_ctx D ns :: rest)
| premise_ty : forall p ix D ns A rest,
    ok_ty (inside p w ns D) D A ->
    ok_premises w p ix rest -> ok_premises w p ix (has_ty D ns A :: rest)
| premise_tm : forall p ix D ns t A tags rest,
    ok_tm (inside p w ns D) D t A ->
    has_marks (inside p w ns D) D t tags = true ->
    ok_premises w p ix rest -> ok_premises w p ix (has_tm D ns t A tags :: rest)
| premise_sub : forall p ix D ns s E ks rest,
    ok_sub (inside p w ns D) D s E ks ->
    ok_premises w p ix rest -> ok_premises w p ix (has_sub D ns s E ks :: rest)
| premise_item : forall p ix D ns n t A tags lifted rest,
    item n ix = Some t -> ok_tm (inside p w ns D) D t A ->
    has_marks (inside p w ns D) D t tags = true ->
    ok_premises w p ix rest -> ok_premises w p ix (has_item D ns n A tags lifted :: rest).

Lemma ok_candidate w G t A : ok_tm w G t A -> candidate G t = Some A.
Proof. intros typed. destruct typed; cbn [candidate]; try easy. now rewrite e. Qed.

Theorem ok_unique w ns G t A B : ok_tm w G t A -> ok_tm ns G t B -> A = B.
Proof. intros one two. apply ok_candidate in one, two. congruence. Qed.

Fixpoint ok_sub_ambient w G s D ns (d : ok_sub w G s D ns) : ok_ctx w G :=
  match d in ok_sub _ H _ _ _ return ok_ctx w H with
  | ok_nil _ _ _ wf _ => wf
  | ok_snoc _ _ _ _ _ _ _ prefix _ _ => ok_sub_ambient _ _ _ _ _ prefix
  end.

Lemma ok_tm_ambient w G t A : ok_tm w G t A -> ok_ctx w G.
Proof. intros typed. destruct typed; eauto using ok_sub_ambient. Qed.

Lemma ok_ty_ambient w G A : ok_ty w G A -> ok_ctx w G.
Proof. intros typed. destruct typed; eauto using ok_tm_ambient. Qed.

Lemma ok_sub_marks w G s D ns : ok_sub w G s D ns -> satisfies w G s ns = true.
Proof. intros typed. now destruct typed. Qed.

(* The premises of a former are not parts of the term, so a checker for them is
   a parameter here. Everything else is structural in the term. *)
Section Structural.
Context (check_premises : world -> Data K -> rule K -> bool).

Fixpoint check_ctx w (G : Ctx K) : bool :=
  match G with
  | empty => true
  | extend G A => check_ctx w G && check_ty w G A
  end
with check_ty w G A {struct A} : bool :=
  match A with
  | star => true
  | arr B t u => type_matches sig (infer_tm w G t) B && type_matches sig (infer_tm w G u) B
  end
with infer_tm w G t {struct t} : option (Ty K) :=
  match t with
  | var i => lookup G i
  | cst _ => None
  | coh D B s =>
      if check_ctx (alone D) D && check_ty (alone D) D B && check_sub w G s D []
      then match B with
           | arr A t u =>
               if check_pasting (eqb_const sig) D && side D A t u
               then Some (subst_ty B s) else None
           | star => None
           end
      else None
  | former k ix s =>
      match head k ix with
      | Some r =>
          if check_sub w G s (arity r) (arity_marks r) && check_premises (premises_at w G s r) ix r
          then Some (subst_ty (result r) s) else None
      | None => None
      end
  end
with check_sub w G s D ns {struct s} : bool :=
  match s, D with
  | sub_empty, empty => satisfies w G sub_empty ns
  | sub_extend r t, extend D A =>
      check_sub w G r D [] && type_matches sig (infer_tm w G t) (subst_ty A r) &&
      satisfies w G (sub_extend r t) ns
  | _, _ => false
  end.

Definition infer w G t := if check_ctx w G then infer_tm w G t else None.

Definition check_premise p env ix (h : premise K) : bool :=
  match h with
  | has_item D ds n A tags _ =>
      let w := inside p env ds D in
      match item n ix with
      | Some t => check_ctx w D && (type_matches sig (infer_tm w D t) A && has_marks w D t tags)
      | None => false
      end
  | has_ctx D ds => check_ctx (inside p env ds D) D
  | has_ty D ds A => let w := inside p env ds D in check_ctx w D && check_ty w D A
  | has_tm D ds t A tags =>
      let w := inside p env ds D in
      check_ctx w D && (type_matches sig (infer_tm w D t) A && has_marks w D t tags)
  | has_sub D ds s E ns => let w := inside p env ds D in check_ctx w D && check_sub w D s E ns
  end.

Hypothesis premises_sound : forall env ix r,
  check_premises env ix r = true -> ok_premises env (parameters r) ix (premises r).

Fixpoint check_ctx_sound w G (checked : check_ctx w G = true) {struct G} : ok_ctx w G
with check_ty_sound w G A (ambient : ok_ctx w G) (checked : check_ty w G A = true)
    {struct A} : ok_ty w G A
with infer_tm_sound w G t A (ambient : ok_ctx w G) (checked : infer_tm w G t = Some A)
    {struct t} : ok_tm w G t A
with check_sub_sound w G s D ns (ambient : ok_ctx w G) (checked : check_sub w G s D ns = true)
    {struct s} : ok_sub w G s D ns.
Proof.
  - destruct G as [|G A]; [constructor|].
    cbn [check_ctx] in checked. apply andb_true_iff in checked as [prefix ty].
    pose proof (check_ctx_sound w G prefix) as wf.
    exact (ok_extend w G A wf (check_ty_sound w G A wf ty)).
  - destruct A as [|A t u]; [now constructor|].
    cbn [check_ty] in checked. apply andb_true_iff in checked as [source target].
    apply type_matches_sound in source, target.
    exact (ok_arr w G A t u (infer_tm_sound w G t A ambient source)
      (infer_tm_sound w G u A ambient target)).
  - destruct t as [i|D B s|k|k ix s]; cbn [infer_tm] in checked.
    + now constructor.
    + destruct (check_ctx (alone D) D && check_ty (alone D) D B && check_sub w G s D []) eqn:tests; [|discriminate].
      rewrite !andb_true_iff in tests. destruct tests as [[ctx ty] args].
      pose proof (check_ctx_sound (alone D) D ctx) as wf.
      pose proof (check_ty_sound (alone D) D B wf ty) as type_B.
      destruct B as [|B t u]; [discriminate|].
      destruct (check_pasting (eqb_const sig) D && side D B t u) eqn:tests; [|discriminate].
      apply andb_true_iff in tests as [ps allowed]. injection checked as <-.
      exact (ok_coh w G D B t u s (check_pasting_sound _ (eqb_const_sound sig) D ps)
        wf type_B allowed (check_sub_sound w G s D [] ambient args)).
    + discriminate.
    + destruct (head k ix) as [r|] eqn:found; [|discriminate].
      destruct (check_sub w G s (arity r) (arity_marks r) &&
        check_premises (premises_at w G s r) ix r) eqn:tests; [|discriminate].
      apply andb_true_iff in tests as [args holds]. injection checked as <-.
      exact (ok_former w G k ix r s found
        (check_sub_sound w G s _ _ ambient args) (premises_sound _ _ _ holds)).
  - destruct s as [|s t], D as [|D A]; try discriminate; [now constructor|].
    cbn [check_sub] in checked. rewrite !andb_true_iff in checked.
    destruct checked as [[prefix term] marked]. apply type_matches_sound in term.
    exact (ok_snoc w G s D t A ns (check_sub_sound w G s D [] ambient prefix)
      (infer_tm_sound w G t _ ambient term) marked).
Qed.

Lemma check_premise_list_sound env p ix hs :
  forallb (check_premise p env ix) hs = true -> ok_premises env p ix hs.
Proof.
  induction hs as [|h hs IH]; [constructor|]. cbn [forallb]. intros all.
  apply andb_true_iff in all as [here rest]. apply IH in rest.
  destruct h; cbn [check_premise] in here;
    [|apply andb_true_iff in here as [ctx here]..|
     destruct (item n ix) as [t|] eqn:found; [apply andb_true_iff in here as [ctx here]|discriminate]].
  - constructor; [now apply check_ctx_sound|exact rest].
  - constructor; [apply check_ty_sound; [now apply check_ctx_sound|exact here]|exact rest].
  - apply andb_true_iff in here as [here tags]. apply type_matches_sound in here.
    constructor; [apply infer_tm_sound; [now apply check_ctx_sound|exact here]|exact tags|exact rest].
  - constructor; [apply check_sub_sound; [now apply check_ctx_sound|exact here]|exact rest].
  - apply andb_true_iff in here as [here tags]. apply type_matches_sound in here.
    econstructor; [exact found|apply infer_tm_sound; [now apply check_ctx_sound|exact here]|exact tags|exact rest].
Qed.
End Structural.

(* Fuel bounds the nesting of premises within premises. The Boolean is the
   answer when fuel runs out. With false, an accepted term is typed. With true,
   a rejected term is not typed. If neither happens, there was too little fuel. *)
Fixpoint premises_ok (exhausted : bool) fuel env ix (r : rule K) : bool :=
  match fuel with
  | 0 => exhausted
  | S fuel => forallb (check_premise (premises_ok exhausted fuel) (parameters r) env ix) (premises r)
  end.

Lemma premises_ok_sound fuel env ix r :
  premises_ok false fuel env ix r = true -> ok_premises env (parameters r) ix (premises r).
Proof.
  revert env ix r. induction fuel as [|fuel IH]; intros env ix r; [discriminate|].
  apply check_premise_list_sound. exact IH.
Qed.

Definition infer_kernel fuel := infer (premises_ok false fuel).
Definition refuted fuel w G t A : bool :=
  negb (type_matches sig (infer (premises_ok true fuel) w G t) A).

Theorem infer_kernel_sound fuel w G t A :
  infer_kernel fuel w G t = Some A -> ok_tm w G t A.
Proof.
  unfold infer_kernel, infer. destruct (check_ctx _ w G) eqn:ctx; [|discriminate].
  apply infer_tm_sound; [apply premises_ok_sound|].
  revert ctx. apply check_ctx_sound, premises_ok_sound.
Qed.

(* How deeply premises are nested in a derivation *)
Fixpoint ctx_depth w G (d : ok_ctx w G) : nat :=
  match d with
  | ok_empty _ => 0
  | ok_extend _ _ _ wf a => Nat.max (ctx_depth _ _ wf) (ty_depth _ _ _ a)
  end
with ty_depth w G A (d : ok_ty w G A) : nat :=
  match d with
  | ok_star _ _ wf => ctx_depth _ _ wf
  | ok_arr _ _ _ _ _ a b => Nat.max (tm_depth _ _ _ _ a) (tm_depth _ _ _ _ b)
  end
with tm_depth w G t A (d : ok_tm w G t A) : nat :=
  match d with
  | ok_var _ _ _ _ wf _ => ctx_depth _ _ wf
  | ok_coh _ _ _ _ _ _ _ _ wf a _ s =>
      Nat.max (ctx_depth _ _ wf) (Nat.max (ty_depth _ _ _ a) (sub_depth _ _ _ _ _ s))
  | ok_former _ _ _ _ _ _ _ s hs => Nat.max (sub_depth _ _ _ _ _ s) (S (premises_depth _ _ _ _ hs))
  end
with sub_depth w G s D ns (d : ok_sub w G s D ns) : nat :=
  match d with
  | ok_nil _ _ _ wf _ => ctx_depth _ _ wf
  | ok_snoc _ _ _ _ _ _ _ s t _ => Nat.max (sub_depth _ _ _ _ _ s) (tm_depth _ _ _ _ t)
  end
with premises_depth env p ix hs (d : ok_premises env p ix hs) : nat :=
  match d with
  | no_premise _ _ _ => 0
  | premise_item _ _ _ _ _ _ _ _ _ _ _ _ a _ rest => Nat.max (tm_depth _ _ _ _ a) (premises_depth _ _ _ _ rest)
  | premise_ctx _ _ _ _ _ _ a rest => Nat.max (ctx_depth _ _ a) (premises_depth _ _ _ _ rest)
  | premise_ty _ _ _ _ _ _ _ a rest => Nat.max (ty_depth _ _ _ a) (premises_depth _ _ _ _ rest)
  | premise_tm _ _ _ _ _ _ _ _ _ a _ rest => Nat.max (tm_depth _ _ _ _ a) (premises_depth _ _ _ _ rest)
  | premise_sub _ _ _ _ _ _ _ _ _ a rest => Nat.max (sub_depth _ _ _ _ _ a) (premises_depth _ _ _ _ rest)
  end.

Section Complete.
Hypothesis name_refl : forall name, eqb_const sig name name = true.
Local Notation enough b fuel n := (b = true \/ n <= fuel).

Fixpoint ctx_ambient_check b fuel w G (d : ok_ctx w G) (much : enough b fuel (ctx_depth w G d)) {struct d} :
  check_ctx (premises_ok b fuel) w G = true
with ty_complete b fuel w G A (d : ok_ty w G A) (much : enough b fuel (ty_depth w G A d)) {struct d} :
  check_ctx (premises_ok b fuel) w G = true /\ check_ty (premises_ok b fuel) w G A = true
with tm_complete b fuel w G t A (d : ok_tm w G t A) (much : enough b fuel (tm_depth w G t A d)) {struct d} :
  check_ctx (premises_ok b fuel) w G = true /\ infer_tm (premises_ok b fuel) w G t = Some A
with sub_complete b fuel w G s D ns (d : ok_sub w G s D ns)
    (much : enough b fuel (sub_depth w G s D ns d)) {struct d} :
  check_ctx (premises_ok b fuel) w G = true /\ check_sub (premises_ok b fuel) w G s D ns = true
with premises_complete b fuel env p ix hs (d : ok_premises env p ix hs)
    (much : enough b fuel (premises_depth env p ix hs d)) {struct d} :
  forallb (check_premise (premises_ok b fuel) p env ix) hs = true.
Proof.
  - destruct d as [|G A wf a]; [reflexivity|]. cbn [ctx_depth check_ctx] in *.
    rewrite (ctx_ambient_check b fuel w G wf) by (destruct much; [now left|right; lia]).
    exact (proj2 (ty_complete b fuel w G A a ltac:(destruct much; [now left|right; lia]))).
  - destruct d as [G wf|G A t u dt du]; cbn [ty_depth check_ty] in *.
    + split; [now apply (ctx_ambient_check b fuel w G wf)|reflexivity].
    + destruct (tm_complete b fuel w G t A dt ltac:(destruct much; [now left|right; lia])) as [ctx t_ok].
      destruct (tm_complete b fuel w G u A du ltac:(destruct much; [now left|right; lia])) as [_ u_ok].
      split; [exact ctx|]. now rewrite t_ok, u_ok, !type_matches_refl by exact name_refl.
  - destruct d as [G i A wf found|G D A t u s p wf a allowed args|G k ix r s found args hs];
      cbn [tm_depth infer_tm] in *.
    + split; [now apply (ctx_ambient_check b fuel w G wf)|exact found].
    + destruct (sub_complete b fuel w G s D [] args ltac:(destruct much; [now left|right; lia]))
        as [ctx args_ok].
      split; [exact ctx|]. rewrite args_ok.
      rewrite (ctx_ambient_check b fuel (alone D) D wf) by (destruct much; [now left|right; lia]).
      rewrite (proj2 (ty_complete b fuel (alone D) D _ a ltac:(destruct much; [now left|right; lia]))).
      cbn [andb]. now rewrite (check_pasting_complete (eqb_const sig) D p), allowed.
    + destruct (sub_complete b fuel w G s _ _ args ltac:(destruct much; [now left|right; lia]))
        as [ctx args_ok].
      split; [exact ctx|]. rewrite found, args_ok. cbn [andb].
      assert (holds : premises_ok b fuel (premises_at w G s r) ix r = true).
      { destruct fuel as [|fuel]; cbn [premises_ok].
        - destruct much as [yes|no]; [exact yes|lia].
        - apply (premises_complete b fuel _ _ _ _ hs).
          destruct much; [now left|right; lia]. }
      now rewrite holds.
  - destruct d as [G ns wf marked|G s D t A ns ds dt marked]; cbn [sub_depth check_sub] in *.
    + split; [now apply (ctx_ambient_check b fuel w G wf)|exact marked].
    + destruct (sub_complete b fuel w G s D [] ds ltac:(destruct much; [now left|right; lia]))
        as [ctx s_ok].
      destruct (tm_complete b fuel w G t _ dt ltac:(destruct much; [now left|right; lia])) as [_ t_ok].
      split; [exact ctx|]. now rewrite s_ok, t_ok, marked, type_matches_refl by exact name_refl.
  - destruct d as [p ix|p ix D w rest a hs|p ix D w A rest a hs|p ix D w t A tags rest a marked hs|p ix D w s E ns rest a hs|p ix D w n t A tags lifted rest found a marked hs];
      [reflexivity|..]; cbn [premises_depth forallb check_premise] in *;
      rewrite (premises_complete b fuel env p ix rest hs) by (destruct much; [now left|right; lia]);
      rewrite andb_true_r.
    + apply (ctx_ambient_check b fuel _ D a). destruct much; [now left|right; lia].
    + destruct (ty_complete b fuel _ D A a ltac:(destruct much; [now left|right; lia])) as [ctx ok].
      now rewrite ctx, ok.
    + destruct (tm_complete b fuel _ D t A a ltac:(destruct much; [now left|right; lia])) as [ctx ok].
      now rewrite ctx, ok, marked, type_matches_refl by exact name_refl.
    + destruct (sub_complete b fuel _ D s E ns a ltac:(destruct much; [now left|right; lia])) as [ctx ok].
      now rewrite ctx, ok.
    + destruct (tm_complete b fuel _ D t A a ltac:(destruct much; [now left|right; lia])) as [ctx ok].
      now rewrite found, ctx, ok, marked, type_matches_refl by exact name_refl.
Qed.

Theorem infer_kernel_complete w G t A (d : ok_tm w G t A) fuel :
  tm_depth w G t A d <= fuel -> infer_kernel fuel w G t = Some A.
Proof.
  intros much. unfold infer_kernel, infer.
  now destruct (tm_complete false fuel w G t A d (or_intror much)) as [-> ->].
Qed.

Theorem refuted_sound fuel w G t A : refuted fuel w G t A = true -> ok_tm w G t A -> False.
Proof.
  unfold refuted, infer. intros no d.
  destruct (tm_complete true fuel w G t A d (or_introl eq_refl)) as [ctx ok].
  rewrite ctx, ok, type_matches_refl in no by exact name_refl. discriminate.
Qed.
End Complete.
(* Formers without premises never nest, so one unit of fuel decides typing. *)
Section NoPremises.
Hypothesis flat : forall k ix r, head k ix = Some r -> premises r = [].

Lemma no_premises_depth env p ix hs (d : ok_premises env p ix hs) :
  hs = [] -> premises_depth env p ix hs d = 0.
Proof. destruct d; [reflexivity|discriminate..]. Qed.

Fixpoint ctx_flat w G (d : ok_ctx w G) {struct d} : ctx_depth w G d <= 1
with ty_flat w G A (d : ok_ty w G A) {struct d} : ty_depth w G A d <= 1
with tm_flat w G t A (d : ok_tm w G t A) {struct d} : tm_depth w G t A d <= 1
with sub_flat w G s D ns (d : ok_sub w G s D ns) {struct d} : sub_depth w G s D ns d <= 1.
Proof.
  - destruct d as [|G A wf a]; cbn [ctx_depth]; [lia|]. apply Nat.max_lub; [apply ctx_flat|apply ty_flat].
  - destruct d as [G wf|G A t u a b]; cbn [ty_depth]; [apply ctx_flat|]. apply Nat.max_lub; apply tm_flat.
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs]; cbn [tm_depth].
    + apply ctx_flat.
    + repeat apply Nat.max_lub; first [apply ctx_flat|apply ty_flat|apply sub_flat].
    + apply Nat.max_lub; [apply sub_flat|]. rewrite no_premises_depth; [lia|exact (flat k ix r found)].
  - destruct d as [G ns wf marked|G s D t A ns args term marked]; cbn [sub_depth]; [apply ctx_flat|].
    apply Nat.max_lub; [apply sub_flat|apply tm_flat].
Qed.
End NoPremises.
End Typing.
