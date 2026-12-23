From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst Duality GraySupport GrayMarks
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

(* The total duality D of Duality.v, on the kernel judgment of Kernel/Typing.v.

   D acts on rules entrywise (premise contexts, types, terms and
   substitutions are dualized; marks, numbers and verdicts are kept), and on
   worlds through their values. The main theorem, [dual_ok_tm], says: if every
   head of a table [kit] has, at the dual index and the dual kind, the dual
   rule in a table [kit'], then D sends every derivation over [kit] to a
   derivation over [kit'] of the dual judgment. Its other premises are the
   ones that do not mention formers: the marks that the kernel finds are
   invariant ([judge_dual], [object_dual]), and the coherence case
   ([coh_dual_case], the kernel form of Duality.v's [coh_dual]).

   [kit'] is a parameter, because the dual of a rule is not always a rule of
   the same table: the dual of FULL's ε_h : ι ∘ ⟨h⟩ ⇒ h runs h ⇒ ι ∘ ⟨h⟩.
   [dual_kit] below is the dual table of any table. Which heads of BREP, FULL
   and SUB are their own duals, and the derivation of the others in the
   kernel, are not done here (ledger (R-form)). *)

Section Args.
Context (sig : Signature).
Local Notation K := (constants sig).

(* Coherences keep their arguments under substitution and views. *)
Lemma args_lookup (s : Sub K) i : coh_args_sub s -> coh_args_tm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; intros h; [exact I|]. cbn [sub_lookup]. destruct h as [hs ht].
  destruct (Nat.eqb i (sub_len K s)); auto.
Qed.

Lemma args_subst :
  (forall (A : Ty K) s, coh_args_ty A -> coh_args_sub s -> coh_args_ty (subst_ty A s)) /\
  (forall t s, coh_args_tm t -> coh_args_sub s -> coh_args_tm (subst_tm K t s)) /\
  (forall G : Ctx K, True) /\
  (forall r s, coh_args_sub r -> coh_args_sub s -> coh_args_sub (compose K r s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose coh_args_ty coh_args_tm coh_args_sub] in *; try exact I; try (intuition eauto using args_lookup; fail).
  - destruct H2 as (p & a & l & r). split; [exact p|]. split; [exact a|]. split; [rewrite compose_length; exact l|auto].
Qed.

Lemma args_view n r p m : coh_args_sub r -> coh_args_sub (snd (view sig n r p m)).
Proof.
  intros h. induction m as [|m IH]; [exact I|]. cbn [view].
  destruct (view sig n r p m) as [n' r']. cbn [snd] in *.
  destruct (Nat.ltb m p); cbn [snd coh_args_sub coh_args_tm]; auto using args_lookup.
Qed.

Lemma args_id n : coh_args_sub (id_sub_n K n).
Proof. induction n; cbn [id_sub_n coh_args_sub coh_args_tm]; auto. Qed.

End Args.

Section Raw.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (dk : K -> K) (cd : Ctx K -> Ctx K) (ct : Ctx K -> Ty K -> Ty K) (cq : Ctx K -> nat -> nat).
Local Notation dty := (dual_ty dk cd ct cq).
Local Notation dtm := (dual_tm dk cd ct cq).
Local Notation dctx := (dual_ctx dk cd ct cq).
Local Notation dsub := (dual_sub dk cd ct cq).
Local Notation ddata := (dual_data dk cd ct cq).

Definition dual_premise (h : premise K) : premise K :=
  match h with
  | has_ctx D ms => has_ctx (dctx D) ms
  | has_ty D ms A => has_ty (dctx D) ms (dty A)
  | has_tm D ms t A tags => has_tm (dctx D) ms (dtm t) (dty A) tags
  | has_sub D ms s E ns => has_sub (dctx D) ms (dsub s) (dctx E) ns
  | has_item D ms n A tags lifted => has_item (dctx D) ms n (dty A) tags lifted
  end.

Definition dual_rule (r : rule K) : rule K :=
  {| parameters := parameters r;
     premises := map dual_premise (premises r);
     arity := dctx (arity r);
     arity_marks := arity_marks r;
     result := dty (result r);
     declared := declared r;
     is_lift := is_lift r;
     shape := option_map dtm (shape r) |}.

Definition dual_world (w : world K) : world K :=
  {| given := given w; ambient := ambient w; size := size w; values := dsub (values w) |}.

Lemma dual_id_sub n : dsub (id_sub_n K n) = id_sub_n K n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [id_sub_n dual_sub dual_tm]. now rewrite IH. Qed.

Lemma dual_top ms n : dual_world (top sig ms n) = top sig ms n.
Proof. unfold dual_world, top. cbn [given ambient size values]. now rewrite dual_id_sub. Qed.

Lemma dual_view n r p m :
  view sig n (dsub r) p m = (fst (view sig n r p m), dsub (snd (view sig n r p m))).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [view].
  rewrite IH. destruct (view sig n r p m) as [n' r']. cbn [fst snd].
  destruct (Nat.ltb m p); cbn [fst snd dual_sub dual_tm]; [|reflexivity].
  now rewrite dual_sub_lookup.
Qed.

Lemma dual_viewed ms w p m ns :
  viewed sig ms (dual_world w) p m ns = dual_world (viewed sig ms w p m ns).
Proof.
  unfold viewed, dual_world. cbn [given ambient size values].
  rewrite dual_view. reflexivity.
Qed.

Lemma dual_premise_world p env ms D :
  premise_world sig p (dual_world env) ms (dctx D) = dual_world (premise_world sig p env ms D).
Proof. unfold premise_world. rewrite dual_ctx_len. apply dual_viewed. Qed.

Lemma dual_argument_world w vs s r :
  argument_world sig (dual_world w) vs (dsub s) (dual_rule r) = dual_world (argument_world sig w vs s r).
Proof.
  unfold argument_world, dual_world, parameter_marks. cbn [given ambient size values parameters arity_marks dual_rule].
  now rewrite dual_compose.
Qed.

Lemma dual_room w : room sig (dual_world w) = room sig w.
Proof. unfold room, dual_world. cbn [values]. apply dual_sub_len. Qed.

Lemma dual_item n ix : item n (ddata ix) = option_map dtm (item n ix).
Proof.
  revert n. induction ix as [|G ms ix IH|A ix IH|t ix IH|s ix IH]; intros n; cbn [item dual_data]; auto.
  destruct n; [reflexivity|apply IH].
Qed.
End Raw.

Section Transfer.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit kit' : formers K).
Context (dk : K -> K) (cd : Ctx K -> Ctx K) (ct : Ctx K -> Ty K -> Ty K) (cq : Ctx K -> nat -> nat).
Local Notation dty := (dual_ty dk cd ct cq).
Local Notation dtm := (dual_tm dk cd ct cq).
Local Notation dctx := (dual_ctx dk cd ct cq).
Local Notation dsub := (dual_sub dk cd ct cq).
Local Notation ddata := (dual_data dk cd ct cq).
Local Notation dworld := (dual_world sig dk cd ct cq).
Local Notation drule := (dual_rule sig dk cd ct cq).
Local Notation dpremise := (dual_premise sig dk cd ct cq).
Local Notation alone D := (top sig [] (len D)).

(* The dual table has the dual rule at the dual head, wherever the premises
   of the head hold. *)
Hypothesis head_dual : forall k ix r env,
  head (rule_of kit) k ix = Some r -> ok_premises sig kit env (parameters r) ix (premises r) ->
  head (rule_of kit') (dk k) (ddata ix) = Some (drule r).

(* What a premise judges has its coherences' arguments. Premise contexts
   other than [has_ctx]'s, and the target of [has_sub], are not judged by the
   premise itself, so they are not asked for. *)
Definition premise_args (ix : Data K) (h : premise K) : Prop :=
  match h with
  | has_ctx D _ => coh_args_ctx D
  | has_ty _ _ A => coh_args_ty A
  | has_tm _ _ t A _ => coh_args_tm t /\ coh_args_ty A
  | has_sub _ _ s _ _ => coh_args_sub s
  | has_item _ _ n A _ _ => coh_args_ty A /\ (forall t, item n ix = Some t -> coh_args_tm t)
  end.

(* Local, one fact per former: if what the premises judge has its
   coherences' arguments, so do the index and the result. The global fact
   (every typed term has them, [ok_tm_args]) is proved below from this. *)
Hypothesis index_args : forall k ix r,
  head (rule_of kit) k ix = Some r -> Forall (premise_args ix) (premises r) ->
  coh_args_data ix /\ coh_args_ty (result r).

(* The marks that the kernel finds for a typed term are those of its dual, in
   every world whose values have their arguments. *)
Definition good (w : world K) := coh_args_sub (values w).
Hypothesis judge_dual : forall w G t A, good w -> ok_tm sig kit w G t A ->
  kernel_judge sig kit' (dworld w) (dctx G) (dtm t) = kernel_judge sig kit w G t.
Hypothesis object_dual : forall w G t A h, good w -> ok_tm sig kit w G t A ->
  object_ok sig kit' (dworld w) h (dtm t) = object_ok sig kit w h t.

(* Typed syntax has its coherences' arguments. *)
Lemma args_lookup_ctx (G : Ctx K) i A : coh_args_ctx G -> lookup G i = Some A -> coh_args_ty A.
Proof.
  induction G as [|G IH B]; intros h found; [discriminate|]. cbn [lookup] in found. destruct h as [hG hB].
  destruct (Nat.eqb i (len G)); [now injection found as <-|eauto].
Qed.

Fixpoint ok_ctx_args w G (d : ok_ctx sig kit w G) {struct d} : coh_args_ctx G
with ok_ty_args w G A (d : ok_ty sig kit w G A) {struct d} : coh_args_ty A
with ok_tm_args w G t A (d : ok_tm sig kit w G t A) {struct d} : coh_args_tm t /\ coh_args_ty A
with ok_sub_args w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} : coh_args_sub s
with ok_premises_args env p ix hs (d : ok_premises sig kit env p ix hs) {struct d} : Forall (premise_args ix) hs.
Proof.
  - destruct d as [|G A wf a]; [exact I|]. split; [exact (ok_ctx_args _ _ wf)|exact (ok_ty_args _ _ _ a)].
  - destruct d as [G wf|G A t u dt du]; [exact I|].
    destruct (ok_tm_args _ _ _ _ dt) as [ht hA]. split; [exact hA|split; [exact ht|exact (proj1 (ok_tm_args _ _ _ _ du))]].
  - destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs].
    + split; [exact I|exact (args_lookup_ctx G i A (ok_ctx_args _ _ wf) found)].
    + pose proof (ok_ty_args _ _ _ a) as hA. pose proof (ok_sub_args _ _ _ _ _ args) as hs.
      split; [|exact (proj1 (args_subst sig) _ _ hA hs)].
      split; [exact (inhabits past)|]. split; [exact hA|].
      split; [exact (proj2 (Kernel.Substitution.ok_sub_scope sig kit _ _ _ _ _ args))|exact hs].
    + destruct (index_args k ix r found (ok_premises_args _ _ _ _ hs)) as [hix hr]. pose proof (ok_sub_args _ _ _ _ _ args) as hsub.
      split; [split; [exact hix|exact hsub]|exact (proj1 (args_subst sig) _ _ hr hsub)].
  - destruct d as [G ns wf marked|G s D t A ns ds dt marked]; [exact I|].
    split; [exact (ok_sub_args _ _ _ _ _ ds)|exact (proj1 (ok_tm_args _ _ _ _ dt))].
  - destruct d as [p ix|p ix D ns rest a hs|p ix D ns A rest a hs|p ix D ns t A tags rest a marked hs
                  |p ix D ns s E ks rest a hs|p ix D ns n t A tags lifted rest found a marked hs];
      [constructor|constructor; [|exact (ok_premises_args _ _ _ _ hs)]..]; cbn [premise_args].
    + exact (ok_ctx_args _ _ a).
    + exact (ok_ty_args _ _ _ a).
    + exact (ok_tm_args _ _ _ _ a).
    + exact (ok_sub_args _ _ _ _ _ a).
    + destruct (ok_tm_args _ _ _ _ a) as [ht hA]. split; [exact hA|].
      intros t' found'. rewrite found in found'. injection found' as <-. exact ht.
Qed.


(* The coherence case: from the typed coherence and the duals of its parts. *)
Hypothesis coh_dual_case : forall w G D A t u s,
  pasting D -> ok_ctx sig kit (alone D) D -> ok_ty sig kit (alone D) D (arr A t u) ->
  kernel_side (rule_of kit) D A t u = true -> ok_sub sig kit w G s D [] ->
  ok_ctx sig kit' (alone D) (dctx D) -> ok_ty sig kit' (alone D) (dctx D) (dty (arr A t u)) ->
  ok_sub sig kit' (dworld w) (dctx G) (dsub s) (dctx D) [] ->
  ok_tm sig kit' (dworld w) (dctx G) (dtm (coh D (arr A t u) s)) (dty (subst_ty (arr A t u) s)).

Lemma dual_mark w G t A tag : good w -> ok_tm sig kit w G t A ->
  satisfies_mark sig kit' (dworld w) (dctx G) (dtm t) tag = satisfies_mark sig kit w G t tag.
Proof.
  intros gw typed. destruct tag; cbn [satisfies_mark];
    [now rewrite (judge_dual w G t A gw typed)..|exact (object_dual w G t A grade gw typed)| |].
  (* Scheme and gap marks are context marks of a variable: D keeps variables and marks. *)
  all: destruct t; reflexivity.
Qed.

Lemma dual_marks_list w G t A tags : good w -> ok_tm sig kit w G t A ->
  forallb (satisfies_mark sig kit' (dworld w) (dctx G) (dtm t)) tags =
  forallb (satisfies_mark sig kit w G t) tags.
Proof.
  intros gw typed. induction tags as [|tag tags IH]; [reflexivity|].
  cbn [forallb]. now rewrite IH, (dual_mark w G t A tag gw typed).
Qed.

Definition entries_typed w G (s : Sub K) :=
  forall i, i < sub_len K s -> { A : Ty K & ok_tm sig kit w G (sub_lookup K s i) A }.

Lemma dual_satisfies w G s ns : good w -> entries_typed w G s ->
  satisfies_marks sig kit' (dworld w) (dctx G) (dsub s) ns = satisfies_marks sig kit w G s ns.
Proof.
  intros gw typed. unfold satisfies_marks. induction ns as [|[i tag] ns IH]; [reflexivity|].
  cbn [forallb]. rewrite IH, dual_sub_len. f_equal.
  destruct (Nat.ltb i (sub_len K s)) eqn:inside; [|reflexivity]. cbn [andb].
  apply Nat.ltb_lt in inside. destruct (typed i inside) as [A d].
  rewrite dual_sub_lookup. exact (dual_mark w G _ A tag gw d).
Qed.

Lemma dual_judges w G s : good w -> entries_typed w G s ->
  kernel_judges sig kit' (dworld w) (dctx G) (dsub s) = kernel_judges sig kit w G s.
Proof.
  intros gw. induction s as [|s IH t]; intros typed; [reflexivity|].
  cbn [kernel_judges dual_sub]. f_equal.
  - apply IH. intros i bound. assert (i < sub_len K (sub_extend s t)) as wide by (cbn [sub_len]; lia).
    destruct (typed i wide) as [A d]. cbn [sub_lookup] in d.
    rewrite (proj2 (Nat.eqb_neq i (sub_len K s)) ltac:(lia)) in d. now exists A.
  - assert (sub_len K s < sub_len K (sub_extend s t)) as last by (cbn [sub_len]; lia).
    destruct (typed _ last) as [A d]. cbn [sub_lookup] in d. rewrite Nat.eqb_refl in d.
    f_equal. exact (judge_dual w G t A gw d).
Qed.

Lemma ok_sub_entries w G s D ns : ok_sub sig kit w G s D ns -> entries_typed w G s.
Proof. intros d. exact (ok_sub_term sig kit w G s D ns d). Qed.

Lemma dual_premises_at w G s r : good w -> entries_typed w G s ->
  premises_at sig kit' (dworld w) (dctx G) (dsub s) (drule r) = dworld (premises_at sig kit w G s r).
Proof.
  intros gw typed. unfold premises_at. rewrite (dual_judges w G s gw typed).
  apply dual_argument_world.
Qed.

Lemma good_top ms n : good (top sig ms n).
Proof. apply args_id. Qed.

Lemma good_premise_world p env ns D : good env -> good (premise_world sig p env ns D).
Proof. intros g. apply args_view, g. Qed.

Lemma good_premises_at w G s D ns r : good w -> ok_sub sig kit w G s D ns -> good (premises_at sig kit w G s r).
Proof. intros g d. apply (args_subst sig); [exact (ok_sub_args _ _ _ _ _ d)|exact g]. Qed.

Fixpoint dual_ok_ctx w G (d : ok_ctx sig kit w G) {struct d} : good w -> ok_ctx sig kit' (dworld w) (dctx G)
with dual_ok_ty w G A (d : ok_ty sig kit w G A) {struct d} : good w -> ok_ty sig kit' (dworld w) (dctx G) (dty A)
with dual_ok_tm w G t A (d : ok_tm sig kit w G t A) {struct d} : good w ->
  ok_tm sig kit' (dworld w) (dctx G) (dtm t) (dty A)
with dual_ok_sub w G s D ns (d : ok_sub sig kit w G s D ns) {struct d} : good w ->
  ok_sub sig kit' (dworld w) (dctx G) (dsub s) (dctx D) ns
with dual_ok_premises env p ix hs (d : ok_premises sig kit env p ix hs) {struct d} : good env ->
  ok_premises sig kit' (dworld env) p (ddata ix) (map dpremise hs).
Proof.
  - intros gw. destruct d as [|G A wf a]; cbn [dual_ctx].
    + constructor.
    + constructor; [exact (dual_ok_ctx _ _ wf gw)|exact (dual_ok_ty _ _ _ a gw)].
  - intros gw. destruct d as [G wf|G A t u dt du]; cbn [dual_ty].
    + constructor. exact (dual_ok_ctx _ _ wf gw).
    + destruct (Nat.eqb (dim K A) 0); constructor;
        first [exact (dual_ok_tm _ _ _ _ dt gw)|exact (dual_ok_tm _ _ _ _ du gw)].
  - intros gw. destruct d as [G i A wf found|G D A t u s past wf a test args|G k ix r s found args hs].
    + cbn [dual_tm]. constructor; [exact (dual_ok_ctx _ _ wf gw)|].
      now rewrite dual_ctx_lookup, found.
    + apply coh_dual_case; try assumption.
      * pose proof (dual_ok_ctx _ _ wf (good_top _ _)) as e. now rewrite dual_top in e.
      * pose proof (dual_ok_ty _ _ _ a (good_top _ _)) as e. now rewrite dual_top in e.
      * exact (dual_ok_sub _ _ _ _ _ args gw).
    + cbn [dual_tm]. rewrite dual_subst_ty.
      pose proof (dual_ok_premises _ _ _ _ hs (good_premises_at w G s _ _ r gw args)) as hs'.
      rewrite <- (dual_premises_at w G s r gw (ok_sub_entries _ _ _ _ _ args)) in hs'.
      exact (ok_former sig kit' (dworld w) (dctx G) (dk k) (ddata ix) (drule r) (dsub s)
               (head_dual k ix r _ found hs) (dual_ok_sub _ _ _ _ _ args gw) hs').
  - intros gw. destruct d as [G ns wf marked|G s D t A ns ds dt marked].
    + cbn [dual_sub dual_ctx]. constructor; [exact (dual_ok_ctx _ _ wf gw)|].
      change (sub_empty (K:=K)) with (dsub sub_empty).
      rewrite (dual_satisfies w G sub_empty ns gw); [exact marked|].
      intros i bound. cbn [sub_len] in bound. lia.
    + cbn [dual_sub dual_ctx]. constructor.
      * exact (dual_ok_sub _ _ _ _ _ ds gw).
      * pose proof (dual_ok_tm _ _ _ _ dt gw) as e. rewrite dual_subst_ty in e. exact e.
      * pose proof (dual_satisfies w G (sub_extend s t) ns gw) as e. cbn [dual_sub] in e. rewrite e; [exact marked|].
        exact (ok_sub_entries _ _ _ _ _ (ok_snoc sig kit w G s D t A ns ds dt marked)).
  - intros ge. destruct d as [p ix|p ix D ns rest a hs|p ix D ns A rest a hs|p ix D ns t A tags rest a marked hs
                  |p ix D ns s E ks rest a hs|p ix D ns n t A tags lifted rest found a marked hs];
      cbn [map dual_premise]; [constructor|..];
      pose proof (good_premise_world p env ns D ge) as gi.
    + constructor; [|exact (dual_ok_premises _ _ _ _ hs ge)].
      rewrite dual_premise_world. exact (dual_ok_ctx _ _ a gi).
    + constructor; [|exact (dual_ok_premises _ _ _ _ hs ge)].
      rewrite dual_premise_world. exact (dual_ok_ty _ _ _ a gi).
    + constructor; [| |exact (dual_ok_premises _ _ _ _ hs ge)]; rewrite dual_premise_world.
      * exact (dual_ok_tm _ _ _ _ a gi).
      * now rewrite (dual_marks_list _ _ _ _ tags gi a).
    + constructor; [|exact (dual_ok_premises _ _ _ _ hs ge)].
      rewrite dual_premise_world. exact (dual_ok_sub _ _ _ _ _ a gi).
    + apply (premise_item sig kit' _ _ _ _ _ _ (dtm t)); [| | |exact (dual_ok_premises _ _ _ _ hs ge)].
      * now rewrite dual_item, found.
      * rewrite dual_premise_world. exact (dual_ok_tm _ _ _ _ a gi).
      * rewrite dual_premise_world. now rewrite (dual_marks_list _ _ _ _ tags gi a).
Qed.

End Transfer.

(* Scope is kept by D: a coherence's arguments are reordered within their own
   range. *)
Section Scope.
Context {K : Type} (dk : K -> K) (cd : Ctx K -> Ctx K) (ct : Ctx K -> Ty K -> Ty K) (cq : Ctx K -> nat -> nat).
Local Notation dty := (dual_ty dk cd ct cq).
Local Notation dtm := (dual_tm dk cd ct cq).
Local Notation dctx := (dual_ctx dk cd ct cq).
Local Notation dsub := (dual_sub dk cd ct cq).

Lemma reorder_upto_scoped n q (r : Sub K) m : m <= sub_len K r -> scoped_sub n r ->
  scoped_sub n (reorder_upto q r m).
Proof.
  induction m as [|m IH]; intros bound ok; [exact I|]. cbn [reorder_upto scoped_sub]. split; [apply IH; [lia|exact ok]|].
  destruct (Nat.ltb (q m) (sub_len K r)) eqn:inside; [apply Nat.ltb_lt in inside|];
    apply scoped_lookup; (lia || exact ok).
Qed.

Lemma dual_scoped n :
  (forall A, scoped_ty n A -> scoped_ty n (dty A)) /\
  (forall t, scoped_tm n t -> scoped_tm n (dtm t)) /\
  (forall G : Ctx K, True) /\
  (forall s, scoped_sub n s -> scoped_sub n (dsub s)).
Proof.
  apply syntax_ind; intros; cbn [dual_ty dual_tm dual_sub scoped_ty scoped_tm scoped_sub] in *; try exact I; auto.
  - destruct (Nat.eqb (dim K A) 0); cbn [scoped_ty]; tauto.
  - unfold reorder. apply reorder_upto_scoped; [lia|auto].
  - tauto.
Qed.

Lemma dual_ctx_scoped G : ctx_scoped G = true -> ctx_scoped (dctx G) = true.
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [ctx_scoped dual_ctx].
  rewrite !andb_true_iff, dual_ctx_len, !(proj1 (scope_test _)). intros [g a]. split; [auto|].
  now apply dual_scoped.
Qed.
End Scope.

(* The dual of a table of formers: at the dual kind and the dual index, the
   dual rule; the hooks and the evidence read the dual of the term. Since D
   is an involution only where coherences have their arguments, the heads of
   this table are the duals of those of [kit] at indices with [coh_args_data]
   ([index_args] in the transfer theorem). *)
Section Table.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (dk : K -> K) (cd : Ctx K -> Ctx K) (ct : Ctx K -> Ty K -> Ty K) (cq : Ctx K -> nat -> nat).
Local Notation dty := (dual_ty dk cd ct cq).
Local Notation dtm := (dual_tm dk cd ct cq).
Local Notation dctx := (dual_ctx dk cd ct cq).
Local Notation dsub := (dual_sub dk cd ct cq).
Local Notation ddata := (dual_data dk cd ct cq).
Local Notation dworld := (dual_world sig dk cd ct cq).
Local Notation drule := (dual_rule sig dk cd ct cq).

Definition dual_hooks (h : hooks K) : hooks K :=
  {| cell_hook := fun t A => cell_hook h (dtm t) (dty A); object_hook := fun ms t => object_hook h ms (dtm t) |}.

Definition dual_kit (kit : formers K) : formers K :=
  {| rule_of := fun k ix => option_map drule (rule_of kit (dk k) (ddata ix));
     hook := option_map dual_hooks (hook kit);
     evidence := fun w G t => evidence kit (dworld w) (dctx G) (dtm t) |}.

Lemma dual_rule_scoped r : rule_scoped r = true -> rule_scoped (drule r) = true.
Proof.
  unfold rule_scoped. cbn [dual_rule parameters arity result]. rewrite !andb_true_iff, !Nat.leb_le, dual_ctx_len.
  intros (p & G & A). split; [exact p|]. split; [now apply dual_ctx_scoped|].
  apply (proj1 (scope_test _)). apply (proj1 (scope_test _)) in A. now apply dual_scoped.
Qed.

Hypothesis dk_invol : forall k, dk (dk k) = k.
Hypothesis data_invol : forall ix, coh_args_data ix -> ddata (ddata ix) = ix.

Lemma dual_kit_head kit k ix r : coh_args_data ix ->
  head (rule_of kit) k ix = Some r -> head (rule_of (dual_kit kit)) (dk k) (ddata ix) = Some (drule r).
Proof.
  intros args found. unfold head in *. cbn [rule_of dual_kit]. rewrite dk_invol, (data_invol ix args).
  destruct (rule_of kit k ix) as [r'|]; [|discriminate]. cbn [option_map].
  destruct (rule_scoped r') eqn:scope; [|discriminate]. injection found as <-.
  now rewrite (dual_rule_scoped r' scope).
Qed.
End Table.
