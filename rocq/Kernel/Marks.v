From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst Kernel.Rules Kernel.Worlds.
From CaTTExp Require Import DerivedWithBase.
Import ListNotations.

Section Marks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).
Local Notation head := (head (rule_of kit)).
Local Notation coherence_case := (coherence_case (rule_of kit)).
Local Notation operation_case := (operation_case (rule_of kit)).
Local Notation world := (world K).
Local Notation room := (room sig).

Definition candidate (G : Ctx K) (t : Tm K) : option (Ty K) :=
  match t with
  | var i => lookup G i
  | coh _ A s => Some (subst_ty A s)
  | cst _ => None
  | former k ix s => option_map (fun r => subst_ty (result r) s) (head k ix)
  end.

(* Hooks read the instance, which only makes sense for terms in scope. *)
Definition hooked (w : world) t A : verdict :=
  match hook kit with
  | Some h => if tm_scoped (room w) t && ty_scoped (room w) A
      then cell_hook h (subst_tm K t (values w)) (subst_ty A (values w)) else no_marks
  | None => no_marks
  end.

(* The grades h for which an object is grpd_h *)
Definition grades (w : world) t : list nat :=
  if tm_scoped (room w) t then object_grades (hook kit) (ambient w) (subst_tm K t (values w)) else [].
Definition object_ok w h t := existsb (fun g => Nat.leb g h) (grades w t).

(* A scheme mark: from the context's marks only, for now. *)
Definition scheme_ok (w : world) (t : Tm K) n : bool :=
  match t with var x => has_mark (is_scheme n) (given w) x | _ => false end.
(* A gap mark: from the context's marks only, for now (chapter 8's source and
   closure clauses are Kernel/Gap.v, not yet part of the judgment). *)
Definition mix_ok (w : world) (t : Tm K) lo gap hi : bool :=
  match t with var x => has_mark (is_mix lo gap hi) (given w) x | _ => false end.

(* (OBJ-k): a cell of dimension at least k over an object that is grpd_k *)
Definition object_rule w (A : Ty K) : bool :=
  match endpoints A with
  | Some (_, b) => object_ok w (dim K A - 1) b && Nat.ltb 1 (dim K A)
  | None => false
  end.

Definition object_verdict w (A : Ty K) base :=
  let i := jinv base || object_rule w A in
  {| jinv := i; jps := jps base || (i && Nat.ltb 1 (dim K A)) |}.

Fixpoint kernel_factors w (cs : list cell) (judgments : list verdict)
    (args : list (Tm K)) (os : list nat) (g : tuple) : list factor :=
  match os, g with
  | o :: rest, v :: vs =>
      {| factor_dim := cell_dim cs v;
         factor_marks := nth v judgments no_marks;
         target_grpd := fun h => match nth_error args o with Some t => object_ok w h t | None => false end |}
      :: kernel_factors w cs judgments args rest vs
  | _, _ => []
  end.

(* coh and op say which case of the side condition holds *)
Definition coherence_marks (coh op : bool) w (D : Ctx K) (A : Ty K) (judgments : list verdict) (s : Sub K) :=
  let top := top_chain (homs D) in
  let fs := kernel_factors w (cells D) judgments (sub_terms sig s) (tl (objects D)) in
  {| jinv := coh || (op && forallb (fun g => gray_inv (fs g)) top);
     jps := Nat.ltb 0 (dim K A) && (op && forallb (fun g => gray_ps (fs g)) top) |}.

Definition kernel_coherence w (D : Ctx K) (B : Ty K) judgments s :=
  match B with
  | star => no_marks
  | arr A t u => coherence_marks (coherence_case D A t u) (operation_case D A t u) w D A judgments s
  end.

(* The marks of the arguments, read as marks of the parameters. *)
Definition marks_at (vs : list verdict) i : list mark :=
  (if jinv (nth i vs no_marks) then [inv] else []) ++
  (if jps (nth i vs no_marks) then [ps_mark] else []).
Definition parameter_marks vs (r : rule K) : marks :=
  filter (fun '(i, _) => Nat.ltb i (parameters r)) (arity_marks r) ++
  flat_map (fun i => map (pair i) (marks_at vs i)) (seq 0 (parameters r)).

(* The world of the parameters at an occurrence *)
Definition argument_world w vs s r : world :=
  {| given := parameter_marks vs r; ambient := ambient w; size := size w; values := compose K s (values w) |}.

(* A premise context has the parameters' marks, and its own on the other entries. *)
Definition premise_marks p (env ms : marks) : marks :=
  env ++ filter (fun '(i, _) => Nat.leb p i) ms.
Definition premise_world p (env : world) (ms : marks) (D : Ctx K) : world :=
  viewed sig (premise_marks p (given env) ms) env p (len D) ms.

(* Marks that a term has besides those of its own form *)
Definition further w (G : Ctx K) t A : verdict := join (hooked w t A) (evidence kit w G t).

Fixpoint kernel_judge w (G : Ctx K) (t : Tm K) {struct t} : verdict :=
  match candidate G t with
  | Some A => object_verdict w A (join
      match t with
      | var x => {| jinv := has_mark is_inv (given w) x; jps := has_mark is_ps (given w) x |}
      | cst k => no_marks
      | coh D B s => kernel_coherence w D B (kernel_judges w G s) s
      | former k ix s =>
          match head k ix with
          | Some r =>
              let env := argument_world w (kernel_judges w G s) s r in
              let lifted_inv :=
                (is_lift r && (Nat.leb (parameters r) (sub_len K s) && sub_scoped (room w) s)) &&
                forallb (fun h =>
                  match h with
                  | has_item D ns n _ _ true =>
                      jinv (judge_item (premise_world (parameters r) env ns D) D ix n)
                  | _ => true
                  end) (premises r) in
              {| jinv := jinv (declared r) || lifted_inv; jps := jps (declared r) |}
          | None => no_marks
          end
      end (further w G t A))
  | None => no_marks
  end
with kernel_judges w G s {struct s} : list verdict :=
  match s with
  | sub_empty => []
  | sub_extend r t => kernel_judges w G r ++ [kernel_judge w G t]
  end
with judge_item w D ix n {struct ix} : verdict :=
  match ix with
  | d_nil => no_marks
  | d_ctx _ _ rest => judge_item w D rest n
  | d_ty _ rest => judge_item w D rest n
  | d_sub _ rest => judge_item w D rest n
  | d_tm t rest => match n with 0 => kernel_judge w D t | S n => judge_item w D rest n end
  end.

Definition lifts_inv w env ix s (r : rule K) : bool :=
  (is_lift r && (Nat.leb (parameters r) (sub_len K s) && sub_scoped (room w) s)) &&
  forallb (fun h =>
    match h with
    | has_item D ns n _ _ true => jinv (judge_item (premise_world (parameters r) env ns D) D ix n)
    | _ => true
    end) (premises r).
(* The marks of a term without the clauses that read only its type and shape *)
Definition own_marks w (G : Ctx K) t : verdict :=
  match t with
  | var x => {| jinv := has_mark is_inv (given w) x; jps := has_mark is_ps (given w) x |}
  | cst k => no_marks
  | coh D B s => kernel_coherence w D B (kernel_judges w G s) s
  | former k ix s =>
      match head k ix with
      | Some r =>
          {| jinv := jinv (declared r) || lifts_inv w (argument_world w (kernel_judges w G s) s r) ix s r;
             jps := jps (declared r) |}
      | None => no_marks
      end
  end.

Lemma judge_unfolds w G t : kernel_judge w G t =
  match candidate G t with
  | Some A => object_verdict w A (join (own_marks w G t) (further w G t A))
  | None => no_marks
  end.
Proof. now destruct t. Qed.

Lemma judge_item_term w D ix n t : item n ix = Some t ->
  judge_item w D ix n = kernel_judge w D t.
Proof.
  revert n. induction ix; intros n; cbn [item judge_item]; auto; [discriminate|].
  destruct n; [now intros [= ->]|apply IHix].
Qed.

Definition satisfies_mark w G t tag : bool :=
  match tag with
  | inv => jinv (kernel_judge w G t)
  | ps_mark => jps (kernel_judge w G t)
  | grpd h => object_ok w h t
  | scheme n => scheme_ok w t n
  | mix lo gap hi => mix_ok w t lo gap hi
  end.

Definition satisfies_marks w G (s : Sub K) (ns : marks) : bool :=
  forallb (fun '(i, tag) =>
    Nat.ltb i (sub_len K s) && satisfies_mark w G (sub_lookup K s i) tag) ns.

Lemma satisfied_at w G s ns i tag :
  satisfies_marks w G s ns = true -> In (i, tag) ns ->
  i < sub_len K s /\ satisfies_mark w G (sub_lookup K s i) tag = true.
Proof.
  unfold satisfies_marks. rewrite forallb_forall. intros tested member.
  specialize (tested (i, tag) member). cbn beta iota in tested.
  now rewrite andb_true_iff, Nat.ltb_lt in tested.
Qed.

Lemma judges_length w G s : length (kernel_judges w G s) = sub_len K s.
Proof. induction s; [reflexivity|]. cbn [kernel_judges sub_len]. rewrite length_app, IHs. cbn. lia. Qed.

Lemma judges_nth w G s i : i < sub_len K s ->
  nth i (kernel_judges w G s) no_marks = kernel_judge w G (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; cbn [sub_len]; [lia|]. intros bound.
  cbn [kernel_judges sub_lookup]. destruct (Nat.eqb i (sub_len K s)) eqn:last.
  - apply Nat.eqb_eq in last. subst i. rewrite app_nth2; rewrite judges_length; [|lia].
    now rewrite Nat.sub_diag.
  - apply Nat.eqb_neq in last. rewrite app_nth1 by (rewrite judges_length; lia). apply IH. lia.
Qed.

Lemma object_ok_at w h t : object_ok w h t = true <-> exists g, g <= h /\ In g (grades w t).
Proof.
  unfold object_ok. rewrite existsb_exists. split; intros (g & one & two); exists g;
    [now rewrite Nat.leb_le in two|now rewrite Nat.leb_le].
Qed.

End Marks.

(* Comparing verdicts *)
Lemma verdict_le_refl v : verdict_le v v.
Proof. split; intros yes; exact yes. Qed.

Lemma verdict_trans u v w : verdict_le u v -> verdict_le v w -> verdict_le u w.
Proof. intros [a b] [c d]. split; intros yes; auto. Qed.

Lemma verdict_no_marks v : verdict_le no_marks v.
Proof. split; intros [=]. Qed.

Lemma nth_verdict xs ys i :
  Forall2 verdict_le xs ys -> verdict_le (nth i xs no_marks) (nth i ys no_marks).
Proof.
  intros related. revert i. induction related; intros [|i]; cbn [nth];
    try assumption; try apply IHrelated; apply verdict_le_refl.
Qed.

Lemma and_le a b c d : bool_implies a c -> bool_implies b d -> bool_implies (a && b) (c && d).
Proof. unfold bool_implies. rewrite !andb_true_iff. tauto. Qed.
Lemma or_le a b c d : bool_implies a c -> bool_implies b d -> bool_implies (a || b) (c || d).
Proof. unfold bool_implies. rewrite !orb_true_iff. tauto. Qed.
Lemma le_same a : bool_implies a a.
Proof. now intros yes. Qed.

Lemma join_le u v u' v' : verdict_le u u' -> verdict_le v v' -> verdict_le (join u v) (join u' v').
Proof. intros [a b] [c d]. split; now apply or_le. Qed.

(* Comparing two kernels, each in its own world, along a map of terms *)
Section Compare.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit kit' : formers K).

Definition objects_le w w' (f : Tm K -> Tm K) := forall t, grades_le (grades sig kit w t) (grades sig kit' w' (f t)).

Lemma object_ok_le w w' f h t : objects_le w w' f ->
  bool_implies (object_ok sig kit w h t) (object_ok sig kit' w' h (f t)).
Proof.
  intros le yes. apply object_ok_at in yes as (g & bound & present).
  apply le in present as (g' & bound' & present). apply object_ok_at. exists g'. split; [lia|exact present].
Qed.

Lemma object_verdict_le w w' A B u v :
  dim K A = dim K B -> bool_implies (object_rule sig kit w A) (object_rule sig kit' w' B) ->
  verdict_le u v -> verdict_le (object_verdict sig kit w A u) (object_verdict sig kit' w' B v).
Proof.
  intros dims object [invertible pseudo]. unfold verdict_le, object_verdict.
  cbn [jinv jps]. rewrite dims. split.
  - now apply or_le.
  - apply or_le; [exact pseudo|]. apply and_le; [now apply or_le|apply le_same].
Qed.

Lemma object_rule_le w w' f A B : objects_le w w' f -> dim K A = dim K B ->
  (forall a b, endpoints A = Some (a, b) -> exists a', endpoints B = Some (a', f b)) ->
  bool_implies (object_rule sig kit w A) (object_rule sig kit' w' B).
Proof.
  intros le dims ends. unfold object_rule. destruct (endpoints A) as [[a b]|]; [|discriminate].
  destruct (ends a b eq_refl) as [a' ->]. rewrite dims. apply and_le; [now apply object_ok_le|apply le_same].
Qed.

Lemma factors_le w w' f cs outs tuple args xs ys :
  Forall2 verdict_le xs ys -> objects_le w w' f ->
  Forall2 factor_le (kernel_factors sig kit w cs xs args outs tuple)
    (kernel_factors sig kit' w' cs ys (map f args) outs tuple).
Proof.
  intros judgments object_map. revert tuple.
  induction outs as [|o outs IH]; intros [|x xs']; simpl; try constructor.
  - split; [reflexivity|]. split; [now apply nth_verdict|].
    intros h. rewrite nth_error_map. destruct (nth_error args o); [now apply object_ok_le|discriminate].
  - apply IH.
Qed.

Lemma coherence_marks_le w w' f coh coh' op op' D A A' r r' xs ys :
  bool_implies coh coh' -> bool_implies op op' -> dim K A = dim K A' ->
  Forall2 verdict_le xs ys -> sub_terms sig r' = map f (sub_terms sig r) -> objects_le w w' f ->
  verdict_le (coherence_marks sig kit coh op w D A xs r) (coherence_marks sig kit' coh' op' w' D A' ys r').
Proof.
  intros coh_le op_le same comparisons args object_map.
  assert (related : forall g, Forall2 factor_le
    (kernel_factors sig kit w (cells D) xs (sub_terms sig r) (tl (objects D)) g)
    (kernel_factors sig kit' w' (cells D) ys (sub_terms sig r') (tl (objects D)) g)).
  { intros g. rewrite args. now apply factors_le. }
  assert (all_le : forall (p : list factor -> bool),
    (forall fs gs, Forall2 factor_le fs gs -> bool_implies (p fs) (p gs)) ->
    bool_implies
      (op && forallb (fun g => p (kernel_factors sig kit w (cells D) xs
        (sub_terms sig r) (tl (objects D)) g)) (top_chain (homs D)))
      (op' && forallb (fun g => p (kernel_factors sig kit' w' (cells D) ys
        (sub_terms sig r') (tl (objects D)) g)) (top_chain (homs D)))).
  { intros p mono. apply and_le; [exact op_le|].
    unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (mono _ _ (related g) (valid g present)). }
  unfold verdict_le. cbn [coherence_marks jinv jps]. rewrite <- same. split.
  - apply or_le; [exact coh_le|exact (all_le _ gray_inv_mono)].
  - apply and_le; [apply le_same|exact (all_le _ gray_ps_mono)].
Qed.

End Compare.

Section Stability.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).
Local Notation head := (head (rule_of kit)).
Local Notation coherence_case := (coherence_case (rule_of kit)).
Local Notation operation_case := (operation_case (rule_of kit)).
Local Notation world := (world K).
Local Notation room := (room sig).

Local Notation candidate := (candidate sig kit).
Local Notation kernel_judge := (kernel_judge sig kit).
Local Notation kernel_judges := (kernel_judges sig kit).
Local Notation judge_item := (judge_item sig kit).
Local Notation own_marks := (own_marks sig kit).
Local Notation object_rule := (object_rule sig kit).
Local Notation object_verdict := (object_verdict sig kit).
Local Notation hooked := (hooked sig kit).
Local Notation further := (further sig kit).
Local Notation kernel_coherence := (kernel_coherence sig kit).
Local Notation premise_world := (premise_world sig).
Local Notation argument_world := (argument_world sig).
Local Notation objects_le := (objects_le sig kit kit).
Local Notation parameter_marks := (parameter_marks sig).

Lemma object_rule_judge w G t A : candidate G t = Some A ->
  bool_implies (object_rule w A) (jinv (kernel_judge w G t)).
Proof.
  intros found. rewrite judge_unfolds, found. cbn [object_verdict jinv]. unfold bool_implies.
  rewrite orb_true_iff. tauto.
Qed.

Lemma pseudo_of_inv w G t A : candidate G t = Some A ->
  bool_implies (jinv (kernel_judge w G t) && Nat.ltb 1 (dim K A)) (jps (kernel_judge w G t)).
Proof.
  intros found. rewrite judge_unfolds, found. cbn [object_verdict jinv jps]. unfold bool_implies.
  rewrite orb_true_iff. tauto.
Qed.

(* A verdict at least as strong as the parts of a term is as strong as the whole. *)
Lemma absorb_object w G t A v : candidate G t = Some A ->
  verdict_le v (kernel_judge w G t) -> verdict_le (object_verdict w A v) (kernel_judge w G t).
Proof.
  intros typed [invertible pseudo].
  assert (kept : bool_implies (jinv v || object_rule w A) (jinv (kernel_judge w G t))).
  { intros yes. apply orb_true_iff in yes as [yes|yes]; [exact (invertible yes)|].
    exact (object_rule_judge w G t A typed yes). }
  split; [exact kept|]. cbn [object_verdict jps]. intros yes.
  apply orb_true_iff in yes as [yes|yes]; [exact (pseudo yes)|].
  apply andb_true_iff in yes as [yes dims]. apply (pseudo_of_inv w G t A typed).
  apply andb_true_iff. split; [exact (kept yes)|exact dims].
Qed.

Lemma absorb_further w G t A : candidate G t = Some A ->
  verdict_le (further w G t A) (kernel_judge w G t).
Proof.
  intros found. rewrite judge_unfolds, found. split; cbn [object_verdict join jinv jps]; unfold bool_implies;
    rewrite !orb_true_iff; tauto.
Qed.

Lemma absorb_hook w G t A : candidate G t = Some A -> verdict_le (hooked w t A) (kernel_judge w G t).
Proof.
  intros found. eapply verdict_trans; [|exact (absorb_further w G t A found)]. unfold further.
  split; cbn [join jinv jps]; intros ->; reflexivity.
Qed.
Lemma absorb_evidence w G t A : candidate G t = Some A -> verdict_le (evidence kit w G t) (kernel_judge w G t).
Proof.
  intros found. eapply verdict_trans; [|exact (absorb_further w G t A found)]. unfold further.
  split; cbn [join jinv jps]; intros ->; apply orb_true_r.
Qed.

Lemma absorb_own w G t A : candidate G t = Some A ->
  verdict_le (own_marks w G t) (kernel_judge w G t).
Proof.
  intros found. rewrite judge_unfolds, found. split; cbn [object_verdict join jinv jps]; unfold bool_implies;
    rewrite !orb_true_iff; tauto.
Qed.

Lemma join_least u v z : verdict_le u z -> verdict_le v z -> verdict_le (join u v) z.
Proof. intros [a b] [c d]. split; cbn [join jinv jps]; intros yes; apply orb_true_iff in yes as []; auto. Qed.

Lemma parameter_marks_le vs ws (r : rule K) :
  Forall2 verdict_le vs ws -> marks_le (parameter_marks vs r) (parameter_marks ws r).
Proof.
  intros related. apply marks_le_app_both; [apply marks_le_refl|].
  intros i tag present. apply in_flat_map in present as (j & range & present).
  apply in_map_iff in present as (m & [= -> ->] & present).
  destruct (nth_verdict vs ws i related) as [invertible pseudo].
  apply granted_in, in_flat_map. exists i. split; [exact range|]. apply in_map.
  unfold marks_at in *. rewrite in_app_iff in *. destruct present as [here|here].
  - destruct (jinv (nth i vs no_marks)); [|contradiction]. rewrite (invertible eq_refl). now left.
  - destruct (jps (nth i vs no_marks)); [|contradiction]. rewrite (pseudo eq_refl). now right.
Qed.

(* Moving to a further instance *)
Section Move.
Context (stable : hook_stable (hook kit)).
Context (w w' : world) (s : Sub K) (moves : carries sig kit w s w').

Lemma moved_scope :
  (forall A, scoped_ty (room w) A -> scoped_ty (room w') (subst_ty A s)) /\
  (forall t, scoped_tm (room w) t -> scoped_tm (room w') (subst_tm K t s)).
Proof.
  destruct moves as (r & [lens scoped_move objects scoped more source same]).
  destruct (subst_scoped (room w') s source) as [tys [tms _]].
  destruct (scoped_mono (K:=K) (room w) (sub_len K s)) as [mono_ty [mono_tm _]].
  split; intros x here; [now apply tys, mono_ty|now apply tms, mono_tm].
Qed.

Lemma hooked_moves t A : verdict_le (hooked w t A) (hooked w' (subst_tm K t s) (subst_ty A s)).
Proof.
  destruct stable as [cells _]. unfold hooked. destruct (hook kit) as [h|]; [|apply verdict_le_refl].
  destruct (tm_scoped (room w) t && ty_scoped (room w) A) eqn:scope; [|apply verdict_no_marks].
  apply andb_true_iff in scope as [one two].
  apply (scope_test (room w)) in one. apply (scope_test (room w)) in two.
  destruct moved_scope as [tys tms].
  rewrite (proj2 (proj1 (proj2 (scope_test (room w'))) _) (tms t one)),
    (proj2 (proj1 (scope_test (room w')) _) (tys A two)). cbn [andb].
  destruct moves as (r & moved). destruct (carried_terms sig kit _ _ _ _ moved) as [same_ty same_tm].
  rewrite <- (same_ty A two), <- (same_tm t one). destruct moved as [lens scoped_move objects scoped more source same].
  apply cells; rewrite lens; now apply (subst_scoped (size w) (values w)).
Qed.

Lemma grades_move : objects_le w w' (fun t => subst_tm K t s).
Proof.
  intros t. unfold grades. destruct (tm_scoped (room w) t) eqn:one; [|intros g []].
  apply (scope_test (room w)) in one. destruct moved_scope as [tys tms].
  rewrite (proj2 (proj1 (proj2 (scope_test (room w'))) _) (tms t one)).
  destruct moves as (r & moved). destruct (carried_terms sig kit _ _ _ _ moved) as [_ same_tm].
  rewrite <- (same_tm t one). destruct moved as [lens scoped_move objects scoped more source same].
  apply (objects_stable _ stable); [|exact objects].
  rewrite lens. now apply (subst_scoped (size w) (values w)).
Qed.

(* The arguments of a former move with it. *)
Lemma arguments_move x vs vs' r : scoped_sub (room w) x ->
  stays sig kit (argument_world w vs x r) (argument_world w' vs' (compose K x s) r).
Proof.
  intros scope. destruct moves as (r' & moved).
  destruct (carried_terms sig kit _ _ _ _ moved) as [_ same_tm]. destruct moved as [lens scoped_move objects scoped more source same].
  unfold stays. exists r'. unfold argument_world, Worlds.room. cbn [size values ambient]. split; cbn [size values ambient];
    unfold Worlds.room; cbn [values]; rewrite ?compose_length, ?id_sub_len; try assumption; try reflexivity.
  - now apply (subst_scoped (size w) (values w)).
  - now apply (id_sub_scoped sig).
  - intros i bound. rewrite lookup_id_sub. cbn [subst_tm].
    rewrite !lookup_compose by (rewrite ?compose_length; exact bound).
    apply same_tm. now apply scoped_lookup.
Qed.
End Move.

(* The same instance with more marks, or a further one *)
Record world_le (w w' : world) : Prop := {
  given_le : marks_le (given w) (given w');
  instance_le : stays sig kit w w'
}.

Lemma scheme_ok_le w w' t n : world_le w w' -> scheme_ok sig w t n = true -> scheme_ok sig w' t n = true.
Proof.
  intros le. destruct t; cbn [scheme_ok]; try discriminate.
  exact (granted_mono _ _ _ (scheme n) (given_le _ _ le)).
Qed.
Lemma mix_ok_le w w' t lo gap hi : world_le w w' -> mix_ok sig w t lo gap hi = true -> mix_ok sig w' t lo gap hi = true.
Proof.
  intros le. destruct t; cbn [mix_ok]; try discriminate.
  exact (granted_mono _ _ _ (mix lo gap hi) (given_le _ _ le)).
Qed.

Context (stable : hook_stable (hook kit)).

Lemma premise_world_le p env env' ms D : p <= room env ->
  world_le env env' -> world_le (premise_world p env ms D) (premise_world p env' ms D).
Proof.
  intros enough [marked moved]. split.
  - apply marks_le_app_both; [exact marked|apply marks_le_refl].
  - now apply (carries_view sig kit stable).
Qed.

Lemma world_le_refl w : scoped_sub (size w) (values w) -> world_le w w.
Proof. intros good. split; [apply marks_le_refl|now apply stays_refl]. Qed.
Lemma argument_world_le w w' x vs vs' r : world_le w w' -> scoped_sub (room w) x ->
  parameters r <= sub_len K x -> Forall2 verdict_le vs vs' ->
  world_le (argument_world w vs x r) (argument_world w' vs' x r).
Proof.
  intros le scope bound related. split.
  - now apply parameter_marks_le.
  - pose proof (arguments_move w w' _ (instance_le _ _ le) x vs vs' r scope) as moved.
    now rewrite (proj2 (proj2 (proj2 (subst_identity _)))) in moved.
Qed.

End Stability.

(* A kernel can grow in its formers, its hook and its evidence. *)
Record kernel_le (sig : Signature) (kit kit' : formers (constants sig)) : Prop := {
  rules_grow : forall k ix r, rule_of kit k ix = Some r -> rule_of kit' k ix = Some r;
  hooks_grow : hook_le (hook kit) (hook kit');
  evidence_grows : forall w w' G t, world_le sig kit' w w' ->
    verdict_le (evidence kit w G t) (evidence kit' w' G t)
}.

Arguments rules_grow {sig kit kit'} _.
Arguments hooks_grow {sig kit kit'} _.
Arguments evidence_grows {sig kit kit'} _.

Section Growth.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit kit' : formers K) (grows : kernel_le sig kit kit') (stable : hook_stable (hook kit')).
Local Notation one := (rule_of kit).
Local Notation two := (rule_of kit').
Local Notation world_le := (world_le sig kit').

Lemma extended_head k ix r : head one k ix = Some r -> head two k ix = Some r.
Proof.
  unfold head. destruct (one k ix) as [r'|] eqn:found; [|discriminate].
  now rewrite (rules_grow grows k ix r' found).
Qed.

Lemma extended_shape :
  (forall A B, shape_ty one A = Some B -> shape_ty two A = Some B) /\
  (forall t u, shape_tm one t = Some u -> shape_tm two t = Some u) /\
  (forall G D, shape_ctx one G = Some D -> shape_ctx two G = Some D) /\
  (forall s r, shape_sub one s = Some r -> shape_sub two s = Some r).
Proof.
  apply syntax_ind; simpl; intros; try assumption.
  - destruct (shape_ty one A), (shape_tm one t), (shape_tm one u); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (shape_ctx one G), (shape_ty one A), (shape_sub one s); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl), (H1 _ eq_refl).
  - destruct (head one k ix) as [r|] eqn:found; [|discriminate].
    rewrite (extended_head k ix r found). destruct (shape r); [|discriminate].
    destruct (shape_sub one s); [|discriminate]. now rewrite (H _ eq_refl).
  - destruct (shape_ctx one G), (shape_ty one A); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
  - destruct (shape_sub one s), (shape_tm one t); try discriminate.
    now rewrite (H _ eq_refl), (H0 _ eq_refl).
Qed.

Lemma extended_side case D A t u : bool_implies (shape_side one case D A t u) (shape_side two case D A t u).
Proof.
  unfold shape_side. destruct extended_shape as [tys [tms [ctxs _]]].
  destruct (shape_ctx one D) eqn:ctx; [|discriminate]. destruct (shape_ty one A) eqn:ty; [|discriminate].
  destruct (shape_tm one t) eqn:src; [|discriminate]. destruct (shape_tm one u) eqn:dst; [|discriminate].
  rewrite (ctxs _ _ ctx), (tys _ _ ty), (tms _ _ src), (tms _ _ dst). apply le_same.
Qed.

Lemma extended_candidate G t A : candidate sig kit G t = Some A -> candidate sig kit' G t = Some A.
Proof.
  destruct t as [i|D B s|k|k ix s]; cbn [candidate]; auto.
  destruct (head one k ix) as [r|] eqn:found; [|discriminate]. now rewrite (extended_head k ix r found).
Qed.

Lemma extended_objects w : objects_le sig kit kit' w w (fun t => t).
Proof.
  intros t. unfold grades. destruct (tm_scoped _ t); [|intros g []].
  apply (hook_grades_le _ _ (hooks_grow grows)).
Qed.

Lemma extended_hooked w t A : verdict_le (hooked sig kit w t A) (hooked sig kit' w t A).
Proof.
  pose proof (cells_le _ _ (hooks_grow grows) (subst_tm K t (values w)) (subst_ty A (values w))) as le.
  unfold hooked, cell_marks in *. destruct (tm_scoped _ t && ty_scoped _ A).
  - destruct (hook kit); [|apply verdict_no_marks]. now destruct (hook kit').
  - destruct (hook kit); apply verdict_no_marks.
Qed.

(* Objects and hooks, moved to a further instance in the larger kernel *)
Lemma objects_carry w w' s : carries sig kit' w s w' -> objects_le sig kit kit' w w' (fun t => subst_tm K t s).
Proof.
  intros moved t. eapply grades_trans; [apply extended_objects|exact (grades_move sig kit' stable w w' s moved t)].
Qed.

Lemma hooked_carry w w' s t A : carries sig kit' w s w' ->
  verdict_le (hooked sig kit w t A) (hooked sig kit' w' (subst_tm K t s) (subst_ty A s)).
Proof.
  intros moved. eapply verdict_trans; [apply extended_hooked|now apply hooked_moves].
Qed.

Lemma objects_mono w w' : world_le w w' -> objects_le sig kit kit' w w' (fun t => t).
Proof.
  intros [_ moved] t. pose proof (objects_carry w w' _ moved t) as le. cbn beta in le.
  now rewrite (proj1 (proj2 (subst_identity _))) in le.
Qed.

Lemma object_rule_mono w w' A : world_le w w' -> bool_implies (object_rule sig kit w A) (object_rule sig kit' w' A).
Proof.
  intros le. apply (object_rule_le sig kit kit' w w' (fun t => t)); [now apply objects_mono|reflexivity|].
  intros a b ->. now exists a.
Qed.

Lemma coherence_grows w w' f D B r r' xs ys :
  Forall2 verdict_le xs ys -> sub_terms sig r' = map f (sub_terms sig r) -> objects_le sig kit kit' w w' f ->
  verdict_le (kernel_coherence sig kit w D B xs r) (kernel_coherence sig kit' w' D B ys r').
Proof.
  destruct B as [|A t u]; [intros; apply verdict_le_refl|]. intros.
  apply (coherence_marks_le sig kit kit' w w' f); try assumption; try apply extended_side. reflexivity.
Qed.

Lemma further_mono w w' G t A : world_le w w' ->
  verdict_le (further sig kit w G t A) (further sig kit' w' G t A).
Proof.
  intros le. apply join_le; [|now apply (evidence_grows grows)].
  pose proof (hooked_carry w w' _ t A (instance_le _ _ _ _ le)) as moved.
  now rewrite (proj1 (proj2 (subst_identity _))), (proj1 (subst_identity _)) in moved.
Qed.

(* No induction on typing is needed for monotonicity: it holds for raw terms. *)
Theorem judge_mono :
  (forall A : Ty K, True) /\
  (forall t w w' G, world_le w w' -> verdict_le (kernel_judge sig kit w G t) (kernel_judge sig kit' w' G t)) /\
  (forall G : Ctx K, True) /\
  (forall s w w' G, world_le w w' ->
    Forall2 verdict_le (kernel_judges sig kit w G s) (kernel_judges sig kit' w' G s)) /\
  (forall ix n w w' D, world_le w w' ->
    verdict_le (judge_item sig kit w D ix n) (judge_item sig kit' w' D ix n)).
Proof.
  assert (whole : forall t w w' G, world_le w w' -> verdict_le (own_marks sig kit w G t) (own_marks sig kit' w' G t) ->
    verdict_le (kernel_judge sig kit w G t) (kernel_judge sig kit' w' G t)).
  { intros t w w' G le own. rewrite !judge_unfolds.
    destruct (candidate sig kit G t) as [A|] eqn:typed; [|apply verdict_no_marks].
    rewrite (extended_candidate G t A typed).
    apply object_verdict_le; [reflexivity|now apply object_rule_mono|].
    apply join_le; [exact own|now apply further_mono]. }
  apply syntax_data_ind; try (intros; exact I).
  - intros i w w' G le. apply whole; [exact le|].
    split; [exact (granted_mono _ _ i inv (given_le _ _ _ _ le))|exact (granted_mono _ _ i ps_mark (given_le _ _ _ _ le))].
  - intros D _ B _ s sh w w' G le. apply whole; [exact le|]. cbn [own_marks].
    apply (coherence_grows w w' (fun t => t)).
    + now apply sh.
    + now rewrite map_id.
    + now apply objects_mono.
  - intros k w w' G le. apply whole; [exact le|apply verdict_le_refl].
  - intros k ix ih s sh w w' G le. apply whole; [exact le|]. cbn [own_marks].
    destruct (head one k ix) as [r|] eqn:found; [|apply verdict_no_marks].
    rewrite (extended_head k ix r found).
    split; [cbn [jinv]|apply le_same]. apply or_le; [apply le_same|]. unfold lifts_inv.
    unfold bool_implies. rewrite !andb_true_iff. intros [[lift [bound scope]] all].
    apply (proj2 (proj2 (proj2 (scope_test (room sig w))))) in scope. apply Nat.leb_le in bound as enough.
    assert (scope' : scoped_sub (room sig w') s).
    { pose proof (proj2 (moved_scope sig kit' w w' _ (instance_le _ _ _ _ le))) as moved. apply (lookups_scoped sig).
      intros i below. specialize (moved _ (scoped_lookup _ s i below scope)).
      now rewrite (proj1 (proj2 (subst_identity _))) in moved. }
    split; [split; [exact lift|]; split; [exact bound|now apply (scope_test (room sig w'))]|].
    rewrite forallb_forall in *. intros h present. specialize (all h present).
    destruct h as [| | | |E ks n A tags []]; try exact all.
    refine (proj1 (ih _ _ _ _ _) all). apply premise_world_le; [exact stable|..].
    + unfold argument_world, Worlds.room. cbn [values]. now rewrite compose_length.
    + apply argument_world_le; auto.
  - intros. constructor.
  - intros s sh t th w w' G le. cbn [kernel_judges]. apply Forall2_app; [now apply sh|].
    constructor; [now apply th|constructor].
  - intros. apply verdict_le_refl.
  - intros D _ gs rest ih n w w' E le. now apply ih.
  - intros A _ rest ih n w w' E le. now apply ih.
  - intros t th rest ih [|n] w w' E le; [now apply th|now apply ih].
  - intros s _ rest ih n w w' E le. now apply ih.
Qed.
End Growth.
