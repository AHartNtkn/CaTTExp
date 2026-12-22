From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import TypingWith CheckWith PastingCheck Subst GraySupport GrayMarks.
Import ListNotations.

Record operation_interface (K : Type) := {
  operation_arity : Ctx K;
  operation_parameters : marks;
  operation_result : Ty K;
  operation_verdict : verdict;
  operation_result_scoped : scoped_ty (len operation_arity) operation_result;
  operation_arity_scoped : forall i A,
    lookup operation_arity i = Some A -> scoped_ty i A
}.
Arguments operation_arity {K} _.
Arguments operation_parameters {K} _.
Arguments operation_result {K} _.
Arguments operation_verdict {K} _.
Arguments operation_result_scoped {K} _.
Arguments operation_arity_scoped {K} _ _ _ _.

Section Kernel.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (heads : K -> option (operation_interface K)).
Context (coherence_allowed : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (operation_allowed : Ctx K -> Ty K -> Tm K -> Tm K -> bool).

Definition marked_side D A t u :=
  coherence_allowed D A t u || operation_allowed D A t u.

Definition add_object_verdict ms (A : Ty K) declared :=
  let i := jinv declared || obj_rule sig ms (Some A) in
  {| jinv := i;
     jps := jps declared || (i && dim_at_least_two sig (Some A)) |}.

Definition marked_coherence ms D B (judgments : list verdict) (s : Sub K) :=
  match B with
  | star => no_marks
  | arr A t u =>
      let ty := Some (subst_ty B s) in
      let top := top_chain (homs D) in
      let fs := factors sig ms (cells D) judgments (sub_terms sig s) (tl (objects D)) in
      let op := operation_allowed D A t u in
      let i := coherence_allowed D A t u ||
               ((op && forallb (fun g => gray_inv (fs g)) top) || obj_rule sig ms ty) in
      let p := dim_at_least_two sig ty && ((op && forallb (fun g => gray_ps (fs g)) top) || i) in
      {| jinv := i; jps := p |}
  end.

Fixpoint marked_judge ms (G : Ctx K) (t : Tm K) : verdict :=
  match t with
  | var x => judge sig ms G (var x)
  | cst k => judge sig ms G (cst k)
  | coh D B s => marked_coherence ms D B (marked_judge_sub ms G s) s
  | operation name _ _ B s =>
      let declared := match heads name with Some entry => operation_verdict entry | None => no_marks end in
      add_object_verdict ms (subst_ty B s) declared
  end
with marked_judge_sub ms G s :=
  match s with
  | sub_empty => []
  | sub_extend r t => marked_judge_sub ms G r ++ [marked_judge ms G t]
  end.

Definition satisfies_mark ms G t tag : bool :=
  match tag with
  | inv => jinv (marked_judge ms G t)
  | ps_mark => jps (marked_judge ms G t)
  | grpd h => obj_grpd sig ms h t
  | trunc n => obj_grpd sig ms (Nat.max 1 (n - 1)) t
  end.

Definition satisfies_parameters ms G s ns :=
  forallb (fun '(i, tag) =>
    Nat.ltb i (sub_len K s) && satisfies_mark ms G (sub_lookup K s i) tag) ns.

Inductive marked_ctx (ms : marks) : Ctx K -> Type :=
| marked_empty : marked_ctx ms empty
| marked_extend : forall G A, marked_ctx ms G -> marked_ty ms G A -> marked_ctx ms (extend G A)
with marked_ty (ms : marks) : Ctx K -> Ty K -> Type :=
| marked_star : forall G, marked_ctx ms G -> marked_ty ms G star
| marked_arr : forall G A t u, marked_tm ms G t A -> marked_tm ms G u A ->
    marked_ty ms G (arr A t u)
with marked_tm (ms : marks) : Ctx K -> Tm K -> Ty K -> Type :=
| marked_var : forall G i A, marked_ctx ms G -> lookup G i = Some A -> marked_tm ms G (var i) A
| marked_cst : forall G k, marked_ctx ms G -> valid sig k -> marked_tm ms G (cst k) (const_ty sig k)
| marked_coh : forall G D A t u s,
    pasting D -> marked_ctx [] D -> marked_ty [] D (arr A t u) ->
    marked_side D A t u = true -> marked_sub ms G s D [] ->
    marked_tm ms G (coh D (arr A t u) s) (subst_ty (arr A t u) s)
| marked_operation : forall G name head s,
    heads name = Some head ->
    marked_sub ms G s (operation_arity head) (operation_parameters head) ->
    marked_tm ms G
      (operation name (operation_arity head) (operation_parameters head) (operation_result head) s)
      (subst_ty (operation_result head) s)
with marked_sub (ms : marks) : Ctx K -> Sub K -> Ctx K -> marks -> Type :=
| marked_nil : forall G ns, marked_ctx ms G ->
    satisfies_parameters ms G sub_empty ns = true -> marked_sub ms G sub_empty empty ns
| marked_cons : forall G s D t A ns,
    marked_sub ms G s D [] -> marked_tm ms G t (subst_ty A s) ->
    satisfies_parameters ms G (sub_extend s t) ns = true ->
    marked_sub ms G (sub_extend s t) (extend D A) ns.

Definition marked_has ms G t A tag :=
  (marked_tm ms G t A * (satisfies_mark ms G t tag = true))%type.

Definition interface_matches D ns A (head : operation_interface K) :=
  eqb_ctx K (eqb_const sig) D (operation_arity head) &&
  (marks_eqb ns (operation_parameters head) &&
   eqb_ty K (eqb_const sig) A (operation_result head)).

Lemma interface_matches_sound D ns A head :
  interface_matches D ns A head = true ->
  D = operation_arity head /\ ns = operation_parameters head /\ A = operation_result head.
Proof.
  unfold interface_matches. rewrite !andb_true_iff.
  intros [arity [annotations result]].
  destruct (syntax_eqb_sound K (eqb_const sig) (eqb_const_sound sig)) as [types [_ [contexts _]]].
  split; [now apply contexts|]. split; [now apply marks_eqb_sound|now apply types].
Qed.

Fixpoint check_marked_ctx ms (G : Ctx K) : bool :=
  match G with
  | empty => true
  | extend G A => check_marked_ctx ms G && check_marked_ty ms G A
  end
with check_marked_ty ms G A {struct A} : bool :=
  match A with
  | star => true
  | arr B t u => type_matches sig (infer_marked_tm ms G t) B &&
                 type_matches sig (infer_marked_tm ms G u) B
  end
with infer_marked_tm ms G t {struct t} : option (Ty K) :=
  match t with
  | var i => lookup G i
  | cst k => match valid_dec sig k with Some _ => Some (const_ty sig k) | None => None end
  | coh D B s =>
      if check_marked_ctx [] D && check_marked_ty [] D B &&
         check_marked_sub ms G s D []
      then match B with
           | arr A t u =>
               if check_pasting (eqb_const sig) D && marked_side D A t u
               then Some (subst_ty B s) else None
           | star => None
           end
      else None
  | operation name D ns A s =>
      match heads name with
      | Some head =>
          if interface_matches D ns A head && check_marked_sub ms G s D ns
          then Some (subst_ty A s) else None
      | None => None
      end
  end
with check_marked_sub ms G s D ns {struct s} : bool :=
  match s, D with
  | sub_empty, empty => satisfies_parameters ms G sub_empty ns
  | sub_extend r t, extend D A =>
      check_marked_sub ms G r D [] && type_matches sig (infer_marked_tm ms G t) (subst_ty A r) &&
      satisfies_parameters ms G (sub_extend r t) ns
  | _, _ => false
  end.

Definition infer_marked ms G t :=
  if check_marked_ctx ms G then infer_marked_tm ms G t else None.

Fixpoint check_marked_ctx_sound ms G (checked : check_marked_ctx ms G = true) {struct G} :
  marked_ctx ms G
with check_marked_ty_sound ms G A (ambient : marked_ctx ms G)
    (checked : check_marked_ty ms G A = true) {struct A} : marked_ty ms G A
with infer_marked_tm_sound ms G t A (ambient : marked_ctx ms G)
    (checked : infer_marked_tm ms G t = Some A) {struct t} : marked_tm ms G t A
with check_marked_sub_sound ms G s D ns (ambient : marked_ctx ms G)
    (checked : check_marked_sub ms G s D ns = true) {struct s} : marked_sub ms G s D ns.
Proof.
  - destruct G as [|G A]; [constructor|].
    cbn [check_marked_ctx] in checked. apply andb_true_iff in checked as [prefix ty].
    pose proof (check_marked_ctx_sound ms G prefix) as w.
    exact (marked_extend ms G A w (check_marked_ty_sound ms G A w ty)).
  - destruct A as [|A t u]; [now constructor|].
    cbn [check_marked_ty] in checked. apply andb_true_iff in checked as [source target].
    apply type_matches_sound in source, target.
    exact (marked_arr ms G A t u (infer_marked_tm_sound ms G t A ambient source)
      (infer_marked_tm_sound ms G u A ambient target)).
  - destruct t as [i|D B s|k|name D ns B s]; cbn [infer_marked_tm] in checked.
    + now constructor.
    + destruct (check_marked_ctx [] D && check_marked_ty [] D B &&
                check_marked_sub ms G s D []) eqn:tests; [|discriminate].
      rewrite !andb_true_iff in tests. destruct tests as [[ctx ty] args].
      pose proof (check_marked_ctx_sound [] D ctx) as w.
      pose proof (check_marked_ty_sound [] D B w ty) as type_B.
      destruct B as [|B t u]; [discriminate|].
      destruct (check_pasting (eqb_const sig) D && marked_side D B t u) eqn:tests;
        [|discriminate].
      apply andb_true_iff in tests as [ps side].
      injection checked as <-.
      exact (marked_coh ms G D B t u s (check_pasting_sound _ (eqb_const_sound sig) D ps)
        w type_B side (check_marked_sub_sound ms G s D [] ambient args)).
    + destruct (valid_dec sig k) as [evidence|]; [|discriminate].
      injection checked as <-. now constructor.
    + destruct (heads name) as [head|] eqn:found; [|discriminate].
      destruct (interface_matches D ns B head && check_marked_sub ms G s D ns) eqn:tests;
        [|discriminate].
      apply andb_true_iff in tests as [matched args].
      pose proof (check_marked_sub_sound ms G s D ns ambient args) as sub.
      apply interface_matches_sound in matched as [-> [-> ->]].
      injection checked as <-. exact (marked_operation ms G name head s found sub).
  - destruct s as [|s t], D as [|D A]; try discriminate; [now constructor|].
    cbn [check_marked_sub] in checked. rewrite !andb_true_iff in checked.
    destruct checked as [[prefix term] annotations]. apply type_matches_sound in term.
    exact (marked_cons ms G s D t A ns (check_marked_sub_sound ms G s D [] ambient prefix)
      (infer_marked_tm_sound ms G t _ ambient term) annotations).
Qed.

Theorem infer_marked_sound ms G t A :
  infer_marked ms G t = Some A -> marked_tm ms G t A.
Proof.
  unfold infer_marked. destruct (check_marked_ctx ms G) eqn:ctx; [|discriminate].
  exact (infer_marked_tm_sound ms G t A (check_marked_ctx_sound ms G ctx)).
Qed.

Fixpoint marked_sub_ambient ms G s D ns (d : marked_sub ms G s D ns) : marked_ctx ms G :=
  match d in marked_sub _ H _ _ _ return marked_ctx ms H with
  | marked_nil _ _ _ w _ => w
  | marked_cons _ _ _ _ _ _ _ prefix _ _ => marked_sub_ambient _ _ _ _ _ prefix
  end.

Lemma marked_tm_ambient ms G t A : marked_tm ms G t A -> marked_ctx ms G.
Proof. intros t_ok. destruct t_ok; eauto using marked_sub_ambient. Qed.

Lemma marked_sub_parameters ms G s D ns :
  marked_sub ms G s D ns -> satisfies_parameters ms G s ns = true.
Proof. intros typed. now destruct typed. Qed.

Lemma marked_tm_candidate ms G t A :
  marked_tm ms G t A -> candidate_type sig G t = Some A.
Proof. intros typed. now destruct typed. Qed.

Section Complete.
Hypothesis name_refl : forall name, eqb_const sig name name = true.
Hypothesis constant_complete : forall name, valid sig name ->
  exists proof, valid_dec sig name = Some proof.

Lemma interface_refl head :
  interface_matches (operation_arity head) (operation_parameters head) (operation_result head) head = true.
Proof.
  unfold interface_matches. destruct (syntax_eqb_refl sig name_refl) as [types [_ [contexts _]]].
  now rewrite types, contexts, marks_eqb_refl.
Qed.

Fixpoint check_marked_ctx_complete ms G (d : marked_ctx ms G) {struct d} :
  check_marked_ctx ms G = true
with check_marked_ty_complete ms G A (d : marked_ty ms G A) {struct d} :
  check_marked_ty ms G A = true
with infer_marked_tm_complete ms G t A (d : marked_tm ms G t A) {struct d} :
  infer_marked_tm ms G t = Some A
with check_marked_sub_complete ms G s D ns (d : marked_sub ms G s D ns) {struct d} :
  check_marked_sub ms G s D ns = true.
Proof.
  - destruct d as [|G A w a]; [reflexivity|].
    cbn [check_marked_ctx]. rewrite (check_marked_ctx_complete ms G w).
    exact (check_marked_ty_complete ms G A a).
  - destruct d as [G w|G A t u left right]; [reflexivity|].
    cbn [check_marked_ty].
    rewrite (infer_marked_tm_complete ms G t A left), (infer_marked_tm_complete ms G u A right).
    now rewrite !type_matches_refl by exact name_refl.
  - destruct d as [G i A w found|G name w permit|G D A t u r p w a side args|G name head r found args].
    + exact found.
    + cbn [infer_marked_tm]. destruct (constant_complete name permit) as [proof found]. now rewrite found.
    + cbn [infer_marked_tm]. rewrite (check_marked_ctx_complete [] D w),
        (check_marked_ty_complete [] D _ a), (check_marked_sub_complete ms G r D [] args).
      now rewrite (check_pasting_complete (eqb_const sig) D p), side.
    + cbn [infer_marked_tm]. now rewrite found, interface_refl,
        (check_marked_sub_complete ms G r (operation_arity head) (operation_parameters head) args).
  - destruct d as [G ns w marks_ok|G r D t A ns prefix term marks_ok]; [exact marks_ok|].
    cbn [check_marked_sub].
    rewrite (check_marked_sub_complete ms G r D [] prefix),
      (infer_marked_tm_complete ms G t _ term), marks_ok.
    now rewrite type_matches_refl by exact name_refl.
Qed.

Theorem infer_marked_complete ms G t A :
  marked_tm ms G t A -> infer_marked ms G t = Some A.
Proof.
  intros typed. unfold infer_marked.
  rewrite (check_marked_ctx_complete ms G (marked_tm_ambient ms G t A typed)).
  exact (infer_marked_tm_complete ms G t A typed).
Qed.

End Complete.

End Kernel.
