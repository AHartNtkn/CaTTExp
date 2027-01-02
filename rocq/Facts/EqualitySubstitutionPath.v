(* A path of substitutions is a sequence of instances of open point equalities. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import SubstitutionJudgment EqualityCongruenceTyping CompleteSubstitution EqualityPointElimination EqualityPointPairs ContractionReflexivity ContractionReflexivityTyping Presupposition TypedRenaming ResultTypeFormation
  ReflexivityTemplate RenamingInduction RenamingSyntax SignatureContextSubstitution SourceSubstitution SubstitutionInduction RenamingSound.
Import ListNotations.

Record equality_substitution_step := EqualitySubstitutionStep {
  step_orientation : bool;
  step_gap : nat;
  step_type : ty;
  step_fixed : tm;
  step_point : tm;
  step_witness : tm;
  step_open : nat -> tm
}.

Definition step_frame e Gamma :=
  eq_point_type (step_orientation e) (step_gap e) (step_type e) (step_fixed e) :: step_type e :: Gamma.
Definition step_begin e i :=
  sub (at_ (eq_point_data (step_gap e) (step_type e) (step_fixed e))) (step_open e i).
Definition step_end e i := sub (at_ [step_witness e;step_point e]) (step_open e i).

Definition equality_substitution_step_typed Sigma Theta Gamma e :=
  derivable Sigma (j_ty Gamma (step_type e)) /\
  derivable Sigma (j_tm Gamma (step_fixed e) (step_type e)) /\
  derivable Sigma (j_side (s_gap Eq (step_gap e) (step_type e))) /\
  derivable Sigma (j_tm Gamma (step_point e) (step_type e)) /\
  derivable Sigma (j_tm Gamma (step_witness e)
    (if step_orientation e then cell Eq (step_gap e) (step_type e) (step_fixed e) (step_point e)
     else cell Eq (step_gap e) (step_type e) (step_point e) (step_fixed e))) /\
  typed_substitution_action Sigma Theta (step_frame e Gamma) (step_open e).

Definition equality_substitution_step_transport e C c :=
  con (ordinary_motive (ePt (step_orientation e) (step_gap e) (step_type e) (step_fixed e)))
    (sub_ty (step_open e) C) c [step_witness e;step_point e].

Theorem equality_substitution_step_transport_typed Sigma Theta Gamma e C c :
  definitions_ok Sigma ->
  equality_substitution_step_typed Sigma Theta Gamma e ->
  derivable Sigma (j_ty Theta C) -> C <> star ->
  derivable Sigma (j_tm Gamma c (sub_ty (step_begin e) C)) ->
  derivable Sigma (j_tm Gamma (equality_substitution_step_transport e C c) (sub_ty (step_end e) C)).
Proof.
  intros checked (At & ut & gap & vt & pt & images) Ct cells center.
  pose proof (derivable_substitution_aligned Sigma checked _ Ct Theta (step_frame e Gamma)
    [] (step_open e) eq_refl images) as family.
  change (derivable Sigma (j_ty (step_frame e Gamma) (sub_ty (up_sub 0 (step_open e)) C))) in family.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (step_open e))) in family.
  assert (guard : derivable Sigma (j_side (s_cells (sub_ty (step_open e) C)))).
  { eapply derive; [apply r_side|constructor]. destruct C; [contradiction|discriminate|discriminate]. }
  unfold equality_substitution_step_transport,step_end in *.
  rewrite <- (sub_ty_comp C (step_open e) (at_ [step_witness e;step_point e]) (fun i => sub (at_ [step_witness e;step_point e]) (step_open e i))) by reflexivity.
  eapply equality_point_elimination_typed; try eassumption.
  unfold step_begin in center.
  rewrite (sub_ty_comp C (step_open e) (at_ (eq_point_data (step_gap e) (step_type e) (step_fixed e))) (fun i => sub (at_ (eq_point_data (step_gap e) (step_type e) (step_fixed e))) (step_open e i)))
    by reflexivity.
  exact center.
Qed.

Inductive equality_substitution_path_typed Sigma Theta Gamma :
  (nat -> tm) -> list equality_substitution_step -> (nat -> tm) -> Prop :=
| equality_substitution_stay f h :
    typed_substitution_action Sigma Theta Gamma f ->
    (forall i, f i = h i) ->
    equality_substitution_path_typed Sigma Theta Gamma f [] h
| equality_substitution_advance f e rest h :
    equality_substitution_step_typed Sigma Theta Gamma e ->
    (forall i, f i = step_begin e i) ->
    equality_substitution_path_typed Sigma Theta Gamma (step_end e) rest h ->
    equality_substitution_path_typed Sigma Theta Gamma f (e::rest) h.

Fixpoint equality_substitution_transport p C c :=
  match p with
  | [] => c
  | e::rest => equality_substitution_transport rest C (equality_substitution_step_transport e C c)
  end.

Theorem equality_substitution_transport_typed Sigma Theta Gamma f p h C c :
  definitions_ok Sigma -> equality_substitution_path_typed Sigma Theta Gamma f p h ->
  derivable Sigma (j_ty Theta C) -> C <> star ->
  derivable Sigma (j_tm Gamma c (sub_ty f C)) ->
  derivable Sigma (j_tm Gamma (equality_substitution_transport p C c) (sub_ty h C)).
Proof.
  intros checked path Ct cells. revert c.
  induction path as [f h images agrees|f e rest h step begins path IH]; intros c center.
  - now rewrite <- (sub_ty_ext C f h agrees).
  - cbn [equality_substitution_transport]. apply IH.
    eapply equality_substitution_step_transport_typed; try eassumption.
    now rewrite <- (sub_ty_ext C f (step_begin e) begins).
Qed.

Definition prepend_coordinate (x : tm) (f : nat -> tm) i :=
  match i with 0 => x | S k => f k end.

Local Lemma substitute_prepended_shift x f n C :
  sub_ty (prepend_coordinate x f) (wk_ty (S n) C) = sub_ty f (wk_ty n C).
Proof.
  rewrite <- (wk_ty_plus 1 n).
  unfold wk_ty at 1. rewrite ren_ty_as_sub.
  apply sub_ty_comp. reflexivity.
Qed.

Local Lemma prepend_coordinate_typed Sigma Theta Gamma x f C :
  typed_substitution_action Sigma Theta Gamma f ->
  derivable Sigma (j_ty Theta C) ->
  derivable Sigma (j_tm Gamma x (sub_ty f C)) ->
  typed_substitution_action Sigma (C::Theta) Gamma (prepend_coordinate x f).
Proof.
  intros (ctx & target & imgs) Ct xt.
  split; [now apply reflexivity_context_extend|]. split; [exact target|].
  intros [|i] B found.
  - cbn in found. injection found as <-.
    change (derivable Sigma (j_tm Gamma x (sub_ty (prepend_coordinate x f) (wk_ty 1 C)))).
    unfold wk_ty. rewrite ren_ty_as_sub.
    rewrite (sub_ty_comp C _ _ f); [exact xt|]. reflexivity.
  - change (nth_error Theta i = Some B) in found.
    change (derivable Sigma (j_tm Gamma (f i) (sub_ty (prepend_coordinate x f) (wk_ty (S (S i)) B)))).
    rewrite substitute_prepended_shift. now apply imgs.
Qed.

Local Lemma weaken_substitution_images Sigma Theta Gamma F f :
  definitions_ok Sigma ->
  typed_substitution_action Sigma Theta Gamma f ->
  derivable Sigma (j_ctx (F++Gamma)) ->
  typed_substitution_action Sigma Theta (F++Gamma) (fun i => wk (length F) (f i)).
Proof.
  intros checked (source & target & images) frame. split; [exact source|].
  split; [exact frame|]. intros i A found.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame (images i A found)) as raised.
  change (derivable Sigma (j_tm (F++Gamma) (wk (length F) (f i))
    (ren_ty (Nat.add (length F)) (sub_ty f (wk_ty (S i) A))))) in raised.
  rewrite (ren_ty_as_sub (Nat.add (length F)) (sub_ty f (wk_ty (S i) A))) in raised.
  rewrite (sub_ty_comp _ _ _ (fun j => wk (length F) (f j))) in raised.
  - exact raised.
  - intro j. symmetry. apply wk_as_sub.
Qed.

Definition coordinate_step left g f C x y h :=
  EqualitySubstitutionStep left g (sub_ty f C) x y h
    (prepend_coordinate (var 1) (fun i => wk 2 (f i))).

Local Lemma coordinate_step_begin left g f C x y h i :
  step_begin (coordinate_step left g f C x y h) i = prepend_coordinate x f i.
Proof.
  destruct i; [reflexivity|].
  unfold step_begin,coordinate_step. cbn [step_gap step_type step_fixed step_open prepend_coordinate].
  apply SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma coordinate_step_end left g f C x y h i :
  step_end (coordinate_step left g f C x y h) i = prepend_coordinate y f i.
Proof.
  destruct i; [reflexivity|].
  apply SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma coordinate_step_typed Sigma Theta Gamma (left : bool) g f C x y h :
  definitions_ok Sigma ->
  typed_substitution_action Sigma Theta Gamma f ->
  derivable Sigma (j_ty Theta C) ->
  derivable Sigma (j_side (s_gap Eq g (sub_ty f C))) ->
  derivable Sigma (j_tm Gamma x (sub_ty f C)) ->
  derivable Sigma (j_tm Gamma y (sub_ty f C)) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g (sub_ty f C) x y else cell Eq g (sub_ty f C) y x)) ->
  equality_substitution_step_typed Sigma (C::Theta) Gamma (coordinate_step left g f C x y h).
Proof.
  intros checked action Ct gap xt yt ht.
  set (A := sub_ty f C).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  pose proof (equality_point_argument_action Sigma Gamma left g A x y h checked At xt gap yt ht)
    as (frame & _ & _).
  unfold equality_substitution_step_typed,coordinate_step.
  cbn [step_type step_fixed step_gap step_point step_witness step_orientation step_open].
  split; [exact At|]. split; [exact xt|]. split; [exact gap|]. split; [exact yt|]. split; [exact ht|].
  change (derivable Sigma (j_ctx ([eq_point_type left g A x; A] ++ Gamma))) in frame.
  eapply prepend_coordinate_typed; [|exact Ct|].
  - exact (weaken_substitution_images Sigma Theta Gamma _ f checked action frame).
  - rewrite <- (sub_ty_comp C f (fun i => var (2+i)) (fun i => wk 2 (f i))) by
      (intro i; symmetry; apply wk_as_sub).
    rewrite <- ren_ty_as_sub.
    exact (variable_derivable Sigma ([eq_point_type left g A x; A] ++ Gamma) 1 A frame eq_refl).
Qed.

Local Definition lifted_step_open e C x :=
  equality_point_open_first (step_orientation e) (step_gap e) (step_type e) (step_fixed e)
    (sub_ty (step_open e) C) x.

Local Definition lifted_step_center e C x :=
  sub (at_ (eq_point_data (step_gap e) (step_type e) (step_fixed e))) (lifted_step_open e C x).

Local Definition lifted_step_beta e C x :=
  conb (ordinary_motive (ePt (step_orientation e) (step_gap e) (step_type e) (step_fixed e)))
    (sub_ty (step_open e) C) x.

Local Definition lifted_step e C x :=
  EqualitySubstitutionStep (step_orientation e) (step_gap e) (step_type e) (step_fixed e)
    (step_point e) (step_witness e) (prepend_coordinate (lifted_step_open e C x) (step_open e)).

Local Definition lifted_step_adjustment e g C x :=
  coordinate_step false g (step_begin e) C x (lifted_step_center e C x) (lifted_step_beta e C x).

Fixpoint equality_substitution_path_lift p g C x :=
  match p with
  | [] => []
  | e::rest => lifted_step_adjustment e g C x :: lifted_step e C x ::
      equality_substitution_path_lift rest g C (equality_substitution_step_transport e C x)
  end.

Local Lemma lifted_step_begins e C x i :
  step_begin (lifted_step e C x) i = prepend_coordinate (lifted_step_center e C x) (step_begin e) i.
Proof. now destruct i. Qed.

Local Lemma lifted_step_ends e C x i :
  step_end (lifted_step e C x) i =
  prepend_coordinate (equality_substitution_step_transport e C x) (step_end e) i.
Proof.
  destruct i; [|reflexivity].
  unfold step_end,lifted_step,equality_substitution_step_transport. cbn [step_open step_witness step_point prepend_coordinate].
  unfold lifted_step_open. apply EqualityPointPairs.equality_point_open_first_instance.
Qed.

Local Lemma action_compose Sigma Theta Delta Gamma f r :
  definitions_ok Sigma ->
  typed_substitution_action Sigma Theta Delta f ->
  typed_substitution_action Sigma Delta Gamma r ->
  typed_substitution_action Sigma Theta Gamma (fun i => sub r (f i)).
Proof.
  intros checked (source & mid & imgs) action.
  split; [exact source|]. split; [exact (Logic.proj1 (Logic.proj2 action))|].
  intros i A found.
  pose proof (derivable_substitution_aligned Sigma checked _ (imgs i A found) Delta Gamma
    [] r eq_refl action) as value.
  change (derivable Sigma (j_tm Gamma (sub (up_sub 0 r) (f i))
    (sub_ty (up_sub 0 r) (sub_ty f (wk_ty (S i) A))))) in value.
  rewrite (SourceSubstitution.sub_agree (f i) _ _ (SignatureContextSubstitution.up_sub_zero r)),
    (sub_ty_ext (sub_ty f (wk_ty (S i) A)) _ _ (SignatureContextSubstitution.up_sub_zero r)) in value.
  rewrite (sub_ty_comp _ _ _ (fun j => sub r (f j))) in value by reflexivity.
  exact value.
Qed.

Local Lemma step_begin_typed Sigma Theta Gamma e :
  definitions_ok Sigma -> equality_substitution_step_typed Sigma Theta Gamma e ->
  typed_substitution_action Sigma Theta Gamma (step_begin e).
Proof.
  intros checked (At & ut & gap & _ & _ & images).
  set (r := refl (inverse_hom (step_gap e) (step_type e)) (step_fixed e)).
  assert (rt : derivable Sigma (j_tm Gamma r
    (if step_orientation e then cell Eq (step_gap e) (step_type e) (step_fixed e) (step_fixed e)
     else cell Eq (step_gap e) (step_type e) (step_fixed e) (step_fixed e)))).
  { destruct (step_orientation e); apply (refl_at_typed Sigma Gamma (step_gap e) (step_type e) (step_fixed e) (step_fixed e)); apply reflexivity_cell_formation;
      try assumption; now apply derivable_side_holds in gap. }
  unfold step_begin,eq_point_data. fold r.
  eapply action_compose; [exact checked|exact images|].
  now apply equality_point_argument_action.
Qed.

Local Lemma path_change_start Sigma Theta Gamma f f' p h :
  equality_substitution_path_typed Sigma Theta Gamma f p h ->
  (forall i, f' i = f i) -> equality_substitution_path_typed Sigma Theta Gamma f' p h.
Proof.
  intros path agrees. destruct path as [f h images same|f e rest h step begins path].
  - apply equality_substitution_stay.
    + apply (typed_substitution_action_ext _ _ _ f); [intro i; symmetry; apply agrees|exact images].
    + intro i. now rewrite agrees,same.
  - apply equality_substitution_advance; try assumption. intro i. now rewrite agrees,begins.
Qed.

Theorem equality_substitution_path_lift_typed Sigma Theta Gamma f p h g C x :
  definitions_ok Sigma -> equality_substitution_path_typed Sigma Theta Gamma f p h ->
  derivable Sigma (j_ty Theta C) -> C <> star ->
  (forall r, typed_substitution_action Sigma Theta Gamma r ->
    derivable Sigma (j_side (s_gap Eq g (sub_ty r C))) /\
    forall v w, eqT (sub_ty r C) v w = cell Eq g (sub_ty r C) v w) ->
  derivable Sigma (j_tm Gamma x (sub_ty f C)) ->
  equality_substitution_path_typed Sigma (C::Theta) Gamma (prepend_coordinate x f)
    (equality_substitution_path_lift p g C x)
    (prepend_coordinate (equality_substitution_transport p C x) h).
Proof.
  intros checked path Ct cells kinds. revert x.
  induction path as [f h images agrees|f e rest h step begins path IH]; intros x xt.
  - cbn [equality_substitution_path_lift equality_substitution_transport].
    apply equality_substitution_stay.
    + now apply prepend_coordinate_typed.
    + intros [|i]; [reflexivity|apply agrees].
  - pose proof (step_begin_typed Sigma Theta Gamma e checked step) as at_center.
    assert (center : derivable Sigma (j_tm Gamma x (sub_ty (step_begin e) C)))
      by now rewrite <- (sub_ty_ext C f (step_begin e) begins).
    pose proof (equality_substitution_step_transport_typed Sigma Theta Gamma e C x
      checked step Ct cells center) as moved.
    destruct step as (At & ut & gap & vt & ht & args).
    set (M := sub_ty (step_open e) C).
    pose proof (derivable_substitution_aligned Sigma checked _ Ct Theta (step_frame e Gamma)
      [] (step_open e) eq_refl args) as family.
    change (derivable Sigma (j_ty (step_frame e Gamma) (sub_ty (up_sub 0 (step_open e)) C))) in family.
    rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero (step_open e))) in family.
    fold M in family.
    assert (guard : derivable Sigma (j_side (s_cells M))).
    { eapply derive; [apply r_side|constructor]. unfold M. destruct C; [contradiction|discriminate|discriminate]. }
    assert (center0 : derivable Sigma (j_tm Gamma x (M[^ eq_point_data (step_gap e) (step_type e) (step_fixed e)]))).
    { unfold M. rewrite (sub_ty_comp _ _ _ (step_begin e)) by reflexivity. exact center. }
    pose proof (EqualityPointPairs.equality_point_open_first_typed (step_orientation e) (step_gap e)
      (step_type e) (step_fixed e) M x Sigma Gamma checked At ut gap family guard center0) as open_x.
    pose proof (equality_point_elimination_beta_typed Sigma Gamma (step_orientation e) (step_gap e)
      (step_type e) (step_fixed e) M x At ut gap family guard center0) as beta.
    fold (lifted_step_beta e C x) in beta.
    unfold eq_point_data in beta.
    rewrite <- (EqualityPointPairs.equality_point_open_first_instance (step_orientation e) (step_gap e)
      (step_type e) (step_fixed e) M x (step_fixed e)
      (refl (inverse_hom (step_gap e) (step_type e)) (step_fixed e))) in beta.
    fold (lifted_step_center e C x) in beta.
    unfold M in beta. rewrite (sub_ty_comp _ _ _ (step_begin e)) in beta by reflexivity.
    destruct (kinds _ at_center) as [cgap eq_shape].
    rewrite eq_shape in beta.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta)) as beta_type.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ beta_type) as [center_term _].
    cbn [equality_substitution_path_lift equality_substitution_transport].
    eapply equality_substitution_advance.
    + apply coordinate_step_typed; eassumption.
    + intros [|i]; [reflexivity|].
      unfold lifted_step_adjustment. rewrite coordinate_step_begin. apply begins.
    + eapply equality_substitution_advance.
      * unfold equality_substitution_step_typed,lifted_step.
        cbn [step_orientation step_gap step_type step_fixed step_point step_witness step_open].
        repeat (split; [assumption|]).
        now apply prepend_coordinate_typed.
      * intro i. unfold lifted_step_adjustment. now rewrite coordinate_step_end,lifted_step_begins.
      * apply (path_change_start _ _ _ (prepend_coordinate (equality_substitution_step_transport e C x) (step_end e))).
        -- exact (IH _ moved).
        -- apply lifted_step_ends.
Qed.

Local Lemma equality_substitution_path_append Sigma Theta Gamma f p h q j :
  equality_substitution_path_typed Sigma Theta Gamma f p h ->
  equality_substitution_path_typed Sigma Theta Gamma h q j ->
  equality_substitution_path_typed Sigma Theta Gamma f (p++q) j.
Proof.
  intro first. induction first as [f h images agrees|f e rest h step begins path IH]; intro last.
  - exact (path_change_start _ _ _ h f _ _ last agrees).
  - cbn [app]. apply equality_substitution_advance; try assumption. now apply IH.
Qed.

Definition equality_substitution_path_extend left p g C f x y beta :=
  equality_substitution_path_lift p g C x ++
  [coordinate_step left g f C (equality_substitution_transport p C x) y beta].

Theorem equality_substitution_path_extend_typed Sigma Theta Gamma (left : bool) f p h g C x y beta :
  definitions_ok Sigma -> equality_substitution_path_typed Sigma Theta Gamma f p h ->
  typed_substitution_action Sigma Theta Gamma h ->
  derivable Sigma (j_ty Theta C) -> C <> star ->
  (forall r, typed_substitution_action Sigma Theta Gamma r ->
    derivable Sigma (j_side (s_gap Eq g (sub_ty r C))) /\
    forall v w, eqT (sub_ty r C) v w = cell Eq g (sub_ty r C) v w) ->
  derivable Sigma (j_tm Gamma x (sub_ty f C)) ->
  derivable Sigma (j_tm Gamma y (sub_ty h C)) ->
  derivable Sigma (j_tm Gamma beta
    (if left then cell Eq g (sub_ty h C) (equality_substitution_transport p C x) y
     else cell Eq g (sub_ty h C) y (equality_substitution_transport p C x))) ->
  equality_substitution_path_typed Sigma (C::Theta) Gamma (prepend_coordinate x f)
    (equality_substitution_path_extend left p g C h x y beta) (prepend_coordinate y h).
Proof.
  intros checked path end_action Ct cells kinds xt yt bt.
  unfold equality_substitution_path_extend. eapply equality_substitution_path_append.
  - eapply equality_substitution_path_lift_typed; eassumption.
  - eapply equality_substitution_advance.
    + apply coordinate_step_typed; try eassumption.
      * exact (Logic.proj1 (kinds _ end_action)).
      * eapply equality_substitution_transport_typed; eassumption.
    + intro i. symmetry. apply coordinate_step_begin.
    + apply (path_change_start _ _ _ (prepend_coordinate y h)).
      * apply equality_substitution_stay; [now apply prepend_coordinate_typed|reflexivity].
      * apply coordinate_step_end.
Qed.

Definition equality_path_constant T X p :=
  Forall (fun e => sub_ty (step_open e) T = wk_ty 2 X) p.

Local Lemma equality_constant_step_begin T X e :
  sub_ty (step_open e) T = wk_ty 2 X -> sub_ty (step_begin e) T = X.
Proof.
  intro shape.
  rewrite <- (sub_ty_comp T (step_open e) (at_ (eq_point_data (step_gap e) (step_type e) (step_fixed e))) (step_begin e))
    by reflexivity.
  rewrite shape. apply EqualityCongruenceTyping.cancel_type_weakening.
Qed.

Local Lemma equality_constant_step_end T X e :
  sub_ty (step_open e) T = wk_ty 2 X -> sub_ty (step_end e) T = X.
Proof.
  intro shape.
  rewrite <- (sub_ty_comp T (step_open e) (at_ [step_witness e;step_point e]) (step_end e)) by reflexivity.
  rewrite shape. apply EqualityCongruenceTyping.cancel_type_weakening.
Qed.

Definition fixed_coordinate_step e x :=
  EqualitySubstitutionStep (step_orientation e) (step_gap e) (step_type e) (step_fixed e)
    (step_point e) (step_witness e) (prepend_coordinate (wk 2 x) (step_open e)).

Local Lemma fixed_coordinate_step_begin e x i :
  step_begin (fixed_coordinate_step e x) i = prepend_coordinate x (step_begin e) i.
Proof. destruct i; [apply SourceSubstitution.subst_args_cancel_wk|reflexivity]. Qed.

Local Lemma fixed_coordinate_step_end e x i :
  step_end (fixed_coordinate_step e x) i = prepend_coordinate x (step_end e) i.
Proof. destruct i; [apply SourceSubstitution.subst_args_cancel_wk|reflexivity]. Qed.

Local Lemma fixed_coordinate_step_typed Sigma Theta Gamma e T X x :
  definitions_ok Sigma -> equality_substitution_step_typed Sigma Theta Gamma e ->
  derivable Sigma (j_ty Theta T) -> derivable Sigma (j_tm Gamma x X) ->
  sub_ty (step_open e) T = wk_ty 2 X ->
  equality_substitution_step_typed Sigma (T::Theta) Gamma (fixed_coordinate_step e x).
Proof.
  intros checked (At & ut & gap & vt & ht & args) Tt xt shape.
  unfold equality_substitution_step_typed,fixed_coordinate_step.
  cbn [step_type step_gap step_fixed step_point step_witness step_orientation step_open].
  repeat (split; [assumption|]). apply prepend_coordinate_typed; try assumption.
  rewrite shape.
  pose proof (Logic.proj1 (Logic.proj2 args)) as frame.
  exact (weaken_typed_term_aligned Sigma Gamma [eq_point_type (step_orientation e) (step_gap e)
    (step_type e) (step_fixed e); step_type e] x X checked frame xt).
Qed.

Theorem equality_path_fixed_coordinate_typed Sigma Theta Gamma f p h T X x :
  definitions_ok Sigma -> equality_substitution_path_typed Sigma Theta Gamma f p h ->
  derivable Sigma (j_ty Theta T) -> derivable Sigma (j_tm Gamma x X) ->
  sub_ty f T = X -> equality_path_constant T X p ->
  equality_substitution_path_typed Sigma (T::Theta) Gamma (prepend_coordinate x f)
    (map (fun e => fixed_coordinate_step e x) p) (prepend_coordinate x h).
Proof.
  intros checked path Tt xt start constant.
  induction path as [f h args same|f e rest h step begin_iso path IH].
  - apply equality_substitution_stay.
    + apply prepend_coordinate_typed; try assumption. now rewrite start.
    + intros [|i]; [reflexivity|apply same].
  - inversion constant as [|? ? face rest_fixed]; subst.
    cbn [map]. eapply equality_substitution_advance.
    + eapply fixed_coordinate_step_typed; eassumption.
    + intros [|i]; rewrite fixed_coordinate_step_begin; [reflexivity|apply begin_iso].
    + eapply path_change_start.
      * apply IH; [now apply equality_constant_step_end|exact rest_fixed].
      * apply fixed_coordinate_step_end.
Qed.

Local Lemma composed_weak_type T f n :
  wk_ty n (sub_ty f T) = sub_ty (fun i => wk n (f i)) T.
Proof.
  unfold wk_ty at 1. rewrite ren_ty_as_sub. apply sub_ty_comp.
  intro i. symmetry. apply wk_as_sub.
Qed.

Lemma fixed_coordinate_keeps_type p T X x :
  equality_path_constant T X p ->
  equality_path_constant (wk_ty 1 T) X (map (fun e => fixed_coordinate_step e x) p).
Proof.
  intro fixed. apply Forall_map, Forall_forall. intros e member.
  unfold fixed_coordinate_step. cbn [step_open].
  change (sub_ty (prepend_coordinate (wk 2 x) (step_open e)) (wk_ty (S 0) T) = wk_ty 2 X).
  rewrite substitute_prepended_shift.
  unfold wk_ty at 1. rewrite ren_ty_as_sub.
  rewrite (sub_ty_comp T _ _ (step_open e)) by reflexivity.
  now apply Forall_forall with (x := e) in fixed.
Qed.

Lemma lifted_coordinate_keeps_type p g C x T X :
  equality_path_constant T X p ->
  equality_path_constant (wk_ty 1 T) X (equality_substitution_path_lift p g C x).
Proof.
  intro fixed. revert x.
  induction fixed as [|e rest shape tail IH]; intro x; cbn [equality_substitution_path_lift].
  - constructor.
  - constructor; [|constructor; [|now apply IH]].
    + unfold lifted_step_adjustment,coordinate_step. cbn [step_open].
      change (sub_ty (prepend_coordinate (var 1) (fun i => wk 2 (step_begin e i))) (wk_ty (S 0) T) = wk_ty 2 X).
      rewrite substitute_prepended_shift.
      unfold wk_ty at 1. rewrite ren_ty_as_sub.
      rewrite (sub_ty_comp T _ _ (fun i => wk 2 (step_begin e i))) by reflexivity.
      rewrite <- composed_weak_type. now rewrite (equality_constant_step_begin T X e shape).
    + unfold lifted_step. cbn [step_open].
      change (sub_ty (prepend_coordinate (lifted_step_open e C x) (step_open e)) (wk_ty (S 0) T) = wk_ty 2 X).
      rewrite substitute_prepended_shift.
      unfold wk_ty at 1. rewrite ren_ty_as_sub.
      rewrite (sub_ty_comp T _ _ (step_open e)) by reflexivity. exact shape.
Qed.

Lemma changed_coordinate_keeps_type left p g C h x y beta T X :
  equality_path_constant T X p -> sub_ty h T = X ->
  equality_path_constant (wk_ty 1 T) X (equality_substitution_path_extend left p g C h x y beta).
Proof.
  intros fixed finish. unfold equality_substitution_path_extend.
  apply Forall_app. split; [now apply lifted_coordinate_keeps_type|].
  constructor; [|constructor].
  unfold coordinate_step. cbn [step_open].
  change (sub_ty (prepend_coordinate (var 1) (fun i => wk 2 (h i))) (wk_ty (S 0) T) = wk_ty 2 X).
  rewrite substitute_prepended_shift.
  unfold wk_ty at 1. rewrite ren_ty_as_sub.
  rewrite (sub_ty_comp T _ _ (fun i => wk 2 (h i))) by reflexivity.
  now rewrite <- composed_weak_type, finish.
Qed.

Lemma path_change_end Sigma Theta Gamma f p h h' :
  equality_substitution_path_typed Sigma Theta Gamma f p h ->
  (forall i, h i = h' i) -> equality_substitution_path_typed Sigma Theta Gamma f p h' .
Proof.
  intros path ext. induction path as [f h images same|f e rest h step begins path IH].
  - apply equality_substitution_stay; [exact images|]. intro i. now rewrite same,ext.
  - apply equality_substitution_advance; [exact step|exact begins|now apply IH].
Qed.

Lemma equality_substitution_path_end_typed Sigma Theta Gamma f p h :
  equality_substitution_path_typed Sigma Theta Gamma f p h ->
  typed_substitution_action Sigma Theta Gamma h.
Proof.
  intro path. induction path as [f h images agrees|f e rest h step begins path IH]; [|exact IH].
  now apply (typed_substitution_action_ext _ _ _ f).
Qed.

Lemma relative_argument_action Sigma Gamma F terms :
  derivable Sigma (j_ctx (F++Gamma)) -> derivable Sigma (j_args Gamma terms F) ->
  typed_substitution_action Sigma (F++Gamma) Gamma (at_ terms).
Proof.
  revert terms. induction F as [|A F IH]; intros ts frame typed.
  - pose proof (arguments_length _ _ _ _ typed) as width.
    destruct ts; [|discriminate]. cbn [app] in frame |- *.
    assert (point : forall i, at_ [] i = var i).
    { intro i. unfold at_. rewrite nth_overflow by (cbn [length]; lia).
      now rewrite Nat.sub_0_r. }
    split; [exact frame|]. split; [exact frame|].
    intros i C found. rewrite point, (sub_ty_ext _ _ _ point).
    rewrite sub_ty_identity by (intro n; reflexivity). now apply variable_derivable.
  - pose proof (arguments_length _ _ _ _ typed) as width.
    destruct ts as [|x ts]; [discriminate|].
    apply arguments_ext_iff in typed as [tail xt].
    assert (Ct : derivable Sigma (j_ty (F++Gamma) A)) by exact (TypedRenaming.context_head _ _ _ frame).
    pose proof (IH ts (context_suffix Sigma [A] _ frame) tail) as action.
    apply (typed_substitution_action_ext _ _ _ (prepend_coordinate x (at_ ts))).
    + now destruct i.
    + exact (prepend_coordinate_typed _ _ _ _ _ _ action Ct xt).
Qed.
