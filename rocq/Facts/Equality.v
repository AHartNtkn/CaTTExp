(* Correctness of the executable equality tests on raw kernel syntax. *)
From CaTTExp.Kernel Require Import Equal.
From CaTTExp.Facts Require Import Substitution.

Local Lemma leqb_eq_all {A : Type} (e : A -> A -> bool) xs :
  list_all A (fun x => forall y, e x y = true <-> x = y) xs ->
  forall ys, leqb e xs ys = true <-> xs = ys.
Proof.
  intros all. induction all as [|x ix xs all ih]; intros [|y ys]; cbn [leqb];
    try solve [split; discriminate | split; reflexivity].
  rewrite andb_true_iff, ix, ih. split.
  - intros [-> ->]. reflexivity.
  - now injection 1.
Qed.

Lemma leqb_eq {A : Type} (e : A -> A -> bool) :
  (forall x y, e x y = true <-> x = y) ->
  forall xs ys, leqb e xs ys = true <-> xs = ys.
Proof.
  intros correct xs. apply leqb_eq_all. induction xs as [|x xs ih].
  - constructor.
  - constructor; [apply correct | exact ih].
Qed.

Lemma oeqb_eq {A : Type} (e : A -> A -> bool) :
  (forall x y, e x y = true <-> x = y) ->
  forall x y, oeqb e x y = true <-> x = y.
Proof.
  intros correct [x|] [y|]; cbn [oeqb];
    try solve [split; discriminate | split; reflexivity].
  rewrite correct. split; congruence.
Qed.

Lemma eqk_eq k l : eqk k l = true <-> k = l.
Proof. destruct k, l; cbn [eqk]; split; congruence. Qed.

Local Lemma dir_beq_eq d d' : dir_beq d d' = true <-> d = d'.
Proof. exact (conj (internal_dir_dec_bl d d') (internal_dir_dec_lb d d')). Qed.
Local Lemma sign_beq_eq v v' : sign_beq v v' = true <-> v = v'.
Proof. exact (conj (internal_sign_dec_bl v v') (internal_sign_dec_lb v v')). Qed.
Local Lemma side_beq_eq s s' : side_beq s s' = true <-> s = s'.
Proof. exact (conj (internal_side_dec_bl s s') (internal_side_dec_lb s s')). Qed.

Local Lemma peqb_eq_intro {A : Type} (e : A -> A -> bool) x1 x2 :
  (forall y, e x1 y = true <-> x1 = y) ->
  (forall y, e x2 y = true <-> x2 = y) ->
  forall y, peqb e (x1, x2) y = true <-> (x1, x2) = y.
Proof.
  intros ix1 ix2 [y1 y2]. unfold peqb; cbn [fst snd].
  rewrite andb_true_iff, ix1, ix2. split.
  - intros [-> ->]. reflexivity.
  - now injection 1.
Qed.

Lemma peqb_eq {A : Type} (e : A -> A -> bool) :
  (forall x y, e x y = true <-> x = y) ->
  forall x y, peqb e x y = true <-> x = y.
Proof. intros correct [x1 x2]. apply peqb_eq_intro; apply correct. Qed.

Local Lemma leqb_pairs_eq {A : Type} (e : A -> A -> bool) xs :
  list_all (A * A) (prod_all A (fun x => forall y, e x y = true <-> x = y)
                          A (fun x => forall y, e x y = true <-> x = y)) xs ->
  forall ys, leqb (peqb e) xs ys = true <-> xs = ys.
Proof.
  intros all. apply leqb_eq_all. induction all as [|x both xs all ih]; constructor.
  - destruct both as [x1 ix1 x2 ix2]. now apply peqb_eq_intro.
  - exact ih.
Qed.

Local Lemma leqb_option_nat_eq xs ys :
  leqb (oeqb Nat.eqb) xs ys = true <-> xs = ys.
Proof. apply leqb_eq, oeqb_eq, Nat.eqb_eq. Qed.

Local Lemma oeqb_nat_eq x y : oeqb Nat.eqb x y = true <-> x = y.
Proof. apply oeqb_eq, Nat.eqb_eq. Qed.

Local Lemma oeqb_variance_eq x y :
  oeqb (fun '(v, s) '(v', s') => if sign_beq v v' then side_beq s s' else false) x y = true <-> x = y.
Proof.
  apply oeqb_eq. intros [v s] [v' s'].
  change (sign_beq v v' && side_beq s s' = true <-> (v, s) = (v', s')).
  rewrite andb_true_iff, sign_beq_eq, side_beq_eq. split.
  - intros [-> ->]. reflexivity.
  - now injection 1.
Qed.

Local Lemma andb_reflect a b P Q :
  (a = true <-> P) -> (b = true <-> Q) -> (a && b = true <-> P /\ Q).
Proof. now intros left right; rewrite andb_true_iff, left, right. Qed.

(* Build the conjunction of field equalities by following the comparison.
   Each leaf uses its own reflection lemma or structural induction hypothesis. *)
Local Ltac reflect_fields :=
  lazymatch goal with
  | |- (if _ then _ else false) = true <-> _ =>
      apply andb_reflect; reflect_fields
  | |- (_ && _) = true <-> _ =>
      apply andb_reflect; reflect_fields
  | |- Nat.eqb ?x ?y = true <-> _ => exact (Nat.eqb_eq x y)
  | |- Bool.eqb ?x ?y = true <-> _ => exact (eqb_true_iff x y)
  | |- eqk ?x ?y = true <-> _ => exact (eqk_eq x y)
  | |- dir_beq ?x ?y = true <-> _ => exact (dir_beq_eq x y)
  | |- sign_beq ?x ?y = true <-> _ => exact (sign_beq_eq x y)
  | |- side_beq ?x ?y = true <-> _ => exact (side_beq_eq x y)
  | |- leqb (oeqb Nat.eqb) ?xs ?ys = true <-> _ =>
      exact (leqb_option_nat_eq xs ys)
  | |- oeqb Nat.eqb ?x ?y = true <-> _ => exact (oeqb_nat_eq x y)
  | |- oeqb _ ?x ?y = true <-> _ => exact (oeqb_variance_eq x y)
  | |- leqb (peqb ?e) ?xs ?ys = true <-> _ =>
      match goal with
      | H : list_all _ _ xs |- _ => exact (leqb_pairs_eq e xs H ys)
      end
  | |- leqb ?e ?xs ?ys = true <-> _ =>
      match goal with
      | H : list_all _ _ xs |- _ => exact (leqb_eq_all e xs H ys)
      end
  | |- ?e ?x ?y = true <-> _ =>
      match goal with
      | H : forall z, e x z = true <-> _ |- _ => exact (H y)
      end
  end.

Lemma syntax_eqb_eq :
  (forall A B, eqty A B = true <-> A = B) /\
  (forall t u, eqtm t u = true <-> t = u) /\
  (forall E F, eqtel E F = true <-> E = F) /\
  (forall P Q, eqsg P Q = true <-> P = Q) /\
  (forall e f, eqentry e f = true <-> e = f) /\
  (forall w w', eqvalue w w' = true <-> w = w') /\
  (forall F F', eqfam F F' = true <-> F = F') /\
  (forall M M', eq_motive M M' = true <-> M = M') /\
  (forall w w', eq_motive_value w w' = true <-> w = w').
Proof.
  apply syntax_ind; intros;
    match goal with
    | |- eqty _ ?y = true <-> _ => destruct y
    | |- eqtm _ ?y = true <-> _ => destruct y
    | |- eqtel _ ?y = true <-> _ => destruct y
    | |- eqsg _ ?y = true <-> _ => destruct y
    | |- eqentry _ ?y = true <-> _ => destruct y
    | |- eqvalue _ ?y = true <-> _ => destruct y
    | |- eqfam _ ?y = true <-> _ => destruct y
    | |- eq_motive _ ?y = true <-> _ => destruct y
    | |- eq_motive_value _ ?y = true <-> _ => destruct y
    end;
    cbn [eqty eqtm eqtel eqsg eqentry eqvalue eqfam eq_motive eq_motive_value];
    try solve [split; discriminate | split; reflexivity].
  (* The comparisons of boundary pairs use the body of [peqb] inline. *)
  all: change (fun a b : tm * tm =>
    if eqtm (fst a) (fst b) then eqtm (snd a) (snd b) else false) with (peqb eqtm).
  all: eapply iff_trans; [reflect_fields|].
  all: split;
    [ intros same; decompose [and] same; now subst
    | injection 1; intros; repeat split; assumption ].
Qed.

Lemma eqty_eq A B : eqty A B = true <-> A = B.
Proof. exact (proj1 syntax_eqb_eq A B). Qed.

Lemma eqtm_eq t u : eqtm t u = true <-> t = u.
Proof. exact (proj1 (proj2 syntax_eqb_eq) t u). Qed.

Lemma eqtel_eq E F : eqtel E F = true <-> E = F.
Proof. destruct syntax_eqb_eq as (_ & _ & correct & _). apply correct. Qed.

Lemma eqsg_eq P Q : eqsg P Q = true <-> P = Q.
Proof. destruct syntax_eqb_eq as (_ & _ & _ & correct & _). apply correct. Qed.

Lemma eqentry_eq e f : eqentry e f = true <-> e = f.
Proof. destruct syntax_eqb_eq as (_ & _ & _ & _ & correct & _). apply correct. Qed.

Lemma eqvalue_eq w w' : eqvalue w w' = true <-> w = w'.
Proof. destruct syntax_eqb_eq as (_ & _ & _ & _ & _ & correct & _). apply correct. Qed.

Lemma eqfam_eq F F' : eqfam F F' = true <-> F = F'.
Proof. destruct syntax_eqb_eq as (_ & _ & _ & _ & _ & _ & correct & _). apply correct. Qed.
