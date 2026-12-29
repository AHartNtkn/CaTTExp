(* A substitution solving an equality factors through the step that removes it. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import ContractionTrace Substitution ConeSubstitution NamedTermSubstitution.

Lemma subst_refl_at f g B u :
  sub f (refl_at g B u) = refl_at g (sub_ty f B) (sub f u).
Proof.
  assert (move : forall H, sub f (refl H u) = refl (sub_hom f H) (sub f u)).
  { intros H. unfold refl, over_generic.
    now rewrite generic_substitution, generic_ctx_substitution, shape_size_substitution,
      shape_args_substitution, subst_gencoh, subst_args_app. }
  unfold refl_at. rewrite move, view_substitution.
  destruct (view B) as [base gap [|face rest]]; reflexivity.
Qed.

Definition solves_equality D (f : nat -> tm) c : Prop :=
  match sub_ty f (tyat D c) with
  | cell Eq g B l r => l = r /\ f c = refl_at g B l
  | _ => False
  end.

Lemma equality_solution_substitution D f h c :
  solves_equality D f c -> solves_equality D (compose_sub f h) c.
Proof.
  unfold solves_equality.
  rewrite <- (sub_ty_comp (tyat D c) f h (compose_sub f h)) by reflexivity.
  destruct (sub_ty f (tyat D c)) as [|Xs Z|[|] g B l r]; try contradiction.
  intros [same proof].
  change (sub h l = sub h r /\ sub h (f c) = refl_at g (sub_ty h B) (sub h l)).
  rewrite proof, subst_refl_at. now rewrite same.
Qed.

Local Lemma solve_after_prefix D f st c g B l r :
  (forall i, sub f (kappa st i) = f i) ->
  now D st c = cell Eq g B l r ->
  solves_equality D f c ->
  sub f l = sub f r /\ f c = refl_at g (sub_ty f B) (sub f l).
Proof.
  intros through declaration solution.
  unfold solves_equality in solution.
  rewrite <- (sub_ty_comp (tyat D c) (kappa st) f f through) in solution.
  fold (now D st c) in solution. rewrite declaration in solution.
  exact solution.
Qed.

Local Lemma one_equality_factors D f st c y u g B l r :
  (forall i, sub f (kappa st i) = f i) ->
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  solves_equality D f c ->
  forall i,
  sub f (sub (fun n => if n =? y then u else if n =? c then refl_at g B u else var n) (kappa st i)) = f i.
Proof.
  intros through declaration ends solution i.
  destruct (solve_after_prefix D f st c g B l r through declaration solution) as [same proof].
  assert (at_y : f y = sub f u) by (destruct ends as [[-> ->]|[-> ->]] in same; cbn [sub tr_tm] in same; congruence).
  assert (at_c : f c = refl_at g (sub_ty f B) (sub f u)).
  { rewrite proof. f_equal. destruct ends as [[-> ->]|[-> ->]]; [reflexivity|exact at_y]. }
  rewrite (sub_tm_comp _ _ _ f); [apply through|].
  intros n. destruct (Nat.eqb_spec n y) as [->|]; [symmetry; exact at_y|].
  destruct (Nat.eqb_spec n c) as [->|]; [rewrite subst_refl_at; symmetry; exact at_c|reflexivity].
Qed.

Local Lemma selected_cell_factors D start finish next c :
  selects_cell D start finish next c ->
  forall f, (forall i, sub f (kappa start i) = f i) ->
    solves_equality D f c ->
    forall i, sub f (kappa finish i) = f i.
Proof.
  intros selected. destruct selected as [st c y u g B l r _ _ declaration ends].
  intros f through solved.
  exact (one_equality_factors D f st c y u g B l r through declaration ends solved).
Qed.

Theorem contraction_factors D start finish (run : steps D start finish) cells :
  contraction_cells D start finish run cells ->
  forall f, (forall i, sub f (kappa start i) = f i) ->
    Forall (solves_equality D f) cells ->
    forall i, sub f (kappa finish i) = f i.
Proof.
  intros recorded. induction recorded as [st|st middle out next tail c cells selected recorded factor].
  - auto.
  - intros f through solved. inversion solved as [|? ? head others]; subst.
    apply factor; [|exact others].
    exact (selected_cell_factors D st middle next c selected f through head).
Qed.
