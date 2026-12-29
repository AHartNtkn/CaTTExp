(* Traced context contractions, their order, and factorization through solved declarations. *)
From Stdlib Require Import Sorting.Sorted.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import Substitution ConeSubstitution NamedTermSubstitution.

Lemma append_steps D start middle finish :
  steps D start middle -> steps D middle finish -> steps D start finish.
Proof.
  intros head. induction head as [st|st next middle first later IH]; [trivial|].
  intros tail. exact (steps_one D st next finish first (IH tail)).
Qed.

Definition contraction_update c y g B u n :=
  if n =? y then u else if n =? c then refl_at g B u else var n.

Lemma variable_before_substitution f t j :
  sub f t = var j -> exists i, t = var i /\ f i = var j.
Proof.
  destruct t; cbn [sub tr_tm]; try discriminate.
  intros image. now exists n.
Qed.

Inductive selects_cell D : forall start finish, step D start finish -> nat -> Prop :=
| selects_at st c y u g B l r present_c present_y declaration ends absent highest earlier :
    selects_cell D _ _
      (step_at D st c y u g B l r present_c present_y declaration ends absent highest earlier) c.

(* Trace the cell selected by each constructor of this particular run. *)
Inductive contraction_cells D : forall start finish, steps D start finish -> list nat -> Prop :=
| cells_none st : contraction_cells D _ _ (steps_none D st) []
| cells_take st middle finish next tail c cells :
    selects_cell D st middle next c ->
    contraction_cells D middle finish tail cells ->
    contraction_cells D _ _ (steps_one D st middle finish next tail) (c :: cells).

Scheme trace_step_ind := Induction for step Sort Prop.
Scheme trace_steps_ind := Induction for steps Sort Prop.

Local Lemma selected_cell_exists D start finish (next : step D start finish) :
  exists c, selects_cell D start finish next c.
Proof.
  refine (trace_step_ind D (fun s t next => exists c, selects_cell D s t next c) _ start finish next).
  intros. eexists. constructor.
Qed.

Lemma contraction_cells_exist D start finish (run : steps D start finish) :
  exists cells, contraction_cells D start finish run cells.
Proof.
  refine (trace_steps_ind D
    (fun s t run => exists cells, contraction_cells D s t run cells) _ _ start finish run).
  - intros st. exists []. constructor.
  - intros st middle out next tail [cells recorded].
    destruct (selected_cell_exists D st middle next) as [c selected].
    exists (c :: cells). now constructor.
Qed.

Lemma contraction_dimension_substitution A f :
  contraction_dimension (sub_ty f A) = contraction_dimension A.
Proof.
  induction A as [|Xs Z|k g A IH l r]; cbn [sub_ty tr_ty contraction_dimension].
  - reflexivity.
  - reflexivity.
  - now rewrite IH.
Qed.

Local Lemma equality_under_substitution A f : is_eq (sub_ty f A) <-> is_eq A.
Proof. destruct A as [|Xs Z|[|] g A l r]; reflexivity. Qed.

Local Lemma selected_cell_priority D start finish next c :
  selects_cell D start finish next c ->
  In c (rest start) /\ is_eq (tyat D c) /\
  incl (rest finish) (rest start) /\
  (forall x, In x (rest start) -> is_eq (tyat D x) ->
    contraction_dimension (tyat D x) <= contraction_dimension (tyat D c)).
Proof.
  intros selected.
  destruct selected as [st c y u g B l r present_c present_y declaration ends absent highest earlier].
  repeat split.
  - exact present_c.
  - apply (proj1 (equality_under_substitution _ (kappa st))).
    change (is_eq (now D st c)). now rewrite declaration.
  - intros x inside. cbn [rest] in inside. unfold without in inside.
    now apply filter_In in inside as [inside _].
  - intros x inside equality.
    apply (proj2 (equality_under_substitution _ (kappa st))) in equality.
    specialize (highest x inside equality).
    unfold now in highest. now rewrite !contraction_dimension_substitution in highest.
Qed.

Theorem contraction_trace_descends D start finish run cells :
  contraction_cells D start finish run cells ->
  (forall c, In c cells -> In c (rest start) /\ is_eq (tyat D c)) /\
  StronglySorted
    (fun c d => contraction_dimension (tyat D d) <= contraction_dimension (tyat D c))
    cells.
Proof.
  intros trace. induction trace as [st|st middle out next tail c cells selected trace [available ordered]].
  - split; [intros c []|constructor].
  - destruct (selected_cell_priority D st middle next c selected) as (present & equality & retained & top).
    split.
    + intros x [<-|inside]; [now split|].
      destruct (available x inside) as [member eq]. split; [now apply retained|exact eq].
    + constructor; [exact ordered|]. apply Forall_forall. intros x inside.
      destruct (available x inside) as [member eq]. apply top; [now apply retained|exact eq].
Qed.

(* Factoring a solution through a trace. *)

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
  sub f (sub (contraction_update c y g B u) (kappa st i)) = f i.
Proof.
  intros through declaration ends solution i.
  destruct (solve_after_prefix D f st c g B l r through declaration solution) as [same proof].
  assert (at_y : f y = sub f u) by (destruct ends as [[-> ->]|[-> ->]] in same; cbn [sub tr_tm] in same; congruence).
  assert (at_c : f c = refl_at g (sub_ty f B) (sub f u)).
  { rewrite proof. f_equal. destruct ends as [[-> ->]|[-> ->]]; [reflexivity|exact at_y]. }
  rewrite (sub_tm_comp _ _ _ f); [apply through|].
  intros n. unfold contraction_update. destruct (Nat.eqb_spec n y) as [->|]; [symmetry; exact at_y|].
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
