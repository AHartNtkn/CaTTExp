(* The cells selected by a given contraction run, in step order. *)
From Stdlib Require Import Sorting.Sorted.
From CaTTExp.Kernel Require Import Coherence.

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
