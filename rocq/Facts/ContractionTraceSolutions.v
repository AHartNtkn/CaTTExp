(* A contraction solves its trace once every step fixes the other end and
   its type under replacement. These are the local conditions supplied by
   the typing and dependency argument. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionJoining ContractionNames ContractionTrace Substitution.

Lemma contraction_step_solves D st c y g B l r u :
  kappa st c = var c ->
  c <> y ->
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  sub (contraction_update c y g B u) u = u ->
  sub_ty (contraction_update c y g B u) B = B ->
  solves_equality D (compose_sub (kappa st) (contraction_update c y g B u)) c.
Proof.
  intros fixed distinct declaration ends endpoint base.
  unfold solves_equality.
  rewrite <- (sub_ty_comp (tyat D c) (kappa st) (contraction_update c y g B u)
    (compose_sub (kappa st) (contraction_update c y g B u))) by reflexivity.
  fold (now D st c). rewrite declaration.
  change (sub (contraction_update c y g B u) l = sub (contraction_update c y g B u) r /\
    sub (contraction_update c y g B u) (kappa st c) =
      refl_at g (sub_ty (contraction_update c y g B u) B) (sub (contraction_update c y g B u) l)).
  assert (at_y : sub (contraction_update c y g B u) (var y) = u).
  { change (contraction_update c y g B u y = u). unfold contraction_update. now rewrite Nat.eqb_refl. }
  assert (at_c : sub (contraction_update c y g B u) (var c) = refl_at g B u).
  { change (contraction_update c y g B u c = refl_at g B u). unfold contraction_update.
    now rewrite (Logic.proj2 (Nat.eqb_neq _ _) distinct), Nat.eqb_refl. }
  rewrite fixed, at_c, base.
  destruct ends as [[-> ->]|[-> ->]]; now rewrite endpoint, at_y.
Qed.

Lemma equality_solution_survives D start finish c :
  steps D start finish ->
  solves_equality D (kappa start) c ->
  solves_equality D (kappa finish) c.
Proof.
  intros run. induction run as [st|st middle out next tail IH]; [trivial|].
  intros solved. apply IH.
  destruct next as [st' chosen y u g B l r].
  exact (equality_solution_substitution D (kappa st') (contraction_update chosen y g B u) c solved).
Qed.

Local Lemma append_steps D start middle finish :
  steps D start middle -> steps D middle finish -> steps D start finish.
Proof.
  intros head. induction head as [st|st next middle first later IH]; [trivial|].
  intros tail. exact (steps_one D st next finish first (IH tail)).
Qed.

Theorem contraction_solves_trace D start finish run cells :
  contraction_cells D start finish run cells ->
  (forall s t next c,
    steps D start s -> selects_cell D s t next c -> solves_equality D (kappa t) c) ->
  Forall (solves_equality D (kappa finish)) cells.
Proof.
  intros trace. induction trace as [st|st middle out next tail c cells selected trace IH].
  - intros _. constructor.
  - intros every. constructor.
    + eapply equality_solution_survives; [exact tail|].
      exact (every st middle next c (steps_none D st) selected).
    + apply IH. intros s t choice d path took.
      eapply every; [|exact took].
      eapply append_steps; [|exact path].
      exact (steps_one D st middle middle next (steps_none D middle)).
Qed.

(* A formed source supplies the fixedness and distinctness of the selected
   cell. The remaining local conditions concern substitution in u and B. *)
Corollary formed_contraction_step_solves Σ D st c y g B l r u :
  derivable Σ (j_ctx D) ->
  steps D (State var (seq 0 (length D))) st ->
  In c (rest st) ->
  now D st c = cell Eq g B l r ->
  (l = u /\ r = var y) \/ (l = var y /\ r = u) ->
  sub (contraction_update c y g B u) u = u ->
  sub_ty (contraction_update c y g B u) B = B ->
  solves_equality D (compose_sub (kappa st) (contraction_update c y g B u)) c.
Proof.
  intros typed path present declaration ends endpoint base.
  assert (bound : c < length D).
  { unfold now, tyat in declaration.
    destruct (nth_error D c) eqn:found; [|discriminate].
    apply nth_error_Some. congruence. }
  destruct (contraction_names D st path) as [_ tracks].
  apply (contraction_step_solves D st c y g B l r u).
  - now apply (Logic.proj1 (tracks c bound)).
  - exact (contraction_end_distinct Σ D st c y g B l r typed path declaration
      ltac:(tauto)).
  - exact declaration.
  - exact ends.
  - exact endpoint.
  - exact base.
Qed.
