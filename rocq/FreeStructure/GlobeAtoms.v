(* Atoms of a globe are the iterated immediate faces of a basis label. *)
From Stdlib Require Import ZArith.BinInt setoid_ring.ZArithRing Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import BasisAtoms DirectedComplex GlobeComplex GlobeOrder Nu.
Open Scope Z_scope.

Section LambdaAtoms.
Context (D : look) (g : nat) (A : ty) (P : globe)
  (shape : globular D g A P) (distinct : NoDup (globe_vars P)).
Local Abbreviation K := (lambda_complex D A P g shape).

Local Definition choose_face (b : dc_basis K) (side : bool) : option (dc_basis K) :=
  match dc_boundary b with
  | [(target, _); (source, _)] => Some (if side then target else source)
  | _ => None
  end.

Local Fixpoint iterated_face (n : nat) (side : bool) (a : dc_basis K) : option (dc_basis K) :=
  match n with
  | O => Some a
  | S n' =>
      match iterated_face n' side a with
      | Some b => choose_face b side
      | None => None
      end
  end.

Local Lemma typed_boundary a b :
  D (basis_name a) = D (basis_name b) -> dc_boundary (d := K) a = dc_boundary (d := K) b.
Proof. apply globe_boundary_on_type. Qed.

Local Lemma iterated_faces a j :
  (j <= dc_degree a)%nat ->
  exists s t, iterated_face j false a = Some s /\ iterated_face j true a = Some t /\
    dc_degree s = (dc_degree a - j)%nat /\ dc_degree t = dc_degree s /\
    D (basis_name s) = D (basis_name t) /\ (j <> O -> s <> t).
Proof.
  induction j as [|j IH]; intros bounds.
  - exists a, a. rewrite Nat.sub_0_r. repeat split. now intros not_zero.
  - destruct (IH ltac:(lia)) as (s & t & has_s & has_t & grade & _ & same & _).
    assert (positive : (0 < dc_degree s)%nat) by lia.
    destruct (globe_boundary_faces D A P g shape s positive)
      as (B & s' & t' & _ & source & target & rank_s' & rank_t' & boundary).
    change (dc_boundary (d := K) s = [(t', 1); (s', -1)]) in boundary.
    assert (opposite : dc_boundary (d := K) t = [(t', 1); (s', -1)]).
    { rewrite <- (typed_boundary s t same). exact boundary. }
    exists s', t'. cbn [iterated_face]. rewrite has_s, has_t.
    unfold choose_face. rewrite boundary, opposite. repeat split.
    + change (S (dc_degree (d := K) s') = dc_degree s) in rank_s'. lia.
    + exact (eq_sym rank_t').
    + now rewrite source, target.
    + intros _. now apply (lambda_faces_distinct D g A P shape distinct s).
Qed.

Local Definition lambda_atom_table (a : dc_basis K) : table K := fun i side =>
  if (i <=? dc_degree a)%nat
  then match iterated_face (dc_degree a - i) side a with Some b => [b] | None => [] end
  else [].

Local Lemma row_in_range a i side :
  (i <= dc_degree a)%nat ->
  lambda_atom_table a i side =
    match iterated_face (dc_degree a - i) side a with Some b => [b] | None => [] end.
Proof. intros range. unfold lambda_atom_table. now rewrite (proj2 (Nat.leb_le _ _) range). Qed.

Local Lemma row_outside a i side :
  (dc_degree a < i)%nat -> lambda_atom_table a i side = [].
Proof. intros outside. unfold lambda_atom_table. now rewrite (proj2 (Nat.leb_gt _ _) outside). Qed.

Local Lemma lambda_top_list a side : lambda_atom_table a (dc_degree a) side = [a].
Proof. rewrite row_in_range by lia. now rewrite Nat.sub_diag. Qed.

Local Lemma lambda_rows_graded a i side :
  Forall (fun b => dc_degree b = i) (lambda_atom_table a i side).
Proof.
  destruct (Nat.le_gt_cases i (dc_degree a)) as [range|outside].
  - rewrite row_in_range by exact range.
    destruct (iterated_faces a (dc_degree a - i) ltac:(lia))
      as (s & t & has_s & has_t & grade & same & _).
    destruct side.
    + rewrite has_t. constructor; [lia|constructor].
    + rewrite has_s. constructor; [lia|constructor].
  - now rewrite row_outside.
Qed.

Local Lemma lambda_augmentation_one b :
  dc_degree (d := K) b = O -> dc_augmentation b = 1.
Proof.
  change (globe_degree D A P b = O -> globe_augmentation D A P b = 1).
  intros degree. unfold globe_augmentation. now rewrite degree.
Qed.

Local Lemma lambda_row_augment a side :
  row K (lambda_atom_table a) O side dc_augmentation = 1.
Proof.
  unfold row. rewrite row_in_range by lia. rewrite Nat.sub_0_r.
  destruct (iterated_faces a (dc_degree a) (Nat.le_refl _))
    as (s & t & has_s & has_t & grade & same & _).
  destruct side.
  - rewrite has_t, evaluate_positive_cons. rewrite lambda_augmentation_one by lia. reflexivity.
  - rewrite has_s, evaluate_positive_cons. rewrite lambda_augmentation_one by lia. reflexivity.
Qed.

Local Lemma lambda_row_boundary a i : row_equation K (lambda_atom_table a) i.
Proof.
  intros side f. unfold row.
  destruct (Nat.lt_ge_cases i (dc_degree a)) as [low|high].
  - set (j := (dc_degree a - S i)%nat).
    destruct (iterated_faces a j ltac:(unfold j; lia)) as (s & t & has_s & has_t & grade & _ & same & _).
    assert (positive : (0 < dc_degree s)%nat) by (unfold j in grade; lia).
    destruct (globe_boundary_faces D A P g shape s positive)
      as (B & source & target & _ & _ & _ & _ & _ & boundary).
    change (dc_boundary (d := K) s = [(target, 1); (source, -1)]) in boundary.
    assert (opposite : dc_boundary (d := K) t = [(target, 1); (source, -1)]).
    { rewrite <- (typed_boundary s t same). exact boundary. }
    rewrite !row_in_range by lia. fold j.
    replace (dc_degree a - i)%nat with (S j) by (unfold j; lia).
    cbn [iterated_face]. rewrite has_s, has_t. unfold choose_face. rewrite boundary, opposite.
    destruct side; rewrite ?has_t, ?has_s; cbn [positive_chain map evaluate]; unfold boundary_test;
      rewrite ?boundary, ?opposite; cbn [evaluate]; ring.
  - rewrite (row_outside a (S i)) by lia.
    destruct (Nat.eq_dec i (dc_degree a)) as [->|above].
    + rewrite !lambda_top_list. cbn [positive_chain map evaluate]. ring.
    + rewrite !row_outside by lia. reflexivity.
Qed.

Theorem lambda_unital_basis : unital_basis K.
Proof.
  intros a. exists (lambda_atom_table a). constructor.
  - constructor.
    + apply lambda_rows_graded.
    + apply lambda_row_augment.
    + apply lambda_row_boundary.
    + intros f. unfold row. now rewrite !lambda_top_list.
    + apply row_outside.
  - apply lambda_top_list.
  - intros i low b. rewrite !row_in_range by lia.
    destruct (iterated_faces a (dc_degree a - i) ltac:(lia))
      as (s & t & has_s & has_t & _ & _ & _ & separate).
    rewrite has_s, has_t. intros [<-|[]] [same|[]].
    apply separate; [lia|exact (eq_sym same)].
Qed.

End LambdaAtoms.
