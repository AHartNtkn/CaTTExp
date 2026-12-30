From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.BinInt Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import DirectedComplex Nu GlobeComplex.
From CaTTExp.Facts Require Import TotalPieceTables TopDegreeFillers.
Import ListNotations.
Open Scope Z_scope.

Definition joint_potential (s : nat) (Q : globe)
    (origin : Z) (left right : nat -> Z) (v : nat) :=
  if Nat.eq_dec v s then origin else
  if in_dec Nat.eq_dec v (globe_vars Q) then left v else right v.

Definition globe_first (P : globe) := match P with Glob s _ => s end.

Definition joint_value (rank : nat) Q (weights : nat -> Z) (origin : Z) :=
  if Nat.eqb rank 1 then origin + weights (globe_first Q) else 0.

Fixpoint globe_potential P (rank : nat) (weights : nat -> Z) (origin : Z) : nat -> Z :=
  match P with Glob s bs =>
    (fix branches s bs origin :=
      match bs with
      | [] => fun _ => origin
      | (Q,t) :: rest =>
        joint_potential s Q origin (globe_potential Q (Nat.pred rank) weights 0)
          (branches t rest (joint_value rank Q weights origin))
      end) s bs origin
  end.

Local Lemma potential_root s bs r weights origin :
  globe_potential (Glob s bs) r weights origin s = origin.
Proof. destruct bs as [|[Q t] rest]; [reflexivity|].
  cbn [globe_potential]. unfold joint_potential. destruct (Nat.eq_dec s s); congruence.
Qed.

Local Lemma cons_globe_height s Q t rest :
  globe_height (Glob s ((Q,t)::rest)) =
    Nat.max (S (globe_height Q)) (globe_height (Glob t rest)).
Proof. destruct Q; reflexivity. Qed.

Local Lemma zero_height_globe P :
  globe_height P = O -> exists x, P = Glob x [].
Proof.
  destruct P as [x [|[Q t] rest]].
  - intros _. now exists x.
  - rewrite cons_globe_height. pose proof
      (Nat.le_max_l (S (globe_height Q)) (globe_height (Glob t rest))). lia.
Qed.

Local Lemma face_members D g A P a B s t :
  globular D g A P -> In a (globe_vars P) ->
  D a = cell To g B (var s) (var t) ->
  (levels A < levels (D a))%nat ->
  In s (globe_vars P) /\ In t (globe_vars P).
Proof.
  intros typed member ty higher.
  destruct (globular_local_faces D g A P typed a member)
    as [base|(C & s' & t' & type & _ & _ & has_s & has_t & _)].
  - rewrite base in higher. lia.
  - rewrite ty in type. inversion type; subst. now split.
Qed.

Local Lemma joint_left s Q t rest origin l r v :
  NoDup (globe_vars (Glob s ((Q,t)::rest))) ->
  In v (globe_vars Q) -> joint_potential s Q origin l r v = l v.
Proof.
  intros distinct inside. apply NoDup_cons_iff in distinct as [absent _].
  unfold joint_potential. destruct (Nat.eq_dec v s) as [->|different].
  - exfalso. apply absent, in_or_app. now left.
  - now destruct (in_dec Nat.eq_dec v (globe_vars Q)).
Qed.

Local Lemma joint_right s Q t rest origin l r v :
  NoDup (globe_vars (Glob s ((Q,t)::rest))) ->
  In v (globe_vars (Glob t rest)) -> joint_potential s Q origin l r v = r v.
Proof.
  intros distinct inside. apply NoDup_cons_iff in distinct as [absent distinct].
  unfold joint_potential. destruct (Nat.eq_dec v s) as [->|different].
  - exfalso. apply absent, in_or_app. now right.
  - destruct (in_dec Nat.eq_dec v (globe_vars Q)) as [also|_]; [|reflexivity].
    apply in_split in also as (pre & post & eq).
    exfalso. apply (NoDup_remove_2 pre (post ++ globe_vars (Glob t rest)) v).
    + change (NoDup (globe_vars Q ++ globe_vars (Glob t rest))) in distinct.
      change (NoDup (pre ++ (v :: post) ++ globe_vars (Glob t rest))).
      now rewrite app_assoc, <- eq.
    + apply in_or_app. right. apply in_or_app. now right.
Qed.

Definition globe_potential_correct D g A P :=
  forall rank, (0 < rank)%nat -> (globe_height P <= rank)%nat ->
    NoDup (globe_vars P) ->
    forall weights origin a B p q, In a (globe_vars P) ->
    levels (D a) = (levels A + rank)%nat ->
    D a = cell To g B (var p) (var q) ->
    globe_potential P rank weights origin q -
    globe_potential P rank weights origin p = weights a.

Theorem globe_potentials_correct D g :
  (forall A P, globular D g A P -> globe_potential_correct D g A P) /\
  (forall A s bs, globulars D g A s bs -> D s = A ->
     globe_potential_correct D g A (Glob s bs)).
Proof.
  apply (local_globular_mutind D g).
  - intros A s bs ds _ IH. now apply IH.
  - intros A s ds rank positive bound distinct weights origin a B p q [<-|[]]
      grade type. rewrite ds in grade. lia.
  - intros A s Q t bs typed_Q IH dt typed_tail IH_tail ds rank positive bound
      distinct weights origin a B p q member grade type.
    rewrite cons_globe_height in bound.
    assert (bound_Q : (S (globe_height Q) <= rank)%nat)
      by (pose proof (Nat.le_max_l (S (globe_height Q)) (globe_height (Glob t bs))); lia).
    assert (bound_tail : (globe_height (Glob t bs) <= rank)%nat)
      by (pose proof (Nat.le_max_r (S (globe_height Q)) (globe_height (Glob t bs))); lia).
    assert (unique_Q : NoDup (globe_vars Q)).
    { apply NoDup_cons_iff in distinct as [_ distinct]. exact (NoDup_app_remove_r _ _ distinct). }
    assert (unique_tail : NoDup (globe_vars (Glob t bs))).
    { apply NoDup_cons_iff in distinct as [_ distinct]. exact (NoDup_app_remove_l _ _ distinct). }
    change (joint_potential s Q origin
      (globe_potential Q (Nat.pred rank) weights 0)
      (globe_potential (Glob t bs) rank weights (joint_value rank Q weights origin)) q -
      joint_potential s Q origin
      (globe_potential Q (Nat.pred rank) weights 0)
      (globe_potential (Glob t bs) rank weights (joint_value rank Q weights origin)) p = weights a).
    apply local_faces_cons in member as [->|[child|later]].
    + rewrite ds in grade. lia.
    + destruct rank as [|[|r]]; [lia| |].
      * destruct (zero_height_globe Q ltac:(lia)) as [x ->].
        destruct child as [<-|[]]. inversion typed_Q as [?? ? dx _]; subst.
        rewrite dx in type. injection type as _ same_p same_q; subst p q.
        rewrite (joint_right s (Glob x []) t bs _ _ _ t distinct ltac:(now left)).
        unfold joint_potential. destruct (Nat.eq_dec s s); [|contradiction].
        rewrite potential_root. cbn [joint_value Nat.eqb globe_first]. lia.
      * assert (above : (levels (cell To g A (var s) (var t)) < levels (D a))%nat).
        { cbn [levels]. lia. }
        destruct (face_members D g _ Q a B p q typed_Q child type above) as [hp hq].
        rewrite (joint_left s Q t bs _ _ _ q distinct hq),
          (joint_left s Q t bs _ _ _ p distinct hp).
        eapply IH; try eassumption; cbn [Nat.pred levels]; lia.
    + assert (typed : globular D g A (Glob t bs)) by now constructor.
      destruct (face_members D g A (Glob t bs) a B p q typed later type ltac:(lia)) as [hp hq].
      rewrite (joint_right s Q t bs _ _ _ q distinct hq),
        (joint_right s Q t bs _ _ _ p distinct hp).
      eapply IH_tail; eassumption.
Qed.

Theorem globe_degree_bound D g A P (typed : globular D g A P) :
  degree_bound (lambda_complex D A P g typed) (globe_height P).
Proof.
  intro a. change ((levels (D (basis_name a)) - levels A)%nat <= globe_height P)%nat.
  pose proof (proj1 (globe_height_bounds D g) A P typed _ (basis_present _ a)). lia.
Qed.

Definition globe_potential_basis D g A P (typed : globular D g A P)
    (test : dc_basis (lambda_complex D A P g typed) -> Z) (x : nat) :=
  match basis_lookup (globe_vars P) x with Some a => test a | None => 0 end.

Local Lemma potential_basis_lookup D g A P (typed : globular D g A P) f
    (a : dc_basis (lambda_complex D A P g typed)) :
  globe_potential_basis D g A P typed f (basis_name a) = f a.
Proof.
  unfold globe_potential_basis.
  destruct (basis_lookup_present _ _ (basis_present _ a)) as (b & -> & equal).
  now apply basis_name_injective in equal; subst b.
Qed.

Theorem globe_top_degree_primitive D g A P (typed : globular D g A P) :
  NoDup (globe_vars P) -> (0 < globe_height P)%nat ->
  degree_boundary_primitive (lambda_complex D A P g typed) (globe_height P).
Proof.
  intros distinct positive.
  exists (fun f a => globe_potential P (globe_height P)
    (globe_potential_basis D g A P typed f) 0 (basis_name a)).
  intros f a grade.
  assert (has_grade : globe_degree D A P a = globe_height P) by exact grade.
  destruct (globe_boundary_faces D A P g typed a ltac:(lia))
    as (B & s & t & type & _ & _ & _ & _ & faces).
  unfold boundary_test.
  change (evaluate (globe_boundary D A P a)
    (fun b => globe_potential P (globe_height P) (globe_potential_basis D g A P typed f) 0 (basis_name b)) = f a).
  rewrite faces. cbn [evaluate].
  replace (_ * _ + (_ * _ + 0)) with
    (globe_potential P (globe_height P) (globe_potential_basis D g A P typed f) 0 (basis_name t) -
     globe_potential P (globe_height P) (globe_potential_basis D g A P typed f) 0 (basis_name s)) by lia.
  rewrite <- (potential_basis_lookup D g A P typed f a).
  eapply (proj1 (globe_potentials_correct D g) A P typed);
    try eassumption; [exact (Nat.le_refl _)|exact (basis_present _ a)|].
  unfold globe_degree in has_grade. lia.
Defined.
