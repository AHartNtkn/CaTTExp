From Stdlib Require Import Arith.PeanoNat Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting.

Section Parser.
Context {K : Type}.
Context (eqb_const : K -> K -> bool).
Hypothesis eqb_const_sound : forall k l, eqb_const k l = true -> k = l.

(* The parser keeps the highest dangling cell after each attached pair. *)
Fixpoint descend (n x : nat) (A : Ty K) {struct A} : option (nat * Ty K) :=
  if Nat.eqb (dim K A) n then Some (x, A)
  else
    match A with
    | arr B (var _) (var y) => descend n y B
    | _ => None
    end.

Definition attach (G : Ctx K) (state : nat * Ty K) (A B : Ty K) :=
  match descend (dim K A) (fst state) (snd state) with
  | Some (x, A') =>
      if eqb_ty K eqb_const A' A then
        if eqb_ty K eqb_const (arr A (var x) (var (len G))) B then
          Some (S (len G), B)
        else None
      else None
  | None => None
  end.

Fixpoint run (G : Ctx K) : option (nat * Ty K) :=
  match G with
  | extend empty star => Some (0, star)
  | extend (extend G' A) B =>
      match run G' with
      | Some state => attach G' state A B
      | None => None
      end
  | _ => None
  end.

Definition check_pasting (G : Ctx K) : bool :=
  match run G with
  | Some (x, A) =>
      match descend 0 x A with Some _ => true | None => false end
  | None => false
  end.

Lemma descend_sound n G x A y B :
  dangling G x A -> descend n x A = Some (y, B) -> dangling G y B.
Proof.
  revert x y B.
  induction A as [|A IH t u]; intros x y B d checked;
    cbn [descend] in checked.
  - destruct (Nat.eqb (dim K star) n); inversion checked; subst; exact d.
  - destruct (Nat.eqb (dim K (arr A t u)) n) eqn:test.
    + inversion checked; subst; exact d.
    + destruct t, u; try discriminate.
      eapply IH; [eapply psd; exact d | exact checked].
Qed.

Lemma descend_dim n x A y B :
  descend n x A = Some (y, B) -> dim K B = n.
Proof.
  revert x y B.
  induction A as [|A IH t u]; intros x y B checked; cbn [descend] in checked.
  - destruct (Nat.eqb (dim K star) n) eqn:test; inversion checked.
    now apply Nat.eqb_eq in test.
  - destruct (Nat.eqb (dim K (arr A t u)) n) eqn:test.
    + inversion checked. now apply Nat.eqb_eq in test.
    + destruct t, u; try discriminate. eapply IH. exact checked.
Qed.

(* Recursion by pairs matches the syntax consumed by [run]. *)
Local Fixpoint ctx_pair_rect (P : Ctx K -> Type)
    (nil : P empty) (one : forall A, P (extend empty A))
    (pair : forall G A B, P G -> P (extend (extend G A) B))
    (G : Ctx K) : P G :=
  match G with
  | empty => nil
  | extend empty A => one A
  | extend (extend G' A) B => pair G' A B (ctx_pair_rect P nil one pair G')
  end.

Lemma run_sound G :
  forall x A, run G = Some (x, A) -> dangling G x A.
Proof.
  induction G as [|B|G C B IH] using ctx_pair_rect; intros x A checked.
  - discriminate.
  - destruct B; inversion checked. constructor.
  - cbn [run] in checked.
    destruct (run G) as [[z T]|] eqn:parsed; try discriminate.
    unfold attach in checked. cbn [fst snd] in checked.
    destruct (descend (dim K C) z T) as [[y U]|] eqn:down; try discriminate.
    destruct (eqb_ty K eqb_const U C) eqn:type_eq; try discriminate.
    destruct (eqb_ty K eqb_const (arr C (var y) (var (len G))) B)
      eqn:arrow_eq; try discriminate.
    pose proof (proj1 (syntax_eqb_sound K eqb_const eqb_const_sound)) as eq_sound.
    apply eq_sound in type_eq, arrow_eq.
    inversion checked; subst.
    apply pse. eapply descend_sound; [apply IH; reflexivity | exact down].
Qed.

Theorem check_pasting_sound G : check_pasting G = true -> pasting G.
Proof.
  unfold check_pasting.
  destruct (run G) as [[x A]|] eqn:parsed; try discriminate.
  destruct (descend 0 x A) as [[y B]|] eqn:down; try discriminate.
  intros _.
  pose proof (descend_dim _ _ _ _ _ down) as zero_dim.
  destruct B; [|discriminate].
  apply (ps G y).
  eapply descend_sound; [eapply run_sound; exact parsed | exact down].
Qed.

(* Completeness: every derivation can be reached by descending from the
   state computed by the parser for its context. *)
Inductive reaches : nat -> Ty K -> nat -> Ty K -> Prop :=
| stays : forall x A, reaches x A x A
| drops : forall f A x y z B,
    reaches y A z B -> reaches f (arr A (var x) (var y)) z B.

Lemma reaches_drop_end x A f B y z :
  reaches x A f (arr B (var y) (var z)) -> reaches x A z B.
Proof.
  intros path.
  remember (arr B (var y) (var z)) as F in path.
  induction path.
  - subst. constructor. constructor.
  - constructor. apply IHpath. exact HeqF.
Qed.

Lemma reaches_dim x A y B : reaches x A y B -> dim K B <= dim K A.
Proof. intros path. induction path; simpl; lia. Qed.

Lemma descend_reaches x A y B :
  reaches x A y B -> descend (dim K B) x A = Some (y, B).
Proof.
  intros path. induction path.
  - destruct A; cbn [descend]; now rewrite Nat.eqb_refl.
  - cbn [descend].
    destruct (Nat.eqb (dim K (arr A (var x) (var y))) (dim K B)) eqn:test.
    + apply Nat.eqb_eq in test. pose proof (reaches_dim _ _ _ _ path). simpl in test. lia.
    + exact IHpath.
Qed.

Inductive pasting_ty : Ty K -> Prop :=
| pasting_star : pasting_ty star
| pasting_arr : forall A x y, pasting_ty A -> pasting_ty (arr A (var x) (var y)).

Lemma dangling_pasting_ty G x A : dangling G x A -> pasting_ty A.
Proof.
  intros d. induction d.
  - constructor.
  - now constructor.
  - now inversion IHd.
Qed.

Lemma pasting_ty_eqb A : pasting_ty A -> eqb_ty K eqb_const A A = true.
Proof.
  intros h. induction h; simpl; [reflexivity|].
  now rewrite IHh, !Nat.eqb_refl.
Qed.

Lemma run_complete G x A :
  dangling G x A ->
  exists z B, run G = Some (z, B) /\ reaches z B x A.
Proof.
  intros d. induction d.
  - exists 0, star. split; constructor.
  - destruct IHd as (z & B & parsed & path).
    exists (S (len G)), (arr A (var x) (var (len G))).
    split; [|constructor].
    cbn [run]. rewrite parsed. unfold attach. cbn.
    rewrite (descend_reaches _ _ _ _ path).
    pose proof (pasting_ty_eqb _ (dangling_pasting_ty _ _ _ d)) as eqA.
    rewrite eqA. simpl. now rewrite ?eqA, !Nat.eqb_refl.
  - destruct IHd as (z & B & parsed & path).
    exists z, B. split; [exact parsed | eapply reaches_drop_end; exact path].
Qed.

Theorem check_pasting_complete G : pasting G -> check_pasting G = true.
Proof.
  intros [D x d].
  destruct (run_complete _ _ _ d) as (z & B & parsed & path).
  unfold check_pasting. rewrite parsed.
  change (match descend (dim K star) z B with Some _ => true | None => false end = true).
  now rewrite (descend_reaches _ _ _ _ path).
Qed.

End Parser.
