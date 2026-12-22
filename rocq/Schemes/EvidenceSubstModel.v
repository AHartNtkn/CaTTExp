(** * Substitution through evidence at consuming positions: a model

    A check of the design in [notes/rocq-evidence-substitution.md]: terms
    are compared by plain syntactic equality, and they carry evidence
    only at consuming positions, i.e. where the head's value reads the
    evidence: the cell argument of a (DES) head, the argument of a
    projection of a proof-relevant scheme (and, in the kernel, slots a
    head declares as consuming a proof-relevant mark). Everywhere else a
    mark premise met by evidence is justified in the derivation, not in
    the term, so a lift by evidence and a lift by judgment are the same
    term.

    Model syntax:
    - [Tm ::= var x | app h t t | des e t | pi m e t]: [des e t] is a
      (DES) head at [t] with evidence [e] that [t] is inv; [pi m e t] is
      the projection head of a proof-relevant scheme [m] at evidence [e].
    - [Ev ::= vmark x m | closed k | intro s e | node k t e]: [vmark x m]
      is (S-mark), the mark [m] of variable [x]; [closed k] is a closed
      fact stable under substitution (such as (COH-inv)); [intro s e] is
      introduction evidence with clause cell [s]; [node] stands for the
      other structural forms (dinv, dλ, dρ, conj, can, cert, …), whose
      leaves are again [vmark] or [closed].
    - A certified substitution is a pair [(σ, κ)]: terms for variables,
      and for each variable and mark the evidence that the entry meets
      the mark ([κ x m]; [closed]-style judgment evidence when the mark
      holds by the judgment). [κ] is derivation data: it changes a term
      only at consuming positions.

    Substitution is structural, except (i) [vmark x m ↦ κ x m] and (ii)
    [pi]: [piS m e u] is the clause cell [s] when [e] is [intro s _], and
    the head otherwise (spec §3.9: πᵢ at intro evidence is the recipe's
    cell), so a [pi] head at intro evidence is never formed.

    Proved:
    - [sub_comp]: [t[σ,κ][ρ,λ] = t[(σ,κ);(ρ,λ)]] and the same for
      evidence, for all terms and evidence;
    - [sub_id]: the identity certified substitution acts trivially on
      normal terms;
    - [no_redex]: substitution preserves normality;
    - [kappa_irrelevant]: on terms without consuming positions, the
      result does not depend on [κ] (in the model this holds by
      construction, since only [des]/[pi] carry evidence; there is no
      lift construct here);
    - [lambda_type], [lambda_type_var]: the type of λ at evidence keeps
      evidence only in the (DES) argument; at [t ↦ σ t] the [vmark] leaf
      becomes [κ t m] and the second occurrence is the bare [σ t].
    Certificate evidence is folded into [node]: the model's [piS]
    computes at [intro] only.

    Scope: untyped model syntax; the mark judgment, the derivation-level
    evidence and [check_ev] are not modelled here. *)

From Stdlib Require Import Arith Bool.

Inductive Tm : Type :=
| var (x : nat)
| app (h : nat) (t1 t2 : Tm)
| des (e : Ev) (t : Tm)
| pi (m : nat) (e : Ev) (t : Tm)
with Ev : Type :=
| vmark (x m : nat)
| closed (k : nat)
| intro (s : Tm) (e : Ev)
| node (k : nat) (t : Tm) (e : Ev).

Scheme Tm_ind2 := Induction for Tm Sort Prop
with Ev_ind2 := Induction for Ev Sort Prop.
Combined Scheme TmEv_ind from Tm_ind2, Ev_ind2.

(** Projection as a definition on evidence forms. *)
Definition piS (m : nat) (e : Ev) (u : Tm) : Tm :=
  match e with intro s _ => s | _ => pi m e u end.

Record CSub := { st : nat -> Tm; sk : nat -> nat -> Ev }.

Fixpoint tsub (t : Tm) (σ : CSub) : Tm :=
  match t with
  | var x => st σ x
  | app h t1 t2 => app h (tsub t1 σ) (tsub t2 σ)
  | des e t => des (esub e σ) (tsub t σ)
  | pi m e t => piS m (esub e σ) (tsub t σ)
  end
with esub (e : Ev) (σ : CSub) : Ev :=
  match e with
  | vmark x m => sk σ x m
  | closed k => closed k
  | intro s e => intro (tsub s σ) (esub e σ)
  | node k t e => node k (tsub t σ) (esub e σ)
  end.

Definition scomp (σ ρ : CSub) : CSub :=
  {| st := fun x => tsub (st σ x) ρ; sk := fun x m => esub (sk σ x m) ρ |}.

Lemma piS_sub m e u ρ : tsub (piS m e u) ρ = piS m (esub e ρ) (tsub u ρ).
Proof. destruct e; reflexivity. Qed.

Theorem sub_comp :
  (forall t σ ρ, tsub (tsub t σ) ρ = tsub t (scomp σ ρ)) /\
  (forall e σ ρ, esub (esub e σ) ρ = esub e (scomp σ ρ)).
Proof.
  apply TmEv_ind; intros; simpl; try reflexivity.
  - now rewrite H, H0.
  - now rewrite H, H0.
  - now rewrite piS_sub, H, H0.
  - now rewrite H, H0.
  - now rewrite H, H0.
Qed.

Definition idS : CSub := {| st := var; sk := vmark |}.

(** No [pi] head at intro evidence. *)
Fixpoint Normal (t : Tm) : Prop :=
  match t with
  | var _ => True
  | app _ t1 t2 => Normal t1 /\ Normal t2
  | des e u => NormalE e /\ Normal u
  | pi _ e u => NormalE e /\ Normal u /\ (forall s e', e <> intro s e')
  end
with NormalE (e : Ev) : Prop :=
  match e with
  | vmark _ _ | closed _ => True
  | intro s e => Normal s /\ NormalE e
  | node _ t e => Normal t /\ NormalE e
  end.

Theorem sub_id :
  (forall t, Normal t -> tsub t idS = t) /\ (forall e, NormalE e -> esub e idS = e).
Proof.
  apply TmEv_ind; simpl; intros; try reflexivity.
  - destruct H1; now rewrite H, H0.
  - destruct H1; now rewrite H, H0.
  - destruct H1 as [He [Hu Hn]]. rewrite H, H0 by assumption.
    destruct e; try reflexivity. exfalso; exact (Hn _ _ eq_refl).
  - destruct H1; now rewrite H, H0.
  - destruct H1; now rewrite H, H0.
Qed.

Lemma piS_normal m e u : NormalE e -> Normal u -> Normal (piS m e u).
Proof.
  intros He Hu. destruct e; simpl in *.
  - split; [exact I | split; [exact Hu | intros s e' H; discriminate]].
  - split; [exact I | split; [exact Hu | intros s e' H; discriminate]].
  - exact (proj1 He).
  - split; [exact He | split; [exact Hu | intros s e' H; discriminate]].
Qed.

Theorem no_redex :
  (forall t σ, (forall x, Normal (st σ x)) -> (forall x m, NormalE (sk σ x m)) ->
     Normal t -> Normal (tsub t σ)) /\
  (forall e σ, (forall x, Normal (st σ x)) -> (forall x m, NormalE (sk σ x m)) ->
     NormalE e -> NormalE (esub e σ)).
Proof.
  apply TmEv_ind; simpl; intros.
  - apply H.
  - destruct H3; split; auto.
  - destruct H3; split; auto.
  - destruct H3 as [He [Hu _]]. apply piS_normal; auto.
  - apply H0.
  - exact I.
  - destruct H3; split; auto.
  - destruct H3; split; auto.
Qed.

(** Terms without consuming positions: the evidence part of the
    substitution does not reach them. *)
Fixpoint NoConsume (t : Tm) : Prop :=
  match t with
  | var _ => True
  | app _ a b => NoConsume a /\ NoConsume b
  | des _ _ | pi _ _ _ => False
  end.

Lemma kappa_irrelevant t σ σ' :
  NoConsume t -> (forall x, st σ x = st σ' x) -> tsub t σ = tsub t σ'.
Proof.
  induction t using Tm_ind2 with (P0 := fun _ => True); simpl; intros; auto; try tauto.
  destruct H; now rewrite IHt1, IHt2.
Qed.

(** The type of λ at evidence, [des e t ; t]: the evidence sits only in
    the (DES) argument, and the second [t] is the bare term. *)
Example lambda_type (e : Ev) (t : Tm) (σ : CSub) :
  tsub (app 0 (des e t) t) σ = app 0 (des (esub e σ) (tsub t σ)) (tsub t σ).
Proof. reflexivity. Qed.

Example lambda_type_var (m : nat) (σ : CSub) :
  tsub (app 0 (des (vmark 0 m) (var 0)) (var 0)) σ =
  app 0 (des (sk σ 0 m) (st σ 0)) (st σ 0).
Proof. reflexivity. Qed.
