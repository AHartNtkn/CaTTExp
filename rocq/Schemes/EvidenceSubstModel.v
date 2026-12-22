(** * Substitution through stored evidence: a small model

    A check of the design in [notes/rocq-evidence-substitution.md], posed by the
    kernel thread: what substitution does to evidence when an argument
    meets its mark only by evidence, such that it commutes with
    composition of substitutions and needs no typing information.

    Model syntax (binary applications stand for heads with arguments):
    - [Tm ::= var x | app h t t | ev u m e | pi m t | evc u m e]:
      [ev u m e] is [u] together with evidence [e] that [u] carries mark
      (scheme) [m]; [pi m t] is a projection head of a proof-relevant
      scheme [m]; [evc u m e] is the comparison cell [ev u m e → u]
      (rule (EV-cmp)).
    - [Ev ::= jud | intro s e | node k t e]: [jud] is [!] (the mark holds
      by the mark judgment, which reads [ev] nodes at occurrences),
      [intro s e] is introduction evidence with clause cell [s] and its
      evidence, [node] stands for every other structural form (dinv, dλ,
      dρ, conj, cert, …).

    There is no evidence leaf that names a variable's mark: that is
    [jud], read at the occurrence. So substitution on evidence is purely
    structural, and a substitution is a plain map from variables to
    terms (the [Sub] type does not change). The one computing
    step is [pi]: [piS m u] reduces to the clause cell [s] when [u]'s
    evidence for [m] (through its [ev] nodes) is [intro s _], and keeps
    the head otherwise (spec §3.9: πᵢ at intro evidence is the recipe's
    cell).

    Proved: [sub_comp] — [t[σ][ρ] = t[σ ; ρ]] and [e[σ][ρ] = e[σ ; ρ]]
    for all terms and evidence; [sub_id] — [t[id] = t] on normal terms
    (on a [pi] redex it computes, which is the point); [no_redex] — substitution
    never produces a [pi] head at [intro] evidence, given none in the
    input and in the substitution's entries ([Normal]).

    Scope: a model of the syntax only, untyped and unchecked; the mark
    judgment's reading of [ev] nodes (monotonicity) and [check_ev] are
    not modelled here. *)

From Stdlib Require Import Arith Bool.

Inductive Tm : Type :=
| var (x : nat)
| app (h : nat) (t1 t2 : Tm)
| ev (u : Tm) (m : nat) (e : Ev)
| pi (m : nat) (t : Tm)
| evc (u : Tm) (m : nat) (e : Ev)   (* the comparison cell ev u m e → u *)
with Ev : Type :=
| jud
| intro (s : Tm) (e : Ev)
| node (k : nat) (t : Tm) (e : Ev).

(** The evidence a term carries for mark [m], through its [ev] nodes. *)
Fixpoint evOf (u : Tm) (m : nat) : option Ev :=
  match u with
  | ev u' m' e => if Nat.eqb m m' then Some e else evOf u' m
  | _ => None
  end.

(** Projection as a definition on evidence forms. *)
Definition piS (m : nat) (u : Tm) : Tm :=
  match evOf u m with Some (intro s _) => s | _ => pi m u end.

Definition Sub := nat -> Tm.

Fixpoint tsub (t : Tm) (σ : Sub) : Tm :=
  match t with
  | var x => σ x
  | app h t1 t2 => app h (tsub t1 σ) (tsub t2 σ)
  | ev u m e => ev (tsub u σ) m (esub e σ)
  | pi m t => piS m (tsub t σ)
  | evc u m e => evc (tsub u σ) m (esub e σ)
  end
with esub (e : Ev) (σ : Sub) : Ev :=
  match e with
  | jud => jud
  | intro s e => intro (tsub s σ) (esub e σ)
  | node k t e => node k (tsub t σ) (esub e σ)
  end.

Definition scomp (σ ρ : Sub) : Sub := fun x => tsub (σ x) ρ.

Lemma evOf_sub u m ρ e : evOf u m = Some e -> evOf (tsub u ρ) m = Some (esub e ρ).
Proof.
  induction u; simpl; try discriminate.
  destruct (Nat.eqb m m0); [intros [= <-]; reflexivity | exact IHu].
Qed.

Lemma piS_sub m u ρ : tsub (piS m u) ρ = piS m (tsub u ρ).
Proof.
  unfold piS at 1. destruct (evOf u m) as [e |] eqn:E.
  - destruct e as [| s e' | k t e'].
    + reflexivity.
    + unfold piS. rewrite (evOf_sub _ _ _ _ E). reflexivity.
    + reflexivity.
  - reflexivity.
Qed.

Scheme Tm_ind2 := Induction for Tm Sort Prop
with Ev_ind2 := Induction for Ev Sort Prop.
Combined Scheme TmEv_ind from Tm_ind2, Ev_ind2.

Theorem sub_comp :
  (forall t σ ρ, tsub (tsub t σ) ρ = tsub t (scomp σ ρ)) /\
  (forall e σ ρ, esub (esub e σ) ρ = esub e (scomp σ ρ)).
Proof.
  apply TmEv_ind; intros; simpl; try reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite piS_sub, H; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
  - rewrite H, H0; reflexivity.
Qed.

(** [pi] heads at [intro] evidence are never formed. *)
Fixpoint Normal (t : Tm) : Prop :=
  match t with
  | var _ => True
  | app _ t1 t2 => Normal t1 /\ Normal t2
  | ev u _ e => Normal u /\ NormalE e
  | pi m u => Normal u /\ (forall s e, evOf u m <> Some (intro s e))
  | evc u _ e => Normal u /\ NormalE e
  end
with NormalE (e : Ev) : Prop :=
  match e with
  | jud => True
  | intro s e => Normal s /\ NormalE e
  | node _ t e => Normal t /\ NormalE e
  end.

Lemma evOf_normal u m e : Normal u -> evOf u m = Some e -> NormalE e.
Proof.
  induction u; simpl; try discriminate.
  intros [Hu He]. destruct (Nat.eqb m m0); [intros [= <-]; exact He | apply IHu, Hu].
Qed.

Lemma piS_normal m u : Normal u -> Normal (piS m u).
Proof.
  intro Hu. unfold piS. destruct (evOf u m) as [e |] eqn:E.
  - destruct e as [| s e' | k t e'].
    + simpl. split; [exact Hu | rewrite E; discriminate].
    + exact (proj1 (evOf_normal _ _ _ Hu E)).
    + simpl. split; [exact Hu | rewrite E; discriminate].
  - simpl. split; [exact Hu | rewrite E; discriminate].
Qed.

Theorem no_redex :
  (forall t σ, (forall x, Normal (σ x)) -> Normal t -> Normal (tsub t σ)) /\
  (forall e σ, (forall x, Normal (σ x)) -> NormalE e -> NormalE (esub e σ)).
Proof.
  apply TmEv_ind; simpl; intros.
  - apply H.
  - destruct H2; split; auto.
  - destruct H2; split; auto.
  - apply piS_normal. destruct H1; auto.
  - destruct H2; split; auto.
  - exact I.
  - destruct H2; split; auto.
  - destruct H2; split; auto.
Qed.

(** The identity substitution, on normal terms. *)
Theorem sub_id :
  (forall t, Normal t -> tsub t var = t) /\
  (forall e, NormalE e -> esub e var = e).
Proof.
  apply TmEv_ind; simpl; intros; try reflexivity.
  - destruct H1; now rewrite H, H0.
  - destruct H1; now rewrite H, H0.
  - destruct H0 as [Hu Hn]. rewrite H by exact Hu. unfold piS.
    destruct (evOf t m) as [[| s e' | k t' e'] |] eqn:E; try reflexivity.
    exfalso; exact (Hn s e' eq_refl).
  - destruct H1; now rewrite H, H0.
  - destruct H1; now rewrite H, H0.
  - destruct H1; now rewrite H, H0.
Qed.
