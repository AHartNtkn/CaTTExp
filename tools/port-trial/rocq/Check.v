(* The certified checker: PastingCheck.agda, CheckWith.agda, Completeness.agda *)
From Stdlib Require Import NArith List Bool Lia.
From CaTT Require Import Syntax Typing.
Open Scope N_scope.

Section Check.
Context (S : Sig) (side : ctx S -> ty S -> tm S -> tm S -> bool).

Fixpoint descend n x (A : ty S) : option (N * ty S) :=
  if dim A =? n then Some (x, A) else
  match A with arr A (var _) (var y) => descend n y A | _ => None end.

Fixpoint run (G : ctx S) : option (N * ty S) := match G with
  | ext emp star => Some (0, star)
  | ext (ext G A) B =>
      match run G with None => None | Some (x, A0) =>
      match descend (dim A) x A0 with None => None | Some (y, A') =>
      if eqty S A' A && eqty S (arr A (var y) (var (len G))) B
      then Some (N.succ (len G), B) else None end end
  | _ => None end.
Definition checkPs G := match run G with
  | Some (x, A) => match descend 0 x A with Some _ => true | None => false end
  | None => false end.

Fixpoint checkCtx (G : ctx S) : bool := match G with
  | emp => true | ext G A => checkCtx G && checkTy G A end
with checkTy (G : ctx S) (A : ty S) {struct A} : bool := match A with
  | star => true
  | arr A t u => match inferTm G t, inferTm G u with
      | Some B, Some C => eqty S B A && eqty S C A | _, _ => false end end
with inferTm (G : ctx S) (t : tm S) {struct t} : option (ty S) := match t with
  | var i => lookup G i
  | coh D (arr A t u as B) s =>
      if checkPs D && checkCtx D && checkTy D B && side D A t u && checkSub G s D
      then Some (sbty B s) else None
  | coh _ star _ => None
  | cst k => if kvalid S k then Some (kty S k) else None end
with checkSub (G : ctx S) (s : sub S) (D : ctx S) {struct s} : bool := match s, D with
  | snil, emp => true
  | scons s t, ext D A => checkSub G s D &&
      match inferTm G t with Some B => eqty S B (sbty A s) | None => false end
  | _, _ => false end.
Definition check G t A := checkCtx G && match inferTm G t with Some B => eqty S B A | None => false end.

Ltac inv H := inversion H; subst; clear H.
Ltac btrue := repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
  | H : (if ?b then _ else _) = Some _ |- _ => destruct b eqn:?; [|discriminate]
  | H : match ?b with Some _ => _ | None => _ end = _ |- _ => destruct b eqn:?; [|discriminate]
  | H : eqty S _ _ = true |- _ => apply eqty_ok in H
  | H : Some _ = Some _ |- _ => inv H
  | p : (_ * _)%type |- _ => destruct p end.

(* Pasting contexts: soundness, by induction on G two entries at a time. *)
Lemma descend_eq n x A : descend n x A = if dim A =? n then Some (x, A) else
  match A with arr A (var _) (var y) => descend n y A | _ => None end.
Proof. destruct A; reflexivity. Qed.
Lemma descend_sound n G A : forall x y B, psx S G x A -> descend n x A = Some (y, B) ->
  psx S G y B /\ dim B = n.
Proof.
  induction A as [|A IHA t _ u _| | | | | | | ] using ty_mi with (P0 := fun _ => True) (P1 := fun _ => True) (P2 := fun _ => True); auto;
    intros x y B h e; rewrite descend_eq in e;
    match type of e with (if ?a =? ?b then _ else _) = _ => destruct (N.eqb_spec a b) end;
    try (inv e; now auto).
  destruct t, u; try discriminate.
  exact (IHA _ _ _ (psd _ _ _ _ _ _ h) e).
Qed.

Lemma ctx_ind2 (P : ctx S -> Prop) : P emp -> (forall A, P (ext emp A)) ->
  (forall G A B, P G -> P (ext (ext G A) B)) -> forall G, P G.
Proof.
  intros a b c. fix IH 1. intros [|[|G A] B]; [exact a|exact (b B)|exact (c G A B (IH G))].
Qed.

Lemma run_sound G : forall x A, run G = Some (x, A) -> psx S G x A.
Proof.
  induction G as [|A|G A B IH] using ctx_ind2; intros x C e; try discriminate.
  - destruct A; inv e. constructor.
  - cbn -[eqty] in e. btrue. subst. destruct (descend_sound _ _ _ _ _ _ (IH _ _ eq_refl) Heqo0).
    now apply pse.
Qed.
Lemma checkPs_sound G : checkPs G = true -> ps S G.
Proof.
  unfold checkPs. intro e. btrue. destruct (descend_sound _ _ _ _ _ _ (run_sound _ _ _ Heqo) Heqo0).
  exists n0. destruct t0; [auto|simpl in *; lia].
Qed.

(* ... and completeness: the dangling cell of any derivation is reached by psd steps. *)
Inductive reach : N -> ty S -> N -> ty S -> Prop :=
| r_here x A : reach x A x A
| r_down f A x y z C : reach y A z C -> reach f (arr A (var x) (var y)) z C.
Lemma reach_snoc x0 A0 f A x y : reach x0 A0 f (arr A (var x) (var y)) -> reach x0 A0 y A.
Proof. remember (arr A (var x) (var y)) as B. induction 1; subst; repeat constructor; auto. Qed.
Lemma reach_dim x A z C : reach x A z C -> dim C <= dim A.
Proof. induction 1; simpl; lia. Qed.
Lemma descend_reach x A z C : reach x A z C -> descend (dim C) x A = Some (z, C).
Proof.
  induction 1; rewrite descend_eq; [now rewrite N.eqb_refl|].
  cbn [dim]. pose proof (reach_dim _ _ _ _ H). destruct (N.eqb_spec (N.succ (dim A)) (dim C)); [exfalso; lia|auto].
Qed.
Lemma run_complete G x A : psx S G x A -> exists x0 A0, run G = Some (x0, A0) /\ reach x0 A0 x A.
Proof.
  induction 1.
  - repeat econstructor.
  - destruct IHpsx as (x0 & A0 & e & r). cbn -[eqty]. rewrite e, (descend_reach _ _ _ _ r).
    rewrite !(proj2 (eqty_ok S _ _) eq_refl). repeat econstructor.
  - destruct IHpsx as (x0 & A0 & e & r). exists x0, A0. split; [exact e|]. now apply reach_snoc in r.
Qed.
Lemma checkPs_complete G : ps S G -> checkPs G = true.
Proof.
  intros [x h]. destruct (run_complete _ _ _ h) as (x0 & A0 & e & r).
  unfold checkPs. rewrite e. now rewrite (descend_reach _ _ _ _ r : descend 0 _ _ = _).
Qed.

Local Abbreviation wfctx := (wfctx S side). Local Abbreviation wfty := (wfty S side).
Local Abbreviation wftm := (wftm S side). Local Abbreviation wfsub := (wfsub S side).

Lemma check_sound :
  (forall A G, wfctx G -> checkTy G A = true -> wfty G A) /\
  (forall t G A, wfctx G -> inferTm G t = Some A -> wftm G t A) /\
  (forall G, checkCtx G = true -> wfctx G) /\
  (forall s G D, wfctx G -> checkSub G s D = true -> wfsub G s D).
Proof.
  apply syn_mi; try (now constructor).
  - simpl; intros. btrue. subst. constructor; auto.
  - intros D ID [|A t u] IA s Is G B w e; [discriminate|]. cbn -[checkTy sbty] in e. btrue. constructor; auto using checkPs_sound.
  - simpl; intros. btrue. now constructor.
  - simpl; intros. btrue. constructor; auto.
  - simpl; intros G [|] w e; [now constructor|discriminate].
  - simpl; intros s Is t It G [|D A] w e; [discriminate|]. btrue. subst. constructor; auto.
Qed.
Theorem check_ok G t A : check G t A = true -> wfctx G /\ wftm G t A.
Proof. unfold check. intro e. btrue. subst. split; apply check_sound; auto; now apply check_sound. Qed.

Lemma check_complete :
  (forall G, wfctx G -> checkCtx G = true) /\ (forall G A, wfty G A -> checkTy G A = true) /\
  (forall G t A, wftm G t A -> inferTm G t = Some A) /\
  (forall G s D, wfsub G s D -> checkSub G s D = true).
Proof.
  apply wf_mi; intros; auto; cbn -[checkTy sbty] in *;
    repeat match goal with H : _ = _ |- _ => rewrite H; clear H end;
    rewrite ?checkPs_complete by auto; rewrite ?(proj2 (eqty_ok S _ _) eq_refl); auto.
  cbn. rewrite H0, H2. now rewrite ?(proj2 (eqty_ok S _ _) eq_refl).
Qed.
Theorem check_iff G t A : check G t A = true <-> wfctx G /\ wftm G t A.
Proof.
  split; [apply check_ok|]. intros [w h]. unfold check.
  rewrite (proj1 check_complete _ w), (proj1 (proj2 (proj2 check_complete)) _ _ _ h). now apply eqty_ok.
Qed.
End Check.
