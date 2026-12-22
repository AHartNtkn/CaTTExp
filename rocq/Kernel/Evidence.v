(* R6: the evidence layer of spec §3.7 and §3.9, as derivation data.

   Design: notes/rocq-evidence-substitution.md. Evidence certifies that a
   term has a mark. It sits in a term only at consuming positions (the
   (DES) cell argument, a projection of a proof-relevant scheme). Those
   positions are added to the syntax after R1b. Everywhere else it is
   derivation data, and this file defines that data.

   Leaves:
   - [e_vmark i m]: (S-mark), variable i has mark m;
   - [e_bang]: the judgment itself. It is stable under substitution only
     as a closed fact, e.g. at (COH-inv). Evidence for an open composite
     is written with [e_can] over [e_vmark] leaves.
   Forms (spec §3.7):
   - [e_intro s s' l r el er]: inv-intro, inv(t; s, s′, l, r; e_l, e_r),
     with left and right inverses s, s′ (linv := s, rinv := s′);
   - [e_can t es]: `can(coh[γ]; {i ↦ e_i})`, arguments of t upgraded by
     evidence;
   - [e_rel p e]: rel(p; e);
   - [e_dinvl], [e_dinvr], [e_dlam], [e_drho]: (DES) at evidence (the
     spec's dinv(e) split into its linv and rinv parts);
   - [e_conj th t eth e]: (S-conj);
   - [e_clock u v f e1 e2 e3 e4 ws succ ews]: (INV-clock), with the words
     W, the successor map σ as indices into W, and the evidence e_w;
   - [e_cert c s]: an instance of the named closed certificate c, along s
     (spec §9.2, a template family declared in the signature).

   Substitution acts on a pair (σ, κ). σ substitutes terms, and κ i m is
   the evidence that σ's entry i meets m. The only non-structural clause
   is [e_vmark i m ↦ κ i m].

   Certificates [Cert] collect the derivation-level evidence of a term,
   aligned with its tree; [c_none] is the empty certificate. Certificate
   substitution c[σ,κ] is not defined yet. [e_bang ↦ e_bang] is
   unconditional: that [!] is only used as a closed fact is the checker's
   condition, not the syntax's.

   Proved:
   - [ev_sub_assoc]: e[σ,κ][τ,λ] = e[σ;τ, κ;λ], for evidence scoped by
     σ's length;
   - [ev_sub_scoped]: substitution preserves scoping. *)

From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import Syntax Subst.
Import ListNotations.

Section Evidence.
Context {K : Type}.

Inductive Ev : Type :=
| e_vmark (i : nat) (m : mark)
| e_bang
| e_intro (s s' l r : Tm K) (el er : Ev)
| e_can (t : Tm K) (es : Evs)
| e_rel (p : Tm K) (e : Ev)
| e_dinvl (e : Ev)
| e_dinvr (e : Ev)
| e_dlam (e : Ev)
| e_drho (e : Ev)
| e_conj (th t : Tm K) (eth e : Ev)
| e_clock (u v f : Tm K) (e1 e2 e3 e4 : Ev) (ws : list (Tm K)) (succ : list nat) (ews : Evs)
| e_cert (c : K) (s : Sub K)
with Evs : Type :=
| e_nil
| e_cons (i : nat) (e : Ev) (rest : Evs).

Scheme Ev_ind2 := Induction for Ev Sort Prop
with Evs_ind2 := Induction for Evs Sort Prop.
Combined Scheme Ev_Evs_ind from Ev_ind2, Evs_ind2.

(* κ: evidence for each entry and mark. *)
Definition Kappa := nat -> mark -> Ev.

Fixpoint ev_sub (e : Ev) (s : Sub K) (k : Kappa) : Ev :=
  match e with
  | e_vmark i m => k i m
  | e_bang => e_bang
  | e_intro a a' l r el er =>
      e_intro (subst_tm K a s) (subst_tm K a' s) (subst_tm K l s) (subst_tm K r s)
              (ev_sub el s k) (ev_sub er s k)
  | e_can t es => e_can (subst_tm K t s) (evs_sub es s k)
  | e_rel p e => e_rel (subst_tm K p s) (ev_sub e s k)
  | e_dinvl e => e_dinvl (ev_sub e s k)
  | e_dinvr e => e_dinvr (ev_sub e s k)
  | e_dlam e => e_dlam (ev_sub e s k)
  | e_drho e => e_drho (ev_sub e s k)
  | e_conj th t eth e => e_conj (subst_tm K th s) (subst_tm K t s) (ev_sub eth s k) (ev_sub e s k)
  | e_clock u v f e1 e2 e3 e4 ws succ ews =>
      e_clock (subst_tm K u s) (subst_tm K v s) (subst_tm K f s)
              (ev_sub e1 s k) (ev_sub e2 s k) (ev_sub e3 s k) (ev_sub e4 s k)
              (map (fun w => subst_tm K w s) ws) succ (evs_sub ews s k)
  | e_cert c r => e_cert c (compose K r s)
  end
with evs_sub (es : Evs) (s : Sub K) (k : Kappa) : Evs :=
  match es with
  | e_nil => e_nil
  | e_cons i e rest => e_cons i (ev_sub e s k) (evs_sub rest s k)
  end.

Definition kappa_comp (k : Kappa) (t : Sub K) (l : Kappa) : Kappa :=
  fun i m => ev_sub (k i m) t l.

Fixpoint ev_scoped (n : nat) (e : Ev) : Prop :=
  match e with
  | e_vmark i _ => i < n
  | e_bang => True
  | e_intro a a' l r el er => scoped_tm n a /\ scoped_tm n a' /\ scoped_tm n l /\ scoped_tm n r /\
      ev_scoped n el /\ ev_scoped n er
  | e_can t es => scoped_tm n t /\ evs_scoped n es
  | e_rel p e => scoped_tm n p /\ ev_scoped n e
  | e_dinvl e | e_dinvr e | e_dlam e | e_drho e => ev_scoped n e
  | e_conj th t eth e => scoped_tm n th /\ scoped_tm n t /\ ev_scoped n eth /\ ev_scoped n e
  | e_clock u v f e1 e2 e3 e4 ws _ ews =>
      scoped_tm n u /\ scoped_tm n v /\ scoped_tm n f /\
      ev_scoped n e1 /\ ev_scoped n e2 /\ ev_scoped n e3 /\ ev_scoped n e4 /\
      Forall (scoped_tm n) ws /\ evs_scoped n ews
  | e_cert _ r => scoped_sub n r
  end
with evs_scoped (n : nat) (es : Evs) : Prop :=
  match es with
  | e_nil => True
  | e_cons _ e rest => ev_scoped n e /\ evs_scoped n rest
  end.

Theorem ev_sub_assoc (s t : Sub K) (k l : Kappa) :
  (forall e, ev_scoped (sub_len K s) e ->
     ev_sub (ev_sub e s k) t l = ev_sub e (compose K s t) (kappa_comp k t l)) /\
  (forall es, evs_scoped (sub_len K s) es ->
     evs_sub (evs_sub es s k) t l = evs_sub es (compose K s t) (kappa_comp k t l)).
Proof.
  apply Ev_Evs_ind; cbn [ev_sub evs_sub ev_scoped evs_scoped]; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat (rewrite subst_tm_assoc by assumption); try (rewrite compose_assoc by assumption);
    repeat match goal with
           | H : ev_scoped _ ?e -> _, H' : ev_scoped _ ?e |- _ => rewrite (H H'); clear H
           | H : evs_scoped _ ?e -> _, H' : evs_scoped _ ?e |- _ => rewrite (H H'); clear H
           end;
    try reflexivity.
  (* clock: the words *)
  f_equal. rewrite map_map. apply map_ext_in. intros w inw. apply subst_tm_assoc.
  match goal with H : Forall _ _ |- _ => rewrite Forall_forall in H; now apply H end.
Qed.

Theorem ev_sub_scoped n (s : Sub K) (k : Kappa) :
  scoped_sub n s -> (forall i m, ev_scoped n (k i m)) ->
  (forall e, ev_scoped (sub_len K s) e -> ev_scoped n (ev_sub e s k)) /\
  (forall es, evs_scoped (sub_len K s) es -> evs_scoped n (evs_sub es s k)).
Proof.
  intros s_ok k_ok.
  destruct (subst_scoped n s s_ok) as [_ [tm_ok [_ sub_ok]]].
  apply Ev_Evs_ind; cbn [ev_sub evs_sub ev_scoped evs_scoped]; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; auto.
  rewrite Forall_forall in *. intros w inw. apply in_map_iff in inw.
  destruct inw as [w0 [<- inw0]]. auto.
Qed.

(* Certificates: the derivation-level evidence of a whole term, aligned
   with its tree. At a coherence or former node, [here] gives evidence for
   the mark requirements of its substitution, as (entry, mark, evidence);
   [args] are the certificates of the substitution's entries, in order,
   and [prems] those of the former's term premises. The empty certificate
   [c_none] stands for "every mark by the judgment"; the term-only checker
   is the checker at [c_none]. *)
Inductive Cert : Type :=
| c_none
| c_node (here : list (nat * mark * Ev)) (args : list Cert) (prems : list Cert).

(* The κ that a certificate's [here] gives, with [e_bang] where it is silent. *)
Fixpoint kappa_of (here : list (nat * mark * Ev)) : Kappa :=
  match here with
  | [] => fun _ _ => e_bang
  | (j, m', e) :: rest => fun i m =>
      if andb (Nat.eqb i j) (mark_eqb m m') then e else kappa_of rest i m
  end.

End Evidence.
