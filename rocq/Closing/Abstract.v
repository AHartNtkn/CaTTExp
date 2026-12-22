From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Subst Kernel.Rules.
Import ListNotations.

(* Canonical choice of declarations (notes/port-scope.md, R11;
   notes/conjectures/closed-binder-declaration-choice.md, lemma L1).

   A body is a term over n ambient variables followed by m bound ones (de
   Bruijn levels: the bound ones are n, ..., n + m - 1). Its *maximal ambient
   subterms* are the subterms that mention no bound variable and are the body
   itself or have a parent that does. Constants, and coherences and formers
   with no arguments, mention no variable and so become parameters too. The
   data of a coherence (its context and type) and the index of a former are
   closed and are not entered. [pat] replaces each of them, in order, by a fresh parameter and
   moves the bound variables after the parameters; [ambient] lists the
   replaced subterms.

   Proved here, for every body:
   - [abstract_instance]: the pattern at (the ambient subterms, then the bound
     variables) is the body again, for any total parameter count c at least
     the number of ambient subterms;
   - [abstract_commutes]: substituting the ambient variables, and leaving the
     bound ones alone, does not change the pattern, and substitutes the list.

   This is the part of L1 that does not involve typing: every occurrence gets
   its own parameter. Sharing parameters by the most general unifier of the
   typing equations, and the parameters' types, are not here yet. *)

Section Abstract.
Context {K : Type}.

Local Abbreviation subst := (subst_tm K).
Local Abbreviation comp := (compose K).

(* A substitution given by a function on levels. *)
Fixpoint table (f : nat -> Tm K) (n : nat) : Sub K :=
  match n with 0 => sub_empty | S n => sub_extend (table f n) (f n) end.

Lemma table_len f n : sub_len K (table f n) = n.
Proof. induction n; cbn; congruence. Qed.

Lemma table_lookup f n i : i < n -> sub_lookup K (table f n) i = f i.
Proof.
  induction n as [|n IH]; cbn [table sub_lookup]; [lia|].
  rewrite table_len. intros lt.
  destruct (Nat.eqb i n) eqn:test.
  - apply Nat.eqb_eq in test. now subst.
  - apply Nat.eqb_neq in test. apply IH. lia.
Qed.

(* The pattern, with the parameters numbered from k on, and c parameters in
   all. Returns the next free parameter. *)
Fixpoint pat (n c : nat) (t : Tm K) (k : nat) {struct t} : Tm K * nat :=
  if tm_scoped n t then (var k, S k) else
  match t with
  | var i => (var (c + (i - n)), k)
  | coh D A s => let (s', k') := pat_sub n c s k in (coh D A s', k')
  | former f ix s => let (s', k') := pat_sub n c s k in (former f ix s', k')
  | cst x => (cst x, k)            (* unreachable: a constant is ambient *)
  end
with pat_sub (n c : nat) (s : Sub K) (k : nat) {struct s} : Sub K * nat :=
  match s with
  | sub_empty => (sub_empty, k)
  | sub_extend r t =>
      let (r', k1) := pat_sub n c r k in
      let (t', k2) := pat n c t k1 in
      (sub_extend r' t', k2)
  end.

Fixpoint ambient (n : nat) (t : Tm K) {struct t} : list (Tm K) :=
  if tm_scoped n t then [t] else
  match t with
  | var _ | cst _ => []
  | coh _ _ s | former _ _ s => ambient_sub n s
  end
with ambient_sub (n : nat) (s : Sub K) {struct s} : list (Tm K) :=
  match s with
  | sub_empty => []
  | sub_extend r t => ambient_sub n r ++ ambient n t
  end.

Lemma tm_scoped_spec n (t : Tm K) : tm_scoped n t = true <-> scoped_tm n t.
Proof. exact (proj1 (proj2 (scope_test n)) t). Qed.
Lemma sub_scoped_spec n (s : Sub K) : sub_scoped n s = true <-> scoped_sub n s.
Proof. exact (proj2 (proj2 (proj2 (scope_test n))) s). Qed.

(* ------------------------------------------------------------------ *)
(* The pattern counts its parameters. *)

Lemma pat_count n c :
  (forall A : Ty K, True) /\
  (forall t k, snd (pat n c t k) = k + length (ambient n t)) /\
  (forall G : Ctx K, True) /\
  (forall s k, snd (pat_sub n c s k) = k + length (ambient_sub n s)).
Proof.
  apply syntax_ind; intros; auto; cbn [pat ambient pat_sub ambient_sub].
  - destruct (tm_scoped n (var i)); cbn; lia.
  - destruct (tm_scoped n (coh G A s)); [cbn; lia|].
    specialize (H1 k). destruct (pat_sub n c s k). cbn in *. exact H1.
  - destruct (tm_scoped n (cst k)) eqn:e; [cbn; lia|]. discriminate.
  - destruct (tm_scoped n (former k ix s)); [cbn; lia|].
    specialize (H k0). destruct (pat_sub n c s k0). cbn in *. exact H.
  - specialize (H k). destruct (pat_sub n c s k) as [r' k1] eqn:e1.
    specialize (H0 k1). destruct (pat n c t k1) as [t' k2] eqn:e2. cbn in *.
    rewrite length_app. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* The pattern instantiated at the ambient subterms and the bound variables
   is the body. The instance [inst] sends parameter k + j to the j-th
   ambient subterm (counting from [k]) and c + j to the bound variable
   n + j. *)

Definition inst (n c m : nat) (args : nat -> Tm K) : Sub K :=
  table (fun i => if Nat.ltb i c then args i else var (n + (i - c))) (c + m).

Lemma inst_param n c m args i : i < c -> sub_lookup K (inst n c m args) i = args i.
Proof.
  intros lt. unfold inst. rewrite table_lookup by lia.
  now rewrite (proj2 (Nat.ltb_lt i c) lt).
Qed.

Lemma inst_bound n c m args i : c <= i < c + m -> sub_lookup K (inst n c m args) i = var (n + (i - c)).
Proof.
  intros [le lt]. unfold inst. rewrite table_lookup by lia.
  destruct (Nat.ltb i c) eqn:e; [apply Nat.ltb_lt in e; lia|reflexivity].
Qed.

(* [args] agrees with the ambient list from position k on. *)
Definition agrees (args : nat -> Tm K) (k : nat) (l : list (Tm K)) :=
  forall j, j < length l -> args (k + j) = nth j l (var 0).

Lemma agrees_app args k l l' :
  agrees args k (l ++ l') -> agrees args k l /\ agrees args (k + length l) l'.
Proof.
  intros a. split.
  - intros j lt. rewrite (a j) by (rewrite length_app; lia). now rewrite app_nth1.
  - intros j lt. rewrite <- Nat.add_assoc, (a (length l + j)) by (rewrite length_app; lia).
    rewrite app_nth2 by lia. f_equal. lia.
Qed.

Lemma abstract_instance n c m args :
  (forall A : Ty K, True) /\
  (forall t k, scoped_tm (n + m) t -> agrees args k (ambient n t) ->
     k + length (ambient n t) <= c ->
     subst (fst (pat n c t k)) (inst n c m args) = t) /\
  (forall G : Ctx K, True) /\
  (forall s k, scoped_sub (n + m) s -> agrees args k (ambient_sub n s) ->
     k + length (ambient_sub n s) <= c ->
     comp (fst (pat_sub n c s k)) (inst n c m args) = s).
Proof.
  apply syntax_ind; intros; auto.
  - (* var *)
    cbn [pat ambient] in *. destruct (tm_scoped n (@var K i)) eqn:sc; cbn in *.
    + rewrite inst_param by lia. pose proof (H0 0 ltac:(cbn; lia)) as h. rewrite Nat.add_0_r in h. rewrite h. reflexivity.
    + assert (ge : n <= i) by (cbn in sc; apply Nat.ltb_ge; exact sc).
      rewrite inst_bound by lia. f_equal. lia.
  - (* coh *)
    cbn [pat ambient] in *. destruct (tm_scoped n (coh G A s)) eqn:sc; cbn in *.
    + rewrite inst_param by lia. pose proof (H3 0 ltac:(cbn; lia)) as h. rewrite Nat.add_0_r in h. rewrite h. reflexivity.
    + specialize (H1 k H2 H3 H4). destruct (pat_sub n c s k). cbn in *. now f_equal.
  - (* cst *)
    cbn [pat ambient] in *. destruct (tm_scoped n (cst k)) eqn:sc; cbn in *.
    + rewrite inst_param by lia. pose proof (H0 0 ltac:(cbn; lia)) as h. rewrite Nat.add_0_r in h. rewrite h. reflexivity.
    + reflexivity.
  - (* former *)
    cbn [pat ambient] in *. destruct (tm_scoped n (former k ix s)) eqn:sc; cbn in *.
    + rewrite inst_param by lia. pose proof (H1 0 ltac:(cbn; lia)) as h. rewrite Nat.add_0_r in h. rewrite h. reflexivity.
    + specialize (H k0 H0 H1 H2). destruct (pat_sub n c s k0). cbn in *. now f_equal.
  - (* sub_extend *)
    cbn [pat_sub ambient_sub scoped_sub] in *. destruct H1 as [s_ok t_ok].
    apply agrees_app in H2 as [a1 a2]. rewrite length_app in H3.
    pose proof (proj1 (proj2 (pat_count n c)) t) as ct.
    pose proof (proj2 (proj2 (proj2 (pat_count n c))) s k) as cs.
    destruct (pat_sub n c s k) as [r' k1] eqn:e1. cbn in cs. subst k1.
    specialize (H k s_ok a1 ltac:(lia)). rewrite e1 in H. cbn in H.
    specialize (H0 (k + length (ambient_sub n s)) t_ok a2 ltac:(lia)).
    destruct (pat n c t (k + length (ambient_sub n s))) as [t' k2]. cbn in *.
    now f_equal.
Qed.

(* ------------------------------------------------------------------ *)
(* Substituting the ambient variables. tau sends the n ambient variables to
   terms over n' variables; [lift] extends it by the bound variables. *)

Definition lift (tau : Sub K) (n n' m : nat) : Sub K :=
  table (fun i => if Nat.ltb i n then sub_lookup K tau i else var (n' + (i - n))) (n + m).

Section Lift.
Context (tau : Sub K) (n n' m : nat).
Hypothesis tau_len : sub_len K tau = n.
Hypothesis tau_ok : scoped_sub n' tau.

Lemma lift_ambient i : i < n -> sub_lookup K (lift tau n n' m) i = sub_lookup K tau i.
Proof.
  intros lt. unfold lift. rewrite table_lookup by lia. now rewrite (proj2 (Nat.ltb_lt i n) lt).
Qed.

Lemma lift_bound i : n <= i < n + m -> sub_lookup K (lift tau n n' m) i = var (n' + (i - n)).
Proof.
  intros [le lt]. unfold lift. rewrite table_lookup by lia.
  destruct (Nat.ltb i n) eqn:e; [apply Nat.ltb_lt in e; lia|reflexivity].
Qed.

(* On an ambient term the lift is tau, and the result is ambient again. *)
Lemma lift_on_ambient :
  (forall A : Ty K, True) /\
  (forall t, scoped_tm n t -> subst t (lift tau n n' m) = subst t tau) /\
  (forall G : Ctx K, True) /\
  (forall s, scoped_sub n s -> comp s (lift tau n n' m) = comp s tau).
Proof.
  apply syntax_ind; intros; auto; cbn [subst_tm compose scoped_tm scoped_sub] in *.
  - now apply lift_ambient.
  - f_equal. auto.
  - f_equal. auto.
  - destruct H1. f_equal; auto.
Qed.

Lemma ambient_stays t : scoped_tm n t -> scoped_tm n' (subst t tau).
Proof.
  intros ok. apply (proj1 (proj2 (subst_scoped n' tau tau_ok))). now rewrite tau_len.
Qed.

(* A term with a bound variable keeps one. *)
Lemma bound_stays :
  (forall A : Ty K, True) /\
  (forall t, scoped_tm (n + m) t -> ~ scoped_tm n t -> ~ scoped_tm n' (subst t (lift tau n n' m))) /\
  (forall G : Ctx K, True) /\
  (forall s, scoped_sub (n + m) s -> ~ scoped_sub n s -> ~ scoped_sub n' (comp s (lift tau n n' m))).
Proof.
  apply syntax_ind; intros; cbn [subst_tm compose scoped_tm scoped_sub] in *; try tauto.
  rewrite lift_bound by lia. cbn [scoped_tm]. lia.
Qed.

Lemma not_scoped_false (t : Tm K) n0 : ~ scoped_tm n0 t -> tm_scoped n0 t = false.
Proof. intros ns. apply Bool.not_true_iff_false. now rewrite tm_scoped_spec. Qed.

Lemma pat_top n0 c (t : Tm K) k : tm_scoped n0 t = true -> pat n0 c t k = (var k, S k).
Proof. destruct t; cbn [pat]; intros ->; reflexivity. Qed.

Lemma ambient_top n0 (t : Tm K) : tm_scoped n0 t = true -> ambient n0 t = [t].
Proof. destruct t; cbn [ambient]; intros ->; reflexivity. Qed.

(* Lemma L1 without sharing: substituting the ambient variables changes
   neither the pattern nor the number of parameters, and substitutes the
   ambient subterms. *)
Theorem abstract_commutes c :
  (forall A : Ty K, True) /\
  (forall t k, scoped_tm (n + m) t ->
     pat n' c (subst t (lift tau n n' m)) k = pat n c t k /\
     ambient n' (subst t (lift tau n n' m)) = map (fun u => subst u tau) (ambient n t)) /\
  (forall G : Ctx K, True) /\
  (forall s k, scoped_sub (n + m) s ->
     pat_sub n' c (comp s (lift tau n n' m)) k = pat_sub n c s k /\
     ambient_sub n' (comp s (lift tau n n' m)) = map (fun u => subst u tau) (ambient_sub n s)).
Proof.
  pose proof lift_on_ambient as (_ & on_tm & _ & _).
  pose proof bound_stays as (_ & bs_tm & _ & _).
  assert (top : forall t k, scoped_tm n t ->
    pat n' c (subst t (lift tau n n' m)) k = pat n c t k /\
    ambient n' (subst t (lift tau n n' m)) = map (fun u => subst u tau) (ambient n t)).
  { intros t k amb. rewrite (on_tm t amb).
    assert (e1 : tm_scoped n t = true) by now apply tm_scoped_spec.
    assert (e2 : tm_scoped n' (subst t tau) = true) by (apply tm_scoped_spec; now apply ambient_stays).
    rewrite (pat_top _ _ _ _ e1), (pat_top _ _ _ _ e2), (ambient_top _ _ e1), (ambient_top _ _ e2).
    split; reflexivity. }
  apply syntax_ind; intros; auto.
  - (* var *)
    destruct (tm_scoped n (@var K i)) eqn:sc; [apply top; now apply tm_scoped_spec|].
    cbn [scoped_tm] in H. apply Bool.not_true_iff_false in sc. rewrite tm_scoped_spec in sc.
    cbn [scoped_tm] in sc. cbn [subst_tm]. rewrite lift_bound by lia.
    assert (e : @tm_scoped K n' (var (n' + (i - n))) = false) by (cbn; apply Nat.ltb_ge; lia).
    cbn [pat ambient]. rewrite e. cbn [scoped_tm tm_scoped].
    rewrite (proj2 (Nat.ltb_ge i n)) by lia. split; [f_equal; f_equal; lia|reflexivity].
  - (* coh *)
    destruct (tm_scoped n (coh G A s)) eqn:sc; [apply top; now apply tm_scoped_spec|].
    assert (ns : ~ scoped_tm n (coh G A s)) by (rewrite <- tm_scoped_spec; congruence).
    pose proof (not_scoped_false _ _ (bs_tm _ H2 ns)) as e. cbn [subst_tm] in e |- *.
    cbn [pat ambient]. rewrite e, sc. cbn [scoped_tm] in H2.
    destruct (H1 k H2) as [p a]. rewrite p, a. split; reflexivity.
  - (* former *)
    destruct (tm_scoped n (former k ix s)) eqn:sc; [apply top; now apply tm_scoped_spec|].
    assert (ns : ~ scoped_tm n (former k ix s)) by (rewrite <- tm_scoped_spec; congruence).
    pose proof (not_scoped_false _ _ (bs_tm _ H0 ns)) as e. cbn [subst_tm] in e |- *.
    cbn [pat ambient]. rewrite e, sc. cbn [scoped_tm] in H0.
    destruct (H k0 H0) as [p a]. rewrite p, a. split; reflexivity.
  - (* sub_extend *)
    cbn [scoped_sub] in H1. destruct H1 as [s_ok t_ok]. cbn [compose pat_sub ambient_sub].
    destruct (H k s_ok) as [p1 a1]. rewrite p1.
    destruct (pat_sub n c s k) as [r' k1].
    destruct (H0 k1 t_ok) as [p2 a2]. rewrite p2, a1, a2, map_app. split; reflexivity.
Qed.
End Lift.
End Abstract.
