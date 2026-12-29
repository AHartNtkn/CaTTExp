(* Scope of the carrier and fibration identity components. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import NamedScope RuleWidths ScopeTraversal ScopeReflection.
Import ListNotations.

Definition self_pull_display_scope :=
  forall n E X p, scoped_tm n E -> scoped_tm n X -> scoped_tm n p ->
    scoped_tm n (fst (self_pull E X p)) /\ scoped_tm n (snd (self_pull E X p)).

Local Lemma swap_one_scope n E X p :
  scoped_tm n E -> scoped_tm n X -> scoped_tm n p -> scoped_tm n (swap_one E X p).
Proof.
  intros E_scope X_scope p_scope.
  assert (template : scoped_tm 3 (swap_one (var 0) (var 1) (var 2))).
  { apply check_tm_scope_sound. vm_compute. reflexivity. }
  destruct template as [context [annotation _]].
  exact (conj context (conj annotation (conj p_scope (conj X_scope (conj E_scope I))))).
Qed.

Lemma scoped_args_nth_default n s i fallback :
  scoped_args n s -> i < length s -> scoped_tm n (nth i s fallback).
Proof.
  intros args bound. pose proof (scoped_args_nth n s i args bound) as scoped.
  unfold at_ in scoped. now rewrite (nth_indep s (var (i - length s)) fallback bound) in scoped.
Qed.

Lemma identity_carrier_scope n d es j σ ones :
  length σ = total entry_size (carrier :: es) -> scoped_args n σ ->
  scoped_tm n (one_comp d es carrier j σ ones).
Proof.
  intros width args. apply id_ob_scope, scoped_args_nth_default; [exact args|].
  rewrite width. cbn [total entry_size]. lia.
Qed.

Lemma top_el_carrier m v s es {bz} :
  all_entries m [] [] bz (el v s :: es) ->
  (exists tail, es = carrier :: tail) \/ (exists B tail, es = proj B :: carrier :: tail).
Proof.
  intros placed. inversion placed as [|? ? ? ? ? ? preceding head]; subst.
  inversion head; subst.
  destruct es as [|e es]; [contradiction|].
  destruct e; cbn in *; try contradiction.
  - left. now exists es.
  - inversion preceding as [|? ? ? ? ? ? _ projection]; subst.
    inversion projection; subst. right. do 2 eexists. reflexivity.
Qed.

Lemma el_structure_args_scope n m v s es σ {bz} :
  all_entries m [] [] bz (el v s :: es) ->
  length σ = total entry_size (el v s :: es) -> scoped_args n σ ->
  let '(X,E,p) := el_at es σ in scoped_tm n X /\ scoped_tm n E /\ scoped_tm n p.
Proof.
  intros placed width args.
  destruct (top_el_carrier m v s es placed) as [[tail ->]|[B [tail ->]]].
  all: cbn [el_at fib_size Nat.add Nat.sub total entry_size] in *.
  all: repeat split; apply scoped_args_nth_default; [exact args|lia|exact args|lia|exact args|lia].
Qed.

Theorem identity_el_scope (self_scope : self_pull_display_scope) n m d v s es j σ ones {bz} :
  all_entries m [] [] bz (el v s :: es) ->
  length σ = total entry_size (el v s :: es) -> scoped_args n σ ->
  scoped_tm n (one_comp d es (el v s) j σ ones).
Proof.
  intros placed width args.
  pose proof (el_structure_args_scope n m v s es σ placed width args) as scoped.
  unfold one_comp. destruct (el_at es σ) as [[X E] p].
  destruct scoped as (X_scope & E_scope & p_scope).
  destruct j as [|[|[|j]]].
  - now apply id_ob_scope.
  - now apply swap_one_scope.
  - exact (Logic.proj1 (self_scope n E X p E_scope X_scope p_scope)).
  - exact (Logic.proj2 (self_scope n E X p E_scope X_scope p_scope)).
Qed.

Local Lemma displayed_parts_scope n (part : nat -> ty) count :
  scoped_ctx n (map part (rev (seq 0 count))) ->
  forall j, j < count -> scoped_ty (j+n) (part j).
Proof.
  induction count as [|count IH]; intros scope j within; [lia|].
  rewrite seq_S, rev_app_distr in scope. cbn [rev app map Nat.add] in scope.
  destruct scope as [last earlier].
  destruct (Nat.eq_dec j count) as [->|different]; [|apply IH; [exact earlier|lia]].
  now rewrite length_map, length_rev, length_seq in last.
Qed.

Lemma signature_part_scope n es e j :
  scoped_ctx n (sg_ctx (e :: es)) -> j < entry_size e ->
  scoped_ty (j + total entry_size es + n) (part_ty es e j).
Proof.
  intros scope index. cbn [sg_ctx] in scope.
  apply scoped_ctx_app in scope as [parts _].
  pose proof (displayed_parts_scope _ _ _ parts j index) as value.
  rewrite sg_ctx_length in value.
  replace (j + total entry_size es + n) with (j + (total entry_size es + n)) by lia.
  exact value.
Qed.
