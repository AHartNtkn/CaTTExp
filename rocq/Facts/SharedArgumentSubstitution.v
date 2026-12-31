(* Share each argument's weakening across occurrences and expected types at the same binder depth. *)
From Stdlib Require Import Lia Streams.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import SourceSubstitution Substitution.
Import ListNotations.

CoInductive suspended_term := suspend (value : tm).
CoFixpoint delay_term (build : unit -> tm) : suspended_term := suspend (build tt).
Definition force_term (cell : suspended_term) : tm :=
  match cell with suspend t => t end.

CoFixpoint tabulate {A : Type} (f : nat -> A) (start : nat) : Stream A :=
  Cons (f start) (tabulate f (S start)).

Local Lemma tabulate_at {A} (f : nat -> A) n start :
  Str_nth n (tabulate f start) = f (n + start).
Proof.
  revert start. induction n as [|n IH]; intro start; [reflexivity|].
  change (Str_nth n (tabulate f (S start)) = f (S n + start)).
  rewrite IH. f_equal. lia.
Qed.

Local Definition argument_shifts t :=
  tabulate (fun depth => delay_term (fun _ => wk depth t)) 1.

Local CoFixpoint shifted_arguments s : Stream (Stream suspended_term) :=
  match s with
  | [] => Cons (argument_shifts (var 0)) (shifted_arguments [])
  | t :: rest => Cons (argument_shifts t) (shifted_arguments rest)
  end.

Local Lemma shifted_arguments_at s i :
  i < length s -> Str_nth i (shifted_arguments s) = argument_shifts (at_ s i).
Proof.
  revert s. induction i as [|i IH]; intros [|t s] inside; try solve [cbn in inside; lia].
  - reflexivity.
  - change (Str_nth i (shifted_arguments s) =
      argument_shifts (nth i s (var (i - length s)))).
    apply IH. cbn in inside. lia.
Qed.

Local Definition shifts_sound s shifts :=
  forall i depth, i < length s ->
    force_term (Str_nth depth (Str_nth i shifts)) = wk (S depth) (at_ s i).

Local Lemma shifted_arguments_sound s : shifts_sound s (shifted_arguments s).
Proof.
  intros i depth inside. rewrite shifted_arguments_at by exact inside.
  unfold argument_shifts. now rewrite tabulate_at, Nat.add_1_r.
Qed.

Local Definition shared_arg_at s width shifts depth n :=
  match depth with
  | 0 => at_ s n
  | S d =>
      if n <? depth then var n
      else
        let i := n - depth in
        if i <? width then force_term (Str_nth d (Str_nth i shifts))
        else var (n - width)
  end.

Local Lemma shared_arg_at_eq s shifts depth n :
  shifts_sound s shifts ->
  shared_arg_at s (length s) shifts depth n = up_sub depth (at_ s) n.
Proof.
  intros sound. destruct depth as [|depth].
  - unfold shared_arg_at, up_sub. rewrite (Logic.proj2 (Nat.ltb_ge n 0)) by lia.
    rewrite Nat.sub_0_r. symmetry. apply wk_zero.
  - unfold shared_arg_at, up_sub. destruct (n <? S depth) eqn:bound; [reflexivity|].
    destruct (n - S depth <? length s) eqn:inside.
    + apply sound. now apply Nat.ltb_lt.
    + apply Nat.ltb_ge in bound, inside. unfold at_.
      rewrite nth_overflow by exact inside. cbn [wk ren tr_tm].
      f_equal. lia.
Qed.

Local Lemma up_sub_twice a b f n :
  up_sub a (up_sub b f) n = up_sub (a + b) f n.
Proof.
  unfold up_sub.
  destruct (n <? a) eqn:before_a.
  - apply Nat.ltb_lt in before_a.
    assert (n <? a + b = true) as before_ab by (apply Nat.ltb_lt; lia).
    now rewrite before_ab.
  - apply Nat.ltb_ge in before_a.
    destruct (n - a <? b) eqn:before_b.
    + apply Nat.ltb_lt in before_b.
      assert (n <? a + b = true) as before_ab by (apply Nat.ltb_lt; lia).
      rewrite before_ab. cbn [wk ren tr_tm]. f_equal. lia.
    + apply Nat.ltb_ge in before_b.
      assert (n <? a + b = false) as before_ab by (apply Nat.ltb_ge; lia).
      rewrite before_ab, wk_add.
      now replace (n - a - b) with (n - (a + b)) by lia.
Qed.

Local Definition traverse_shared_ty s width shifts :=
  tr_ty nat (shared_arg_at s width shifts) Nat.add 0.

Local Lemma traverse_shared_ty_eq s shifts A :
  shifts_sound s shifts -> traverse_shared_ty s (length s) shifts A = sub_ty (at_ s) A.
Proof.
  intros sound. set (agree := fun depth (identity : nat -> tm) (substitution : nat -> tm) =>
    (forall i, identity i = var i) /\
    (forall i, substitution i = up_sub depth (at_ s) i)).
  assert (variables : forall depth identity substitution, agree depth identity substitution ->
    forall n, sub identity (shared_arg_at s (length s) shifts depth n) = substitution n).
  { intros depth identity substitution [identity_eq substitution_eq] n.
    rewrite sub_tm_identity by exact identity_eq.
    now rewrite shared_arg_at_eq, substitution_eq by exact sound. }
  assert (binders : forall m depth identity substitution, agree depth identity substitution ->
    agree (m + depth) (up_sub m identity) (up_sub m substitution)).
  { intros m depth identity substitution [identity_eq substitution_eq]. split.
    - intro i. unfold up_sub. destruct (i <? m) eqn:bound; [reflexivity|].
      apply Nat.ltb_ge in bound. rewrite identity_eq. cbn [wk ren tr_tm].
      f_equal. lia.
    - intro i. rewrite <- up_sub_twice. unfold up_sub at 1 2.
      destruct (i <? m); [reflexivity|]. now rewrite substitution_eq. }
  pose proof (Logic.proj1 (traverse_comp (shared_arg_at s (length s) shifts)
    (fun f n => f n) (fun f n => f n) Nat.add up_sub up_sub agree variables binders)
    A 0 var (at_ s)) as traverse.
  assert (initial : agree 0 var (at_ s)).
  { split; [reflexivity|]. intro i. unfold up_sub.
    rewrite (Logic.proj2 (Nat.ltb_ge i 0)) by lia. rewrite Nat.sub_0_r. symmetry. apply wk_zero. }
  specialize (traverse initial).
  change (sub_ty var (traverse_shared_ty s (length s) shifts A) = sub_ty (at_ s) A) in traverse.
  now rewrite sub_ty_identity in traverse.
Qed.

Local Definition shared_sub_ty_at s width shifts A :=
  match s with
  | [] => A
  | _ => traverse_shared_ty s width shifts A
  end.

Definition shared_sub_ty s A := shared_sub_ty_at s (length s) (shifted_arguments s) A.

Local Lemma shared_sub_ty_at_eq s shifts A :
  shifts_sound s shifts -> shared_sub_ty_at s (length s) shifts A = sub_ty (at_ s) A.
Proof.
  intro sound. destruct s as [|t s]; [|now apply traverse_shared_ty_eq].
  symmetry. apply sub_ty_identity. intro i.
  unfold at_. cbn [length]. rewrite Nat.sub_0_r. now destruct i.
Qed.

Lemma shared_sub_ty_eq s A : shared_sub_ty s A = sub_ty (at_ s) A.
Proof. apply shared_sub_ty_at_eq, shifted_arguments_sound. Qed.

CoInductive suspended_signature := suspend_signature (signature : sg).

Local CoFixpoint delay_signature (build : unit -> sg) : suspended_signature :=
  suspend_signature (build tt).

Local Definition force_signature suspended :=
  match suspended with suspend_signature P => P end.

(* All generator arguments have the same signature. Each depth has one
   suspended weakening of that signature, shared by every generator index. *)
Local Definition shifted_generators P indices :=
  let signatures := tabulate (fun depth => delay_signature (fun _ => wk_sg depth P)) 1 in
  tabulate (fun position =>
    let i := nth position indices 0 in
    Streams.map (fun signature => delay_term (fun _ => gen (force_signature signature) i))
      signatures) 0.

Local Lemma shifted_generators_sound P indices :
  shifts_sound (map (gen P) indices) (shifted_generators P indices).
Proof.
  intros i depth inside. unfold shifted_generators.
  rewrite tabulate_at, Nat.add_0_r, Str_nth_map, tabulate_at, Nat.add_1_r.
  unfold at_.
  rewrite (@nth_indep tm _ i (var (i - length (map (gen P) indices))) (gen P 0)) by exact inside.
  now rewrite map_nth.
Qed.

Definition shared_sub_generators P indices A :=
  let args := map (gen P) indices in
  shared_sub_ty_at args (length args) (shifted_generators P indices) A.

Lemma shared_sub_generators_eq P indices A :
  shared_sub_generators P indices A = sub_ty (at_ (map (gen P) indices)) A.
Proof. apply shared_sub_ty_at_eq, shifted_generators_sound. Qed.

(* Each tail can keep the same shift tables for the surviving arguments. *)
Local Fixpoint shared_subst_ok_at Γ width s (shifts : Stream (Stream suspended_term)) Δ
    : option (list judgment) :=
  match s, Δ with
  | [], [] => Some [j_ctx Γ]
  | t :: s, A :: Δ =>
      let shifts := Streams.tl shifts in
      let width := Nat.pred width in
      option_map (cons (j_tm Γ t (shared_sub_ty_at s width shifts A)))
        (shared_subst_ok_at Γ width s shifts Δ)
  | _, _ => None
  end.

Definition shared_subst_ok Γ s Δ :=
  shared_subst_ok_at Γ (length s) s (shifted_arguments s) Δ.

Lemma shared_subst_ok_eq Γ s Δ : shared_subst_ok Γ s Δ = subst_ok Γ s Δ.
Proof.
  unfold shared_subst_ok. revert Δ.
  induction s as [|t s IH]; intros [|A Δ]; try reflexivity.
  cbn [shared_subst_ok_at length Nat.pred subst_ok].
  change (option_map (cons (j_tm Γ t (shared_sub_ty s A)))
    (shared_subst_ok_at Γ (length s) s (shifted_arguments s) Δ) =
    option_map (cons (j_tm Γ t (sub_ty (at_ s) A))) (subst_ok Γ s Δ)).
  now rewrite shared_sub_ty_eq, IH.
Qed.
