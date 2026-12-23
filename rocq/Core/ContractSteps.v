(* The steps of a contraction (Core/Contract.v) in any order.

   An elimination over Δ is a substitution s from Δ to its own variables, made by
   steps: a cell c : a ≡ b that s keeps, with a variable y at one end of its type
   under s and u at the other, y and c not in u, is removed by y := u, c := refl_u.
   What [reduce] computes is one of them. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractRun.
Import ListNotations.

Section Steps.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Implicit Types (s : Sub K) (hs : list nat) (c m x y : nat).

(* The sphere of a type one level up *)
Lemma sphere_arr (B : Ty K) t u : let P := @poles K B in let G := generic B in poles (arr B t u) = extend (extend P G) G /\ generic (arr B t u) = arr G (var (len P)) (var (S (len P))) /\ boundary (arr B t u) = sub_extend (sub_extend (boundary B) t) u.
Proof. unfold poles, generic, boundary. cbn [sphere_at]. now destruct (sphere B) as [[P G] s]. Qed.
(* In the first and the last gap; in a middle gap the maps below are read with their lists (Cells.v, sphere_at) *)
Lemma sphere_arrg (B : Ty K) t u g : Nat.leb g 1 = true -> let P := @poles K B in let G := generic B in poles (arrg B t u g) = extend (extend P G) G /\ generic (arrg B t u g) = arrg G (var (len P)) (var (S (len P))) g /\ boundary (arrg B t u g) = sub_extend (sub_extend (boundary B) t) u.
Proof. intros h. unfold poles, generic, boundary. cbn [sphere_at]. destruct g as [|[|]]; try discriminate; now destruct (sphere B) as [[P G] s]. Qed.
Lemma boundary_vars_at mid (B : Ty K) : incl (sub_vars (snd (sphere_at mid B))) (ty_vars B).
Proof.
  revert mid. induction B as [|B IH t u g|B IH t u]; intros mid; try (intros x []; fail).
  - destruct (sphere_arrg_cases mid B t u g) as [(k & ix & l & _ & -> & -> & ->) | ->]; cbn [snd sub_vars ty_vars tm_vars]; [intros x; rewrite !in_app_iff; tauto|].
    specialize (IH (match g with S (S _) => true | _ => mid end)). destruct (sphere_at _ B) as [[P G] r]. cbn [snd sub_vars ty_vars] in *.
    intros x. rewrite !in_app_iff. intros [[h|h]|h]; auto.
  - specialize (IH mid). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] r]. cbn [snd sub_vars ty_vars] in *. intros x. rewrite !in_app_iff. intros [[h|h]|h]; auto.
Qed.
Lemma sphere_eqv (B : Ty K) t u : let P := @poles K B in let G := generic B in poles (eqv B t u) = extend (extend P G) G /\ generic (eqv B t u) = eqv G (var (len P)) (var (S (len P))) /\ boundary (eqv B t u) = sub_extend (sub_extend (boundary B) t) u.
Proof. unfold poles, generic, boundary. cbn [sphere_at]. now destruct (sphere B) as [[P G] s]. Qed.
Lemma coherence_form r D A s : (exists G k l, option_map arranged (contract r all D) = Some (G, k, l) /\ coherence cell r D A s = former (cell plain_name) (index D A G (subst_ty A k) l) s) \/
  coherence cell r D A s = coh empty star s.
Proof. unfold coherence. destruct (option_map arranged (contract r all D)) as [[[G k] l]|]; [left; now exists G, k, l|now right]. Qed.
Lemma boundary_vars (B : Ty K) : incl (sub_vars (boundary B)) (ty_vars B). Proof. apply boundary_vars_at. Qed.
Lemma refl_vars (B : Ty K) u : incl (tm_vars (refl_ B u)) (ty_vars B ++ tm_vars u).
Proof.
  unfold Contract.refl_. cbn [refl_at]. match goal with |- context [coherence cell ?r ?D ?A ?s] => destruct (coherence_form r D A s) as [[? [? [? [_ ->]]]]| ->] end; cbn [tm_vars sub_vars];
    apply incl_app; [apply incl_appl, boundary_vars|apply incl_appr, incl_refl|apply incl_appl, boundary_vars|apply incl_appr, incl_refl].
Qed.

Section Over.
Context (D : Ctx K) (iD : ctx_in D = true).
Local Notation n := (len D).
Local Notation step_ := (step refl_ n).
(* The two ends of a type, in either order *)
Definition two_ends (a b p q : Tm K) := (p = a /\ q = b) \/ (p = b /\ q = a).
Inductive eliminates : Sub K -> list nat -> Prop :=
| starts : eliminates (ids n) []
| steps s hs c B a b p q y : eliminates s hs -> lookup D c = Some (eqv B a b) -> two_ends a b p q -> sub_lookup s c = var c -> subst_tm p s = var y -> y <> c ->
    ~ In y (tm_vars (subst_tm q s)) -> ~ In c (tm_vars (subst_tm q s)) -> ~ In c (ty_vars (subst_ty B s)) ->
    eliminates (compose s (step_ y c (subst_ty B s) (subst_tm q s))) (c :: hs).

Lemma ids_at m i : sub_lookup (ids (K := K) m) i = var i. Proof. apply ids_lookup. Qed.
Lemma cell_scope c B a b : lookup D c = Some (eqv B a b) -> c < n /\ ty_in n B = true /\ tm_in n a = true /\ tm_in n b = true.
Proof. intros e. pose proof (lookup_scope _ _ _ iD e) as h. cbn [ty_in] in h. apply andb_true_iff in h as [h1 h]. apply andb_true_iff in h as [h2 h3]. split; [eapply lookup_below; exact e|auto]. Qed.
Lemma ends_scope c B a b p q : lookup D c = Some (eqv B a b) -> two_ends a b p q -> tm_in n p = true /\ tm_in n q = true.
Proof. intros e [[-> ->]|[-> ->]]; pose proof (cell_scope _ _ _ _ e) as (_ & _ & h1 & h2); auto. Qed.
(* Scope; what is in a value is left. *)
Definition kept_by s x := sub_lookup s x = var x.
Lemma step_at y c B u i : i < n -> sub_lookup (step_ y c B u) i = if Nat.eqb i c then refl_ (subst_ty B (set_var n y u)) u else if Nat.eqb i y then u else var i.
Proof. apply put_at. Qed.
Lemma vars_here t s x : In x (tm_vars (subst_tm t s)) -> exists i, In i (tm_vars t) /\ In x (tm_vars (sub_lookup s i)). Proof. apply (proj1 (proj2 vars_through)). Qed.
Lemma in_scope m t : tm_in m t = true <-> (forall x, In x (tm_vars (K := K) t) -> x < m). Proof. rewrite (proj1 (proj2 vars_below)). apply Forall_forall. Qed.
Lemma elim_scope s hs : eliminates s hs -> sub_len s = n /\ (forall i x, i < n -> In x (tm_vars (sub_lookup s i)) -> x < n /\ kept_by s x) /\ (forall c, In c hs -> c < n).
Proof.
  induction 1 as [|s hs c B a b p q y e IH at_ ends kc py ne yq cq cB].
  - split; [apply ids_len|]. split; [|intros c []]. intros i x lt. rewrite ids_at. intros [->|[]]. split; [exact lt|apply ids_at].
  - destruct IH as [L [v hl]]. destruct (cell_scope _ _ _ _ at_) as (lc & sB & _). destruct (ends_scope _ _ _ _ _ _ at_ ends) as [sp sq]. split; [now rewrite compose_len|]. split; [|intros d [<-|h]; [exact lc|now apply hl]].
    set (u := subst_tm q s) in *. assert (fu : forall x, In x (tm_vars u) -> x < n /\ kept_by s x) by (intros x h; apply vars_here in h as [i [h1 h2]]; apply (v i x); [exact (proj1 (in_scope _ _) sq i h1)|exact h2]).
    assert (yn : y < n /\ kept_by s y).
    { assert (h : In y (tm_vars (subst_tm p s))) by (rewrite py; now left). apply vars_here in h as [i [h1 h2]]. apply (v i y); [exact (proj1 (in_scope _ _) sp i h1)|exact h2]. }
    assert (new : forall x, x < n -> kept_by s x -> x <> y -> x <> c -> kept_by (compose s (step_ y c (subst_ty B s) u)) x).
    { intros x lt k ny nc. unfold kept_by. rewrite compose_at by lia. rewrite k. cbn [subst_tm]. rewrite step_at by exact lt. destruct (Nat.eqb_spec x c); [contradiction|]. now destruct (Nat.eqb_spec x y). }
    assert (uo : forall x, In x (tm_vars u) -> x < n /\ kept_by (compose s (step_ y c (subst_ty B s) u)) x) by (intros x h; destruct (fu x h) as [lt k]; split; [exact lt|apply new; auto; intros ->; contradiction]).
    intros i x lt h. rewrite compose_at in h by lia. apply vars_here in h as [j [h1 h2]]. destruct (v i j lt h1) as [lj kj]. rewrite step_at in h2 by exact lj.
    destruct (Nat.eqb_spec j c) as [->|nc].
    + apply refl_vars in h2. apply in_app_iff in h2 as [h2|h2]; [|now apply uo]. apply (proj1 vars_through) in h2 as [k [h3 h4]]. pose proof h3 as h3'. apply (proj1 vars_through) in h3 as [l [h5 h6]].
      assert (ll : l < n) by (pose proof (proj1 (proj1 vars_below _ _) sB) as f; rewrite Forall_forall in f; now apply f). destruct (v l k ll h6) as [lk kk]. rewrite lookup_set in h4 by apply yn.
      destruct (Nat.eqb_spec k y) as [->|nk]; [now apply uo|]. destruct h4 as [<-|[]]. split; [exact lk|apply new; auto]. intros ->. contradiction.
    + destruct (Nat.eqb_spec j y) as [->|ny]; [now apply uo|]. destruct h2 as [<-|[]]. split; [exact lj|now apply new].
Qed.
Lemma elim_in s hs : eliminates s hs -> sub_len s = n /\ sub_in n s = true /\ (forall t, tm_in n t = true -> tm_in n (subst_tm t s) = true) /\ (forall A, ty_in n A = true -> ty_in n (subst_ty A s) = true).
Proof.
  intros e. destruct (elim_scope s hs e) as [L [v _]]. assert (sc : sub_in n s = true).
  { apply sub_in_all. intros i x li hx. rewrite L in li. now apply (v i x). }
  split; [exact L|]. split; [exact sc|]. split; intros z hz; now apply subst_in; rewrite ?L.
Qed.

(* Replacing twice *)
Lemma then_tm s hs t r : eliminates s hs -> tm_in n t = true -> subst_tm (subst_tm t s) r = subst_tm t (compose s r).
Proof. intros e h. apply assoc. now rewrite (proj1 (elim_in s hs e)). Qed.
Lemma then_ty s hs A r : eliminates s hs -> ty_in n A = true -> subst_ty (subst_ty A s) r = subst_ty A (compose s r).
Proof. intros e h. apply assoc. now rewrite (proj1 (elim_in s hs e)). Qed.
Lemma step_off y c B u t : y < n -> tm_in n t = true -> ~ In y (tm_vars t) -> ~ In c (tm_vars t) -> subst_tm t (step_ y c B u) = t.
Proof. intros lt sc ny nc. apply (proj1 (proj2 fixes)). intros i h. rewrite step_at by (exact (proj1 (in_scope _ _) sc i h)). destruct (Nat.eqb_spec i c) as [->|]; [contradiction|]. destruct (Nat.eqb_spec i y) as [->|]; [contradiction|reflexivity]. Qed.
Lemma step_y y c B u : y < n -> y <> c -> sub_lookup (step_ y c B u) y = u.
Proof. intros lt ne. rewrite step_at by exact lt. destruct (Nat.eqb_spec y c); [contradiction|]. now rewrite Nat.eqb_refl. Qed.
Lemma step_ty y c B u A : y < n -> ty_in n A = true -> ~ In c (ty_vars A) -> subst_ty A (step_ y c B u) = subst_ty A (set_var n y u).
Proof.
  intros lt sc nc. apply (proj1 agree). intros i h. pose proof (proj1 (proj1 vars_below _ _) sc) as f. rewrite Forall_forall in f. rewrite step_at by now apply f. rewrite lookup_set by exact lt. destruct (Nat.eqb_spec i c) as [->|]; [contradiction|reflexivity].
Qed.


(* The computation is an elimination of chosen cells, and stops when none is left. *)
Lemma take_step chosen s hs c s' : eliminates s hs -> is_left s c = true -> take refl_ chosen D s c = Some s' -> eliminates s' (c :: hs).
Proof.
  intros e k t. apply is_left_ok in k. unfold take in t. destruct (subst_ty (entry D c) s) as [|B a b|B a b] eqn:h; try discriminate. destruct (gone_end chosen a b) as [[y u]|] eqn:g; [|discriminate].
  destruct (_ || _) eqn:o; [discriminate|]. apply orb_false_iff in o as [o1 o2]. injection t as <-.
  unfold entry in h. destruct (lookup D c) as [[|B0 a0 b0|B0 a0 b0]|] eqn:at_; try discriminate. cbn [subst_ty] in h. injection h as <- <- <-.
  assert (no : forall z l, is_in z l = false -> ~ In z l) by (intros z l f i; apply is_in_ok in i; congruence).
  apply no in o1, o2. cbn [ty_vars] in o2. rewrite !in_app_iff in o2.
  assert (ends : (subst_tm a0 s = var y /\ subst_tm b0 s = u) \/ (subst_tm b0 s = var y /\ subst_tm a0 s = u)).
  { revert g. destruct (subst_tm a0 s) as [i| |], (subst_tm b0 s) as [j| |]; cbn [gone_end]; try discriminate; try (intros [= <- <-]; auto). destruct (if Bool.eqb _ _ then _ else _); intros [= <- <-]; auto. }
  destruct ends as [[e1 <-]|[e1 <-]].
  - apply (steps s hs c B0 a0 b0 a0 b0 y); auto; [now left|]. intros ->. apply o2. rewrite e1. right. left. now left.
  - apply (steps s hs c B0 a0 b0 b0 a0 y); auto; [now right|]. intros ->. apply o2. rewrite e1. right. right. now left.
Qed.
Lemma reduce_steps chosen fuel : forall s hs s', eliminates s hs -> reduce refl_ chosen fuel D s = Some s' ->
  exists hs', eliminates s' hs' /\ next chosen D s' = None /\ (forall c, In c hs -> In c hs') /\ forall c, In c hs' -> In c hs \/ chosen c = true.
Proof.
  induction fuel as [|fuel IH]; intros s hs s' e; cbn [reduce]; pose proof (next_ok chosen D s) as nx; destruct (next chosen D s) as [c|] eqn:nx'; try discriminate; try (intros [= <-]; exists hs; auto; fail).
  destruct (take _ _ _ _ _) as [s1|] eqn:t; [|discriminate]. intros h. destruct nx as [_ [g _]]. apply to_go_ok in g as [ch [k _]].
  destruct (IH s1 (c :: hs) s' ltac:(eapply take_step; eauto; now apply is_left_ok) h) as (hs' & e' & no & up & ok). exists hs'. split; [exact e'|]. split; [exact no|]. split; [intros d hd; apply up; now right|].
  intros d hd. destruct (ok d hd) as [[<-|i]|i]; auto.
Qed.
(* What is left is listed, and κ uses only that. *)
Lemma contraction_scope chosen G k l : contraction cell chosen D = Some (G, k, l) -> sub_len k = n /\ sub_in (sub_len l) k = true.
Proof.
  intros h. destruct (contract_names _ _ _ _ _ _ h) as (s & xs & r & -> & nd & left_ & -> & _). destruct (reduce_steps _ _ _ _ _ starts r) as (hs & e & _). destruct (elim_scope s hs e) as [L [v _]].
  rewrite compose_len, arguments_length, length_map. split; [exact L|]. apply sub_in_all. intros i x li hx. rewrite compose_len, L in li. rewrite compose_at in hx by lia. apply vars_here in hx as [j [h1 h2]].
  destruct (v i j li h1) as [lj kj]. rewrite lookup_list in h2 by exact lj. destruct h2 as [<-|[]].
  assert (ij : In j xs) by (apply left_; split; [exact lj|now apply is_left_ok]). destruct (In_nth _ _ 0 ij) as [m [lm <-]]. now rewrite index_nth.
Qed.
End Over.
End Steps.
