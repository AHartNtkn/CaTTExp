(* Variables of terms and substitutions, and substitutions given by a list of
   terms (Core/Contract.v), for any table of formers. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract.
Import ListNotations.

Section Variables.
Context {K : Type}.
(* Substitutions given by lists *)
Lemma arguments_snoc (ts : list (Tm K)) t : arguments (ts ++ [t]) = sub_extend (arguments ts) t.
Proof. unfold arguments. now rewrite fold_left_app. Qed.
Lemma arguments_ids n (f : nat -> Tm K) : (forall i, i < n -> f i = var i) -> arguments (map f (seq 0 n)) = ids n.
Proof.
  induction n as [|n IH]; intros h; [reflexivity|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc, IH by (intros; apply h; lia).
  now rewrite h by lia.
Qed.
Lemma vars_arguments xs : sub_vars (arguments (map var xs) : Sub K) = xs.
Proof. induction xs as [|x xs IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite arguments_snoc. cbn [sub_vars tm_vars]. now rewrite IH. Qed.
Lemma arguments_length (ts : list (Tm K)) : sub_len (arguments ts) = length ts.
Proof. induction ts as [|t ts IH] using rev_ind; [reflexivity|]. rewrite arguments_snoc, length_app. cbn. rewrite IH. lia. Qed.
Lemma compose_arguments ts (s : Sub K) : compose (arguments ts) s = arguments (map (fun t => subst_tm t s) ts).
Proof. induction ts as [|t ts IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite !arguments_snoc. cbn [compose]. now rewrite IH. Qed.
Lemma index_nth xs i : NoDup xs -> i < length xs -> index_in (nth i xs 0) xs = i.
Proof.
  revert i. induction xs as [|x xs IH]; cbn [length]; [lia|]. intros i nd below. inversion nd; subst. destruct i as [|i]; cbn [nth index_in]; [now rewrite Nat.eqb_refl|].
  destruct (Nat.eqb_spec x (nth i xs 0)) as [e|_]; [|f_equal; apply IH; [assumption|lia]]. exfalso. apply H1. rewrite e. apply nth_In. lia.
Qed.
Lemma index_in_seq xs : NoDup xs -> map (fun y => index_in y xs) xs = seq 0 (length xs).
Proof.
  induction 1 as [|x xs no nd IH]; [reflexivity|]. cbn [map length seq index_in]. rewrite Nat.eqb_refl. f_equal. rewrite <- seq_shift, <- IH, map_map. apply map_ext_in.
  intros y here. destruct (Nat.eqb_spec x y) as [->|_]; [contradiction|reflexivity].
Qed.
Lemma lookup_arguments xs i : i < length xs -> sub_lookup (arguments (map (var (K := K)) xs)) i = var (nth i xs 0).
Proof.
  induction xs as [|x xs IH] using rev_ind; cbn [length]; [lia|]. rewrite length_app, map_app. cbn [length map]. rewrite arguments_snoc. intros below. cbn [sub_lookup].
  rewrite arguments_length, length_map. destruct (Nat.eqb_spec i (length xs)) as [->|other]; [now rewrite app_nth2, Nat.sub_diag by lia|]. rewrite app_nth1 by lia. apply IH. lia.
Qed.
(* Lookups *)
Lemma lookup_scope (G : Ctx K) i A : ctx_in G = true -> lookup G i = Some A -> ty_in (len G) A = true.
Proof.
  induction G as [|G IH B]; [discriminate|]. cbn [ctx_in lookup len]. intros h. apply andb_true_iff in h as [a b].
  destruct (Nat.eqb_spec i (len G)); [intros [= <-]|intros e; specialize (IH a e)]; eapply (proj1 (in_more (len G) _ (Nat.le_succ_diag_r _))); assumption.
Qed.
Lemma lookup_up (G : Ctx K) A i B : lookup G i = Some B -> lookup (extend G A) i = Some B.
Proof. intros e. pose proof (lookup_below G i B e). cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|exact e]. Qed.
Lemma lookup_down (G : Ctx K) A i : i < len G -> lookup (extend G A) i = lookup G i.
Proof. intros h. cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.
Lemma lookup_top (G : Ctx K) A : lookup (extend G A) (len G) = Some A. Proof. cbn [lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma compose_at (r s : Sub K) i : i < sub_len r -> sub_lookup (compose r s) i = subst_tm (sub_lookup r i) s. Proof. apply lookup_compose. Qed.
Lemma snoc_old (s : Sub K) t i : i < sub_len s -> sub_lookup (sub_extend s t) i = sub_lookup s i.
Proof. intros h. cbn [sub_lookup]. destruct (Nat.eqb_spec i (sub_len s)); [lia|reflexivity]. Qed.
Lemma snoc_last (s : Sub K) t i : i = sub_len s -> sub_lookup (sub_extend s t) i = t. Proof. intros ->. cbn [sub_lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma lookup_vars (s : Sub K) i : i < sub_len s -> incl (tm_vars (sub_lookup s i)) (sub_vars s).
Proof. induction s as [|s IH t]; cbn [sub_len sub_lookup sub_vars]; [lia|]. intros h. destruct (Nat.eqb_spec i (sub_len s)); [apply incl_appr, incl_refl|apply incl_appl, IH; lia]. Qed.
Lemma lookup_out (s : Sub K) i : sub_len s <= i -> sub_lookup s i = var i.
Proof. induction s as [|s IH t]; cbn [sub_len sub_lookup]; intros h; [reflexivity|]. destruct (Nat.eqb_spec i (sub_len s)); [lia|apply IH; lia]. Qed.
(* The variables of a term *)
Lemma vars_in : (forall A n, ty_in n A = true -> is_in n (@ty_vars K A) = false) /\ (forall t n, tm_in n t = true -> is_in n (@tm_vars K t) = false) /\
  (forall s n, sub_in n s = true -> is_in n (@sub_vars K s) = false).
Proof.
  unfold is_in. apply syntax_ind; intros; cbn [ty_in tm_in sub_in ty_vars tm_vars sub_vars] in *; parts; rewrite ?existsb_app; try reflexivity;
    repeat match goal with H : forall n, _ -> _ = false |- _ => rewrite H by eassumption; clear H end; try reflexivity.
  cbn. apply Nat.ltb_lt in H. destruct (Nat.eqb_spec n i); [lia|reflexivity].
Qed.
Lemma vars_below : (forall A n, ty_in n A = true <-> Forall (fun i => i < n) (@ty_vars K A)) /\ (forall t n, tm_in n t = true <-> Forall (fun i => i < n) (@tm_vars K t)) /\ (forall s n, sub_in n s = true <-> Forall (fun i => i < n) (@sub_vars K s)).
Proof.
  apply syntax_ind; intros; cbn [ty_in tm_in sub_in ty_vars tm_vars sub_vars]; rewrite ?andb_true_iff, ?Forall_app, ?H, ?H0, ?H1; try tauto; try (split; auto; fail).
  rewrite Nat.ltb_lt. split; [auto|]. intros h. now inversion h.
Qed.
Lemma vars_through : (forall A (s : Sub K) x, In x (ty_vars (subst_ty A s)) -> exists i, In i (ty_vars A) /\ In x (tm_vars (sub_lookup s i))) /\
  (forall t (s : Sub K) x, In x (tm_vars (subst_tm t s)) -> exists i, In i (tm_vars t) /\ In x (tm_vars (sub_lookup s i))) /\
  (forall r (s : Sub K) x, In x (sub_vars (compose r s)) -> exists i, In i (sub_vars r) /\ In x (tm_vars (sub_lookup s i))).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_vars tm_vars sub_vars] in *; rewrite ?in_app_iff in *;
    repeat match goal with h : _ \/ _ |- _ => destruct h end; try contradiction;
    try match goal with IH : forall s x, In x _ -> _, h : In _ _ |- _ => destruct (IH _ _ h) as [j [? ?]]; exists j; rewrite ?in_app_iff; tauto end.
  exists i. split; [now left|assumption].
Qed.
Lemma through_in : (forall A (s : Sub K) i, In i (ty_vars A) -> incl (tm_vars (sub_lookup s i)) (ty_vars (subst_ty A s))) /\
  (forall t (s : Sub K) i, In i (tm_vars t) -> incl (tm_vars (sub_lookup s i)) (tm_vars (subst_tm t s))) /\
  (forall r (s : Sub K) i, In i (sub_vars r) -> incl (tm_vars (sub_lookup s i)) (sub_vars (compose r s))).
Proof.
  apply syntax_ind; intros; intros x hx; cbn [ty_vars tm_vars sub_vars subst_ty subst_tm compose] in *; rewrite ?in_app_iff in *;
    repeat match goal with h : _ \/ _ |- _ => destruct h end; try contradiction; try (match goal with h : In _ [_] |- _ => destruct h as [<-|[]] end); auto;
    match goal with IH : forall s i, In i ?l -> incl _ _, h : In _ ?l |- _ => pose proof (IH _ _ h _ hx); tauto end.
Qed.
Local Ltac by_vars := intros; cbn [subst_ty subst_tm compose ty_vars tm_vars sub_vars] in *; try reflexivity; try (f_equal;
  match goal with h : forall i, In i _ -> _ |- _ => first [apply h; now left | match goal with IH : _ |- _ => apply IH; intros; apply h; rewrite ?in_app_iff; tauto end] end).
(* Substitutions that agree on the variables of a term *)
Lemma agree : (forall (A : Ty K) r s, (forall i, In i (ty_vars A) -> sub_lookup r i = sub_lookup s i) -> subst_ty A r = subst_ty A s) /\
  (forall (t : Tm K) r s, (forall i, In i (tm_vars t) -> sub_lookup r i = sub_lookup s i) -> subst_tm t r = subst_tm t s) /\
  (forall (q : Sub K) r s, (forall i, In i (sub_vars q) -> sub_lookup r i = sub_lookup s i) -> compose q r = compose q s).
Proof. apply syntax_ind; by_vars; intros; match goal with h : _ |- _ => apply h; now left end. Qed.
Lemma fixes : (forall (A : Ty K) s, (forall i, In i (ty_vars A) -> sub_lookup s i = var i) -> subst_ty A s = A) /\
  (forall (t : Tm K) s, (forall i, In i (tm_vars t) -> sub_lookup s i = var i) -> subst_tm t s = t) /\
  (forall (q : Sub K) s, (forall i, In i (sub_vars q) -> sub_lookup s i = var i) -> compose q s = q).
Proof. apply syntax_ind; by_vars; intros; match goal with h : _ |- _ => apply h; now left end. Qed.
Lemma agree_in n (r s : Sub K) : (forall i, i < n -> sub_lookup r i = sub_lookup s i) ->
  (forall A, ty_in n A = true -> subst_ty A r = subst_ty A s) /\ (forall t, tm_in n t = true -> subst_tm t r = subst_tm t s).
Proof.
  intros e. split; intros x h; apply vars_below in h; rewrite Forall_forall in h; [apply (proj1 agree)|apply (proj1 (proj2 agree))]; auto.
Qed.
Lemma var_before (t : Tm K) s i : subst_tm t s = var i -> exists j, t = var j /\ sub_lookup s j = var i.
Proof. destruct t; try discriminate. intros e. eauto. Qed.
Lemma still_no_var (t : Tm K) s : is_var t = false -> is_var (subst_tm t s) = false. Proof. now destruct t. Qed.
(* y := u, and y := u with c := r *)
Lemma lookup_set n y u i : y < n -> sub_lookup (set_var (K := K) n y u) i = if Nat.eqb i y then u else var i.
Proof.
  intros lt. unfold set_var. induction n as [|n IH]; [lia|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. cbn [sub_lookup]. rewrite arguments_length, length_map, length_seq.
  destruct (Nat.eqb_spec i n) as [->|ne]; [reflexivity|]. destruct (Nat.eq_dec y n) as [->|ne']; [|apply IH; lia].
  destruct (Nat.eqb_spec i n) as [|_]; [contradiction|]. clear IH lt. assert (all : forall m, m <= n -> sub_lookup (arguments (map (fun i => if Nat.eqb i n then u else var i) (seq 0 m))) i = var i); [|now apply all].
  induction m as [|m IH]; intros le; [reflexivity|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. cbn [sub_lookup]. rewrite arguments_length, length_map, length_seq.
  destruct (Nat.eqb_spec i m) as [->|_]; [destruct (Nat.eqb_spec m n); [contradiction|reflexivity]|apply IH; lia].
Qed.
Lemma put_at n y c (u r : Tm K) i : i < n -> sub_lookup (put n y c u r) i = if Nat.eqb i c then r else if Nat.eqb i y then u else var i.
Proof.
  intros h. unfold put. revert h. assert (go : forall (f : nat -> Tm K) m, i < m -> sub_lookup (arguments (map f (seq 0 m))) i = f i); [|apply (go (fun i => if Nat.eqb i c then r else if Nat.eqb i y then u else var i))].
  intros f m. induction m as [|m IH]; [lia|]. intros h. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. cbn [sub_lookup]. rewrite arguments_length, length_map, length_seq. destruct (Nat.eqb_spec i m) as [->|]; [reflexivity|apply IH; lia].
Qed.
Lemma put_len n y c (u r : Tm K) : sub_len (put n y c u r) = n. Proof. unfold put. now rewrite arguments_length, length_map, length_seq. Qed.
Lemma lookup_list (f : nat -> Tm K) m i : i < m -> sub_lookup (arguments (map f (seq 0 m))) i = f i.
Proof.
  induction m as [|m IH]; intros lt; [lia|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. destruct (Nat.eq_dec i m) as [->|]; [rewrite snoc_last; [reflexivity|]|rewrite snoc_old; [apply IH; lia|]]; rewrite arguments_length, length_map, length_seq; lia.
Qed.
(* Two substitutions with the same values *)
Lemma sub_ext (r s : Sub K) : sub_len r = sub_len s -> (forall i, i < sub_len r -> sub_lookup r i = sub_lookup s i) -> r = s.
Proof.
  revert s. induction r as [|r IH t]; intros [|s u]; cbn [sub_len]; try discriminate; [reflexivity|]. intros [= l] h. f_equal.
  - apply IH; [exact l|]. intros i lt. specialize (h i ltac:(lia)). now rewrite !snoc_old in h by lia.
  - specialize (h (sub_len r) ltac:(lia)). now rewrite !snoc_last in h by lia.
Qed.
Lemma sub_in_all (r : Sub K) m : (forall i x, i < sub_len r -> In x (tm_vars (sub_lookup r i)) -> x < m) -> sub_in m r = true.
Proof.
  intros h. apply vars_below, Forall_forall. induction r as [|r IH t]; intros x hx; [destruct hx|]. cbn [sub_vars] in hx. apply in_app_iff in hx as [hx|hx].
  - apply IH; [|exact hx]. intros i z li hz. apply (h i z); [cbn; lia|]. now rewrite snoc_old.
  - apply (h (sub_len r) x); [cbn; lia|]. now rewrite snoc_last.
Qed.
Lemma context_len (As : list (Ty K)) : len (context As) = length As.
Proof. induction As as [|A As IH] using rev_ind; [reflexivity|]. unfold context in *. rewrite fold_left_app, length_app. cbn. rewrite IH. lia. Qed.
Lemma context_snoc (As : list (Ty K)) A : context (As ++ [A]) = extend (context As) A.
Proof. unfold context. now rewrite fold_left_app. Qed.
Lemma context_entries (G : Ctx K) : context (map (entry G) (seq 0 (len G))) = G.
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [len]. rewrite seq_S, map_app. cbn [map plus]. rewrite context_snoc. unfold entry at 2. rewrite lookup_top. f_equal.
  transitivity (context (map (entry G) (seq 0 (len G)))); [|exact IH]. f_equal. apply map_ext_in. intros i h. apply in_seq in h. unfold entry. now rewrite lookup_down by lia.
Qed.
Lemma is_in_ok x l : is_in x l = true <-> In x l.
Proof. unfold is_in. rewrite existsb_exists. split; [intros [y [h e]]; apply Nat.eqb_eq in e as ->; exact h|intros h; exists x; split; [exact h|apply Nat.eqb_refl]]. Qed.
End Variables.
