(* The two closed facts that Core/ContractInduction.v asks of a type of cells,
   refl at its generic cell and the pattern "a cell of its own type", in every
   dimension. So induction on t ≡ u, with its comparison cell, is an instance of
   the coherence rule of Core/Contract.v for every type of cells.

   A type of cells has m levels of → and then k levels of ≡. Its disk is the disk
   of dimension m, followed by k pairs: a cell v of the type so far, and a cell
   u ≡ v. Contracting the k cells u ≡ v leaves the disk of dimension m. κ sends
   the k-th pair to ρ_k and ρ_{k+1} = refl at ρ_k, where ρ_0 is the top cell of
   the disk, and the type becomes T_k, with T_{k+1} = (ρ_k ≡ ρ_k). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.Variables Core.ContractRun Core.ContractDeep Core.ContractInduction.
From CaTTExp Require GraySupport GraySupportFacts StrictReach DesArity DesIdentity DesUnits.
Import ListNotations.

Section Tower.
Context {K : Type}.
Fixpoint tower_ctx (m k : nat) : Ctx K := match k with 0 => disk (arrows m) | S k => extend (extend (tower_ctx m k) (shape m k)) (shape m (S k)) end.
Lemma sphere_arrows m : sphere_at (K := K) false (arrows m) = (poles (arrows m), arrows m, ids (m + m)) /\ len (poles (K := K) (arrows m)) = m + m.
Proof.
  unfold poles. induction m as [|m [IH L]]; [now split|]. cbn [arrows sphere_at]. destruct (sphere (arrows m)) as [[P G] s]. cbn [fst] in *. injection IH as -> ->.
  cbn [fst snd len]. rewrite L. split; [|lia]. replace (S m + S m) with (S (S (m + m))) by lia. reflexivity.
Qed.
Lemma sphere_shape m k : sphere_at (K := K) false (shape m k) = (poles (shape m k), shape m k, ids ((m + k) + (m + k))) /\ len (poles (K := K) (shape m k)) = (m + k) + (m + k).
Proof.
  induction k as [|k [IH L]]; [rewrite Nat.add_0_r; exact (sphere_arrows m)|]. unfold poles in *. cbn [shape sphere_at]. destruct (sphere (shape m k)) as [[P G] s]. cbn [fst] in *. injection IH as -> ->.
  cbn [fst snd len]. rewrite L. split; [|lia]. replace ((m + S k) + (m + S k)) with (S (S ((m + k) + (m + k)))) by lia. reflexivity.
Qed.
Lemma generic_of m k : generic (K := K) (shape m k) = shape m k. Proof. unfold generic. now rewrite (proj1 (sphere_shape m k)). Qed.
Lemma boundary_of m k : boundary (K := K) (shape m k) = ids ((m + k) + (m + k)). Proof. unfold boundary. now rewrite (proj1 (sphere_shape m k)). Qed.
Lemma poles_len m k : len (poles (K := K) (shape m k)) = (m + k) + (m + k). Proof. apply sphere_shape. Qed.
Lemma disk_shape m k : disk (K := K) (shape m k) = tower_ctx m k.
Proof.
  unfold disk. rewrite generic_of. induction k as [|k IH]; [unfold tower_ctx, disk; pose proof (generic_of m 0) as g; cbn [shape] in *; now rewrite g|].
  cbn [tower_ctx]. rewrite <- IH. f_equal. unfold poles at 1. cbn [shape sphere_at]. now rewrite (proj1 (sphere_shape m k)).
Qed.
Lemma tower_len m k : len (tower_ctx m k) = S ((m + k) + (m + k)).
Proof. rewrite <- disk_shape. unfold disk. cbn [len]. now rewrite poles_len. Qed.
Lemma shape_dim m k : dim (K := K) (shape m k) = m + k.
Proof. induction k as [|k IH]; cbn [shape dim]; [induction m as [|m IH]; cbn [arrows dim]; lia|lia]. Qed.
Lemma shape_in m k n : (m + k) + (m + k) <= n -> ty_in n (shape (K := K) m k) = true.
Proof.
  revert n. induction k as [|k IH]; intros n le; cbn [shape].
  - assert (all : forall m n, m + m <= n -> ty_in n (arrows (K := K) m) = true); [|apply all; lia].
    clear. induction m as [|m IH]; intros n le; [reflexivity|]. cbn [arrows ty_in tm_in]. rewrite IH by lia. cbn [andb]. rewrite andb_true_iff, !Nat.ltb_lt. lia.
  - cbn [ty_in tm_in]. rewrite IH by lia. cbn [andb]. rewrite andb_true_iff, !Nat.ltb_lt. lia.
Qed.
Lemma tower_in m : ctx_in (K := K) (tower_ctx m 0) = true.
Proof.
  assert (all : ctx_in (poles (K := K) (arrows m)) = true).
  { induction m as [|m IH]; [reflexivity|]. unfold poles. cbn [arrows sphere_at]. rewrite (proj1 (sphere_arrows m)). cbn [fst ctx_in len]. rewrite IH, (proj2 (sphere_arrows m)).
    pose proof (shape_in m 0 (m + m) ltac:(lia)) as a. pose proof (shape_in m 0 (S (m + m)) ltac:(lia)) as b. cbn [shape] in *. now rewrite a, b. }
  unfold tower_ctx, disk. cbn [ctx_in]. rewrite all. pose proof (generic_of m 0) as g. cbn [shape] in g. rewrite g, (proj2 (sphere_arrows m)). exact (shape_in m 0 (m + m) ltac:(lia)).
Qed.
Lemma tower_pure m : pure_ctx (K := K) (tower_ctx m 0) = true.
Proof.
  assert (all : forall m, all_arrows (arrows (K := K) m) = true) by (clear; induction m; cbn; auto).
  destruct (pure_sphere (arrows m) (all m)) as [a b]. unfold tower_ctx, disk. cbn [pure_ctx]. now rewrite a, b.
Qed.

(* Needed only when something is contracted *)
(* Over types whose sources read as lists are lists (Cells.v, lists_at) *)
Definition steady (r : Ty K -> Tm K -> Tm K) := (forall B u s, lists_at false B = true -> subst_tm (r B u) s = r (subst_ty B s) (subst_tm u s)) /\ (forall B u, is_var (r B u) = false).
Section Contraction.
(* refl one dimension down, and what is used of it *)
Context (r : Ty K -> Tm K -> Tm K).
Hypothesis r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true.
Context (m : nat).
Fixpoint tower (k : nat) : Ty K * Tm K := match k with 0 => (arrows m, var (m + m)) | S k => let '(T, p) := tower k in (eqv T p p, r T p) end.
Definition type_at k := fst (tower k).
Definition cell_at k := snd (tower k).
Fixpoint kappa_at (k : nat) : Sub K := match k with 0 => ids (S (m + m)) | S k => sub_extend (sub_extend (kappa_at k) (cell_at k)) (cell_at (S k)) end.
Lemma type_step k : type_at (S k) = eqv (type_at k) (cell_at k) (cell_at k). Proof. unfold type_at, cell_at. cbn [tower]. now destruct (tower k). Qed.
Lemma type_last k : last_gaps (type_at k) = true.
Proof. induction k as [|k IH]; [apply arrows_last|]. now rewrite type_step. Qed.
Lemma type_low k : low_gaps (type_at k) = true. Proof. apply last_low, type_last. Qed.
Lemma cell_step k : cell_at (S k) = r (type_at k) (cell_at k). Proof. unfold type_at, cell_at. cbn [tower]. now destruct (tower k). Qed.
Lemma kappa_len k : sub_len (kappa_at k) = S ((m + k) + (m + k)).
Proof. induction k as [|k IH]; cbn [kappa_at sub_len]; [rewrite ids_len|rewrite IH]; lia. Qed.
Lemma boundary_at k : sub_extend (boundary (type_at k)) (cell_at k) = kappa_at k.
Proof.
  induction k as [|k IH]; [cbn; pose proof (boundary_of m 0) as b; cbn [shape] in b; rewrite b; now rewrite Nat.add_0_r|].
  rewrite type_step. cbn [kappa_at]. rewrite <- IH. f_equal. unfold boundary. cbn [sphere_at]. now destruct (sphere (type_at k)) as [[P G] s].
Qed.
Lemma tower_scope k : ty_in (S (m + m)) (type_at k) = true /\ tm_in (S (m + m)) (cell_at k) = true /\ sub_in (S (m + m)) (kappa_at k) = true.
Proof.
  induction k as [|k (a & b & c)].
  - unfold type_at, cell_at. cbn [tower fst snd kappa_at]. split; [exact (shape_in m 0 (S (m + m)) ltac:(lia))|]. split; [apply Nat.ltb_lt; lia|now apply ids_in].
  - rewrite type_step. assert (d : tm_in (S (m + m)) (cell_at (S k)) = true).
    { rewrite cell_step. apply r_in; [lia| |exact b]. rewrite <- boundary_at in c. cbn [sub_in] in c. now apply andb_true_iff in c as [c _]. }
    cbn [ty_in kappa_at sub_in]. now rewrite a, b, c, d.
Qed.
Lemma kappa_last k : sub_lookup (kappa_at k) ((m + k) + (m + k)) = cell_at k.
Proof. rewrite <- boundary_at. pose proof (kappa_len k) as L. rewrite <- boundary_at in L. cbn [sub_len] in L. apply sub_last. lia. Qed.
Lemma kappa_more k A s t : ty_in (S ((m + k) + (m + k))) A = true -> subst_ty A (sub_extend (sub_extend (kappa_at k) s) t) = subst_ty A (kappa_at k).
Proof. intros inside. rewrite !(proj1 unused); [reflexivity|..]; cbn [sub_len]; rewrite kappa_len; [exact inside|]. exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ inside). Qed.
Lemma kappa_shape k : subst_ty (shape m k) (kappa_at k) = type_at k.
Proof.
  induction k as [|k IH]; [apply subst_ids|]. rewrite type_step. cbn [shape kappa_at subst_ty]. rewrite kappa_more by (apply shape_in; lia). rewrite IH.
  assert (one : forall t, sub_lookup (sub_extend (sub_extend (kappa_at k) (cell_at k)) t) ((m + k) + (m + k)) = cell_at k).
  { intros t. rewrite !sub_before by (cbn [sub_len]; rewrite kappa_len; lia). apply kappa_last. }
  cbn [subst_tm]. rewrite one. f_equal. rewrite sub_before by (cbn [sub_len]; rewrite kappa_len; lia). apply sub_last. apply kappa_len.
Qed.
Lemma next_shape k : let y := S ((m + k) + (m + k)) in subst_ty (shape m (S k)) (sub_extend (kappa_at k) (var y)) = eqv (type_at k) (cell_at k) (var y).
Proof.
  intros y. cbn [shape subst_ty subst_tm]. rewrite (proj1 unused) by (rewrite kappa_len; apply shape_in; lia). rewrite kappa_shape.
  rewrite sub_before by (rewrite kappa_len; lia). rewrite kappa_last. f_equal. apply sub_last. apply kappa_len.
Qed.

Local Notation base := (tower_ctx m 0).
Lemma base_len : len base = S (m + m). Proof. rewrite tower_len. lia. Qed.
Lemma tower_steps j : exists P, tower_ctx m (S j) = extend (extend P (shape m j)) (shape m (S j)) /\ P = tower_ctx m j. Proof. now exists (tower_ctx m j). Qed.
(* An entry of type ≡ has dimension at most m + j, and only the last one has it. *)
Lemma tower_cells j c A : lookup (tower_ctx m j) c = Some A -> (exists B a b, A = eqv B a b) -> dim A <= m + j /\ (dim A = m + j -> S c = len (tower_ctx m j)).
Proof.
  induction j as [|j IH]; intros at_ eq_.
  - exfalso. pose proof (tower_pure m) as pure. revert at_ pure. generalize (tower_ctx m 0) as G. induction G as [|G IH C]; [discriminate|]. cbn [lookup pure_ctx]. intros at_ p. apply andb_true_iff in p as [p q].
    destruct (Nat.eqb c (len G)); [injection at_ as ->; destruct eq_ as (? & ? & ? & ->); discriminate|now apply IH].
  - cbn [tower_ctx] in *. cbn [lookup len] in at_. destruct (Nat.eqb_spec c (S (len (tower_ctx m j)))) as [->|]; [injection at_ as <-; cbn [dim len]; rewrite shape_dim; lia|].
    destruct (Nat.eqb_spec c (len (tower_ctx m j))); [injection at_ as <-; rewrite shape_dim; lia|]. specialize (IH at_ eq_). lia.
Qed.
Context (k : nat) (r_steady : 0 < k -> steady r).
Local Notation D := (tower_ctx m k).
Local Notation N := (len D).
Local Notation kap := (kappa_at k).
Local Notation at_ j := (S ((m + j) + (m + j))).
Lemma lookup_tower j : j <= k -> forall i, i < at_ j -> lookup D i = lookup (tower_ctx m j) i.
Proof.
  clear r_steady. induction 1 as [|k' le IH]; intros i lt; [reflexivity|]. cbn [tower_ctx]. rewrite !lookup_down by (cbn [len]; rewrite tower_len; lia). now apply IH.
Qed.
Lemma tower_y j : j < k -> lookup D (at_ j) = Some (shape m j) /\ lookup D (S (at_ j)) = Some (shape m (S j)).
Proof.
  intros lt. rewrite !(lookup_tower (S j)) by lia. cbn [tower_ctx]. split; [rewrite lookup_down by (cbn [len]; rewrite tower_len; lia)|]; [pose proof (lookup_top (tower_ctx m j) (shape m j)) as h|pose proof (lookup_top (extend (tower_ctx m j) (shape m j)) (shape m (S j))) as h; cbn [len] in h]; now rewrite tower_len in h.
Qed.
Lemma kappa_low j : j <= k -> forall i, i < at_ j -> sub_lookup kap i = sub_lookup (kappa_at j) i.
Proof. clear r_steady. induction 1 as [|k' le IH]; intros i lt; [reflexivity|]. cbn [kappa_at]. rewrite !sub_before by (cbn [sub_len]; rewrite kappa_len; lia). now apply IH. Qed.
Lemma kappa_pair j : j < k -> sub_lookup kap (at_ j) = cell_at j /\ sub_lookup kap (S (at_ j)) = cell_at (S j) /\ sub_lookup kap ((m + j) + (m + j)) = cell_at j.
Proof.
  intros lt. rewrite !(kappa_low (S j)) by lia. pose proof (kappa_last j) as l. cbn [kappa_at]. split; [|split].
  - rewrite sub_before by (cbn [sub_len]; rewrite kappa_len; lia). apply sub_last. apply kappa_len.
  - apply sub_last. cbn [sub_len]. now rewrite kappa_len.
  - now rewrite !sub_before by (cbn [sub_len]; rewrite kappa_len; lia).
Qed.
(* After k - j steps, tower_ctx m j is left. *)
Record down (j : nat) (s : Sub K) : Prop := {
  down_len : sub_len s = N;
  down_left : forall i, i < at_ j -> sub_lookup s i = var i;
  down_gone : forall i, at_ j <= i -> i < N -> is_left s i = false;
  down_in : forall i, i < N -> tm_in (at_ j) (sub_lookup s i) = true;
  down_kappa : forall i, i < N -> subst_tm (sub_lookup s i) kap = sub_lookup kap i }.
Lemma down_start : down k (ids N).
Proof.
  constructor; [apply ids_len|intros; apply ids_lookup|intros; rewrite tower_len in *; lia| |intros; now rewrite ids_lookup]. intros i lt. rewrite ids_lookup. cbn [tm_in]. rewrite tower_len in lt. now apply Nat.ltb_lt.
Qed.
Lemma down_next j s : j < k -> down (S j) s -> next all D s = Some (S (at_ j)).
Proof.
  intros lt d. pose proof (next_ok all D s) as h. destruct (tower_y j lt) as [_ e2]. assert (here : to_go all D s (S (at_ j)) = true) by (apply to_go_ok; split; [reflexivity|]; split; [apply (down_left _ _ d); lia|]; now exists (shape m j), (var ((m + j) + (m + j))), (var (at_ j))).
  assert (lN : S (at_ j) < N) by (rewrite tower_len; lia). destruct (next all D s) as [c|]; [|now rewrite h in here]. destruct h as [lc [gc top]]. f_equal. pose proof gc as gc'. apply to_go_ok in gc as (_ & kc & eq_).
  assert (lj : c < at_ (S j)) by (destruct (Nat.lt_ge_cases c (at_ (S j))) as [|ge]; [assumption|]; pose proof (down_gone _ _ d c ge lc) as no; apply is_left_ok in kc; congruence).
  specialize (top _ lN here). unfold level in top. rewrite e2, shape_dim in top. destruct eq_ as (B & a & b & ec). rewrite ec in top. rewrite (lookup_tower (S j)) in ec by (assumption || lia).
  destruct (tower_cells _ _ _ ec) as [u v]; [now exists B, a, b|]. specialize (v ltac:(lia)). rewrite tower_len in v. lia.
Qed.
Lemma down_take j s : j < k -> down (S j) s -> exists s', take r all D s (S (at_ j)) = Some s' /\ down j s'.
Proof.
  intros lt d. destruct (r_steady ltac:(lia)) as [r_subst r_solid]. destruct (tower_y j lt) as [_ e2]. assert (lN : S (at_ j) < N) by (rewrite tower_len; lia). set (y := at_ j) in *. set (u := var (K := K) ((m + j) + (m + j))).
  assert (low : forall A, ty_in (at_ (S j)) A = true -> subst_ty A s = A) by (intros A inA; apply (proj1 fixes); intros i hi; apply (down_left _ _ d); pose proof (proj1 (proj1 vars_below _ _) inA) as f; rewrite Forall_forall in f; now apply f).
  assert (one : subst_ty (shape m j) (set_var N y u) = shape m j).
  { apply (proj1 fixes). intros i hi. rewrite lookup_set by lia. pose proof (proj1 (proj1 vars_below _ _) (shape_in m j _ (le_n _))) as f. rewrite Forall_forall in f. specialize (f i hi). destruct (Nat.eqb_spec i y); [lia|reflexivity]. }
  set (st := step r N y (S y) (shape m j) u).
  assert (sa : forall i, i < N -> sub_lookup st i = if Nat.eqb i (S y) then r (shape m j) u else if Nat.eqb i y then u else var i) by (intros i hi; unfold st, step; rewrite put_at by exact hi; now rewrite one).
  assert (t : take r all D s (S y) = Some (compose s st)).
  { unfold take, entry. rewrite e2, low by (apply shape_in; lia). cbn [shape gone_end all Bool.eqb]. replace (Nat.ltb ((m + j) + (m + j)) (S ((m + j) + (m + j)))) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [tm_vars is_in existsb].
    replace (Nat.eqb (S ((m + j) + (m + j))) ((m + j) + (m + j))) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [orb].
    assert (no : is_in (S y) (ty_vars (shape (K := K) m (S j))) = false) by (apply (proj1 vars_in); apply shape_in; unfold y; lia). cbn [shape] in no. rewrite no. reflexivity. }
  assert (leN : at_ (S j) <= N) by (rewrite tower_len; lia).
  exists (compose s st). split; [exact t|]. destruct d as [dl dleft dgone din dk].
  assert (rin : tm_in y (r (shape m j) u) = true) by (apply r_in; [unfold y; lia|rewrite boundary_of; apply ids_in; unfold y; lia|unfold u; cbn [tm_in]; apply Nat.ltb_lt; unfold y; lia]).
  assert (stin : forall i, i < at_ (S j) -> tm_in y (sub_lookup st i) = true).
  { intros i hi. rewrite sa by (rewrite tower_len; lia). destruct (Nat.eqb_spec i (S y)); [exact rin|]. destruct (Nat.eqb_spec i y); unfold u; cbn [tm_in]; apply Nat.ltb_lt; unfold y in *; lia. }
  constructor.
  - now rewrite compose_len.
  - intros i hi. rewrite compose_at by (rewrite dl; lia). rewrite dleft by lia. cbn [subst_tm]. rewrite sa by lia. destruct (Nat.eqb_spec i (S y)); [unfold y in *; lia|]. destruct (Nat.eqb_spec i y); [unfold y in *; lia|reflexivity].
  - intros i ge hi. unfold is_left. rewrite compose_at by lia. destruct (Nat.lt_ge_cases i (at_ (S j))) as [l|g].
    + rewrite dleft by exact l. cbn [subst_tm]. rewrite sa by exact hi. destruct (Nat.eqb_spec i (S y)); [pose proof (r_solid (shape m j) u) as v; now destruct (r (shape m j) u)|]. destruct (Nat.eqb_spec i y) as [->|]; [apply Nat.eqb_neq; unfold y; lia|unfold y in *; lia].
    + assert (h : tm_in y (subst_tm (sub_lookup s i) st) = true).
      { pose proof (din i hi) as h. apply (proj1 (proj2 vars_below)). apply Forall_forall. intros x hx. apply vars_through in hx as [z [h1 h2]]. pose proof (proj1 (proj1 (proj2 vars_below) _ _) h) as f. rewrite Forall_forall in f. specialize (stin z (f z h1)). pose proof (proj1 (proj1 (proj2 vars_below) _ _) stin) as f'. rewrite Forall_forall in f'. now apply f'. }
      destruct (subst_tm (sub_lookup s i) st) as [z| |]; [|reflexivity..]. cbn [tm_in] in h. apply Nat.ltb_lt in h. apply Nat.eqb_neq. unfold y in *. lia.
  - intros i hi. rewrite compose_at by lia. pose proof (din i hi) as h. apply (proj1 (proj2 vars_below)). apply Forall_forall. intros x hx. apply vars_through in hx as [z [h1 h2]]. pose proof (proj1 (proj1 (proj2 vars_below) _ _) h) as f. rewrite Forall_forall in f. specialize (stin z (f z h1)). pose proof (proj1 (proj1 (proj2 vars_below) _ _) stin) as f'. rewrite Forall_forall in f'. now apply f'.
  - intros i hi. rewrite compose_at by lia. rewrite <- (dk i hi). rewrite (proj1 (proj2 assoc)) by (unfold st, step; rewrite put_len; exact (proj1 (proj2 (in_more _ _ leN)) _ (din i hi))).
    apply (proj1 (proj2 agree)). intros z hz. pose proof (proj1 (proj1 (proj2 vars_below) _ _) (din i hi)) as f. rewrite Forall_forall in f. specialize (f z hz). assert (zN : z < N) by (rewrite tower_len; lia).
    rewrite compose_at by (unfold st, step; rewrite put_len; exact zN). rewrite sa by exact zN. destruct (kappa_pair j lt) as (k1 & k2 & k3).
    destruct (Nat.eqb_spec z (S y)) as [->|]; [|destruct (Nat.eqb_spec z y) as [->|]; [unfold u; cbn [subst_tm]; unfold y; now rewrite k1, k3|reflexivity]].
    unfold y at 1. rewrite k2, cell_step, r_subst by (apply low_lists, last_low, shape_last). unfold u. cbn [subst_tm]. rewrite k3. f_equal. rewrite <- kappa_shape. apply (proj1 agree). intros x hx. apply kappa_low; [lia|]. pose proof (proj1 (proj1 vars_below _ _) (shape_in m j _ (le_n _))) as f'. rewrite Forall_forall in f'. specialize (f' x hx). lia.
Qed.
Lemma down_all j : j <= k -> forall fuel s, j <= fuel -> down j s -> exists s', reduce r all fuel D s = Some s' /\ down 0 s'.
Proof.
  induction j as [|j IH]; intros le fuel s f d.
  - exists s. split; [|exact d]. apply reduce_done, next_none. intros c lc. destruct (to_go all D s c) eqn:g; [|reflexivity]. exfalso. apply to_go_ok in g as (_ & kc & eq_).
    assert (l0 : c < at_ 0) by (destruct (Nat.lt_ge_cases c (at_ 0)) as [|ge]; [assumption|]; pose proof (down_gone _ _ d c ge lc) as no; apply is_left_ok in kc; congruence). destruct eq_ as (B & a & b & ec). rewrite (lookup_tower 0) in ec by (lia || assumption).
    destruct (tower_cells _ _ _ ec) as [u v]; [now exists B, a, b|]. pose proof (tower_pure m) as pure. revert ec pure. clear. generalize (tower_ctx m 0) as G. induction G as [|G IH C]; [discriminate|]. cbn [lookup pure_ctx]. intros at_ p. apply andb_true_iff in p as [p q].
    destruct (Nat.eqb c (len G)); [injection at_ as ->; discriminate|now apply IH].
  - destruct fuel as [|fuel]; [lia|]. cbn [reduce]. rewrite (down_next j s) by (assumption || lia). destruct (down_take j s) as [s1 [t d1]]; [lia|exact d|]. rewrite t. apply IH; [lia|lia|exact d1].
Qed.
Theorem contract_tower : contract r all D = Some (tower_ctx m 0, kap, ids (S (m + m))).
Proof.
  destruct (down_all k (le_n _) N (ids N)) as [s [e d]]; [rewrite tower_len; lia|exact down_start|]. destruct d as [dl dleft dgone din dk]. rewrite Nat.add_0_r in *.
  assert (small : S (m + m) <= N) by (rewrite tower_len; lia).
  assert (sk : s = kap).
  { apply sub_ext; [now rewrite dl, kappa_len, tower_len|]. intros i hi. rewrite dl in hi. rewrite <- (dk i hi). symmetry. apply (proj1 (proj2 fixes)). intros x hx. pose proof (proj1 (proj1 (proj2 vars_below) _ _) (din i hi)) as f. rewrite Forall_forall in f. specialize (f x hx).
    rewrite <- (dk x) by lia. rewrite dleft by lia. cbn [subst_tm]. rewrite (kappa_low 0) by lia. cbn [kappa_at]. apply ids_lookup. }
  assert (xs : filter (is_left s) (seq 0 N) = seq 0 (S (m + m))).
  { replace N with (S (m + m) + (N - S (m + m))) by lia. rewrite seq_app, filter_app. rewrite (filter_ext_in _ (fun _ => true)), filter_true; [|intros x hx; apply in_seq in hx; apply is_left_ok, dleft; lia].
    rewrite (filter_ext_in _ (fun _ => false)), filter_false; [apply app_nil_r|]. intros x hx. apply in_seq in hx. apply dgone; lia. }
  rewrite (contract_result r all D s _ e xs). cbn zeta. set (new := arguments (map _ (seq 0 N))).
  assert (nx : forall i, i < S (m + m) -> sub_lookup new i = var i) by (intros i hi; unfold new; rewrite lookup_list by lia; now rewrite index_seq).
  assert (ek : compose s new = kap).
  { rewrite sk. apply (proj2 (proj2 fixes)). intros i hi. apply nx. pose proof (proj1 (proj2 (proj2 vars_below) _ _) (proj2 (proj2 (tower_scope k)))) as f. rewrite Forall_forall in f. now apply f. }
  rewrite ek, (arguments_ids (S (m + m)) var) by reflexivity. f_equal. f_equal. f_equal. transitivity (context (map (entry base) (seq 0 (len base)))); [rewrite base_len; f_equal|apply context_entries]. apply map_ext_in. intros x hx. apply in_seq in hx.
  unfold entry. rewrite (lookup_tower 0) by lia. change (match lookup base x with Some A => A | None => star end) with (entry base x).
  apply (proj1 fixes). intros i hi. pose proof (entry_scope base x (tower_in m)) as f. apply vars_below in f. rewrite Forall_forall in f. specialize (f i hi). rewrite (kappa_low 0) by lia. apply ids_lookup.
Qed.
End Contraction.
End Tower.

(* The coherences over these contexts, computed *)
Section Computed.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_at := (refl_at cell).
Local Notation refl_ := (refl_ cell).
Local Notation v m k := (var (K := K) ((m + k) + (m + k))).
Lemma coherence_in (r : Ty K -> Tm K -> Tm K) D A s n : sub_in n s = true -> tm_in n (coherence cell r D A s) = true.
Proof. intros inside. unfold coherence. now destruct (option_map arranged (contract r all D)) as [[[? ?] ?]|]. Qed.
Lemma refl_at_in f n B u : 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (refl_at f B u) = true.
Proof. intros pos b t. destruct f as [|f]; [now apply Nat.ltb_lt|]. cbn [Contract.refl_at]. apply coherence_in. cbn [sub_in]. now rewrite b, t. Qed.
Lemma refl_in n B u : 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (refl_ B u) = true.
Proof. apply refl_at_in. Qed.
Lemma refl_steady f : steady (refl_at (S f)). Proof. split; [apply refl_at_subst|apply refl_at_no_var]. Qed.
Lemma refl_steady_ : steady refl_. Proof. split; [apply refl_subst|apply refl_no_var]. Qed.
Lemma base_pasting m : is_pasting (tower_ctx (K := K) m 0) = true.
Proof. assert (all : all_arrows (arrows (K := K) m) = true) by (induction m; cbn; auto). exact (proj1 (unit_shape (arrows m) all)). Qed.
Lemma coherence_tower r (r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true) m k (r_steady : 0 < k -> steady r) A s :
  coherence cell r (tower_ctx m k) A s = former (cell plain_name) (index (tower_ctx m k) A (tower_ctx m 0) (subst_ty A (kappa_at r m k)) (ids (S (m + m)))) s.
Proof. unfold coherence. rewrite (contract_tower r r_in m k r_steady). cbn [option_map]. now rewrite arranged_pasting by apply base_pasting. Qed.
Lemma type_dim (r : Ty K -> Tm K -> Tm K) m k : dim (type_at r m k) = m + k.
Proof. induction k as [|k IH]; [exact (shape_dim m 0)|]. rewrite type_step. cbn [dim]. rewrite IH. lia. Qed.
Lemma type_shape (r : Ty K -> Tm K -> Tm K) m k : generic (type_at r m k) = shape m k /\ poles (type_at r m k) = poles (shape (K := K) m k).
Proof.
  induction k as [|k [g p]]; [split; [exact (generic_of m 0)|reflexivity]|]. rewrite type_step. unfold generic, poles in *. cbn [shape sphere_at].
  destruct (sphere (type_at r m k)) as [[P G] s]. cbn [fst snd] in *. subst P G. destruct (sphere_shape (K := K) m k) as [e L]. rewrite e. cbn [fst snd]. unfold poles in L. rewrite e in L. cbn [fst] in L. rewrite L.
  split; [|reflexivity]. reflexivity.
Qed.
Lemma refl_at_shape f B m k u : generic B = shape m k -> poles B = poles (shape m k) ->
  refl_at (S f) B u = coherence cell (refl_at f) (tower_ctx m k) (eqv (shape m k) (v m k) (v m k)) (sub_extend (boundary B) u).
Proof. intros g p. cbn [Contract.refl_at]. rewrite g, p, poles_len. rewrite <- disk_shape. unfold disk. now rewrite generic_of. Qed.
Lemma stable m k : forall f, m + k <= f -> tower (refl_at f) m k = tower refl_ m k /\ kappa_at (refl_at f) m k = kappa_at refl_ m k.
Proof.
  induction k as [|k IH]; intros f le; [now split|]. destruct (IH f ltac:(lia)) as [a b].
  assert (t : type_at (refl_at f) m k = type_at refl_ m k) by (unfold type_at; now rewrite a).
  assert (c : cell_at (refl_at f) m k = cell_at refl_ m k) by (unfold cell_at; now rewrite a).
  assert (d : cell_at (refl_at f) m (S k) = cell_at refl_ m (S k)).
  { rewrite !cell_step, t, c. destruct f as [|f]; [lia|]. unfold Contract.refl_. rewrite type_dim. destruct (type_shape refl_ m k) as [g p].
    fold refl_. rewrite !(refl_at_shape _ _ m k) by assumption. rewrite !coherence_tower by (first [intros; now apply refl_at_in|intros pos; first [destruct f as [|f]; [lia|apply refl_steady]|destruct (m + k) eqn:e_; [lia|apply refl_steady]]]).
    destruct (IH f ltac:(lia)) as [_ ->]. now destruct (IH (m + k) ltac:(lia)) as [_ ->]. }
  split.
  - transitivity (type_at (refl_at f) m (S k), cell_at (refl_at f) m (S k)); [apply surjective_pairing|]. rewrite d, type_step, t, c. rewrite <- type_step. symmetry. apply surjective_pairing.
  - cbn [kappa_at]. now rewrite b, c, d.
Qed.
Local Notation T_ := (type_at refl_).
Local Notation rho := (cell_at refl_).
Local Notation kappa := (kappa_at refl_).
Lemma refl_of_shape B m k u : generic B = shape m k -> poles B = poles (shape m k) -> dim B = m + k ->
  refl_ B u = coh_ cell (tower_ctx m k) (eqv (shape m k) (v m k) (v m k)) (sub_extend (boundary B) u).
Proof.
  intros g p d. unfold Contract.refl_ at 1. rewrite d, (refl_at_shape _ _ m k) by assumption. unfold coh_. fold refl_. rewrite !coherence_tower; [|exact refl_in|intros _; exact refl_steady_|intros; now apply refl_at_in|intros pos; destruct (m + k) eqn:e_; [lia|apply refl_steady]].
  now destruct (stable m k (m + k) (Nat.le_refl _)) as [_ ->].
Qed.
Lemma cell_next m k : rho m (S k) = coh_ cell (tower_ctx m k) (eqv (shape m k) (v m k) (v m k)) (kappa m k).
Proof. rewrite cell_step. destruct (type_shape refl_ m k) as [g p]. rewrite (refl_of_shape _ m k) by (auto using type_dim). now rewrite boundary_at. Qed.
Lemma refl_type m k : subst_ty (eqv (shape m k) (v m k) (v m k)) (kappa m k) = T_ m (S k).
Proof. rewrite type_step. cbn [subst_ty subst_tm]. now rewrite kappa_shape, kappa_last. Qed.
End Computed.

(* The side condition after contraction *)
Section Sides.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Local Notation T_ := (type_at refl_).
Local Notation rho := (cell_at refl_).
Local Notation kappa := (kappa_at refl_).
Local Notation E := Empty_set.
Lemma read_arrows m : read_ty (arrows (K := K) m) = DesArity.disk_ty m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [arrows read_ty DesArity.disk_ty read_tm]. now rewrite IH. Qed.
Lemma read_base m : read_ctx (tower_ctx (K := K) m 0) = DesArity.disk m.
Proof.
  unfold tower_ctx, disk. induction m as [|m IH]; [reflexivity|]. pose proof (generic_of (K := K) m 0) as g. pose proof (generic_of (K := K) (S m) 0) as g'. cbn [shape] in *.
  rewrite g' in *. unfold poles. cbn [sphere_at arrows]. rewrite (proj1 (sphere_arrows m)). cbn [fst read_ctx]. rewrite g in IH. cbn [read_ctx] in IH. rewrite IH.
  change (arr (arrows m) (var (m + m)) (var (S (m + m)))) with (arrows (K := K) (S m)). rewrite !read_arrows. reflexivity.
Qed.
Lemma read_step m k : read_ty (T_ m (S k)) = Old.arr (read_ty (T_ m k)) (read_tm (rho m k)) (read_tm (rho m k)).
Proof. now rewrite type_step. Qed.
Lemma read_ends m k : m + k <> 0 -> GraySupport.ends_ok (DesArity.disk m) (read_ty (T_ m k)) = true.
Proof.
  intros pos. unfold GraySupport.ends_ok. destruct m as [|m].
  - destruct k as [|k]; [lia|]. replace (GraySupport.endpoints (read_ty (T_ 0 (S k)))) with (Some (Old.var (K := E) 0, Old.var (K := E) 0)); [reflexivity|]. clear pos.
    induction k as [|k IH]; [reflexivity|]. rewrite read_step. destruct (read_ty (T_ 0 (S k))) eqn:e; [discriminate IH|exact IH].
  - replace (GraySupport.endpoints (read_ty (T_ (S m) k))) with (Some (Old.var (K := E) 0, Old.var (K := E) 1)); [now rewrite DesIdentity.disk_objects|]. clear pos.
    induction k as [|k IH]; [unfold type_at; cbn [tower fst]; now rewrite read_arrows, DesIdentity.disk_endpoints|].
    rewrite read_step. destruct (read_ty (T_ (S m) k)) eqn:e; [discriminate IH|exact IH].
Qed.
Lemma read_type_cells m k i : 0 < m -> 2 <= i -> i < m + m \/ (i = m + m /\ 0 < k) -> In [i] (GraySupport.type_support (read_ty (T_ m k))).
Proof.
  intros pos low. induction k as [|k IH]; intros high.
  - unfold type_at. cbn [tower fst]. rewrite read_arrows. apply DesIdentity.disk_type_support; lia.
  - rewrite read_step. assert (shape_ : exists A t u, read_ty (T_ m k) = Old.arr A t u).
    { destruct k as [|k]; [|rewrite read_step; eauto]. unfold type_at. cbn [tower fst]. rewrite read_arrows. destruct m; [lia|]. cbn. eauto. }
    destruct shape_ as (A & t & u & e). rewrite e in *. cbn [GraySupport.type_support]. rewrite !in_app_iff.
    destruct (Nat.eq_dec k 0) as [->|other]; [|left; apply IH; lia]. destruct (Nat.eq_dec i (m + m)) as [->|]; [|left; apply IH; lia].
    right. left. unfold cell_at. cbn. now left.
Qed.
(* Two cells of type T_k with the same support are joined. For k = 0 it has to contain the top cell of the disk. *)
Lemma join m k t u : m + k <> 0 -> GraySupport.top_support t = GraySupport.top_support u -> (k = 0 -> In [m + m] (GraySupport.top_support t)) ->
  GraySupport.gray_coherence (DesArity.disk m) (read_ty (T_ m k)) t u = true.
Proof.
  intros pos same top_. assert (cells : exists A a b, read_ty (T_ m k) = Old.arr A a b).
  { destruct k as [|k]; [|rewrite read_step; eauto]. unfold type_at. cbn [tower fst]. rewrite read_arrows. destruct m; [lia|]. cbn. eauto. }
  unfold GraySupport.gray_coherence. unfold GraySupport.term_support. rewrite <- same. destruct cells as (A & a & b & e). rewrite e at 1. rewrite GraySupportFacts.coherence_case_one_full, (read_ends m k pos).
  cbn [andb]. rewrite andb_true_iff. split; [apply GraySupportFacts.support_eqb_spec; tauto|].
  unfold GraySupport.variable_full. apply forallb_forall. intros i present. apply in_seq in present as [_ high]. rewrite DesArity.disk_len, Nat.max_r in high by lia. apply orb_true_iff.
  destruct m as [|m]; [left; replace i with 0 by lia; reflexivity|]. rewrite DesIdentity.disk_objects. destruct i as [|[|i]]; [now left|now left|]. right.
  apply GraySupportFacts.uses_variable_spec. exists [S (S i)]. split; [|now left]. apply StrictReach.down_contains, in_app_iff.
  destruct (Nat.eq_dec (S (S i)) (S m + S m)) as [->|other]; [|right; apply read_type_cells; lia].
  destruct k as [|k]; [left; now apply top_|right; apply read_type_cells; lia].
Qed.
Lemma refl_side m k : side (tower_ctx m 0) (T_ m (S k)) = true.
Proof.
  rewrite type_step. destruct (Nat.eq_dec (m + k) 0) as [zero|pos].
  - assert (m = 0 /\ k = 0) as [-> ->] by lia. reflexivity.
  - assert (cells : side (tower_ctx m 0) (eqv (T_ m k) (rho m k) (rho m k)) = GraySupport.gray_coherence (read_ctx (tower_ctx (K := K) m 0)) (read_ty (T_ m k)) (read_tm (rho m k)) (read_tm (rho m k))).
    { unfold side. change (last_gaps (eqv (T_ m k) (rho m k) (rho m k))) with (last_gaps (T_ m k)). rewrite type_last. cbn [andb]. unfold side_cells.
      destruct k as [|k]; [destruct m; [lia|reflexivity]|]. rewrite type_step. reflexivity. }
    rewrite cells, read_base. apply join; auto. intros ->. now left.
Qed.
Lemma type_side m k : m + k <> 0 -> side (tower_ctx m 0) (T_ m k) = true.
Proof.
  destruct k as [|k]; [|intros _; apply refl_side]. destruct m as [|m]; [lia|]. intros _. unfold type_at. cbn [tower fst arrows]. unfold side. cbn [last_gaps]. rewrite arrows_last. cbn [andb side_cells read_tm]. rewrite read_base, read_arrows. apply DesUnits.disk_top_side.
Qed.

(* The arguments that are left are the variables of the disk *)
Fixpoint old_ids n : Old.Sub E := match n with 0 => Old.sub_empty | S n => Old.sub_extend (old_ids n) (Old.var n) end.
Lemma old_ids_id n : old_ids n = Old.id_sub_n E n. Proof. induction n; cbn; congruence. Qed.
Lemma pick_ids n s : (forall i, i < n -> Old.sub_lookup E s i = Old.var i) -> pick (ids (K := K) n) s = old_ids n.
Proof. induction n as [|n IH]; intros h; [reflexivity|]. cbn [ids pick old_ids]. rewrite IH by (intros; apply h; lia). now rewrite h by lia. Qed.
Lemma read_ids_lookup n i : Old.sub_lookup E (read_sub (ids (K := K) n)) i = Old.var i.
Proof.
  assert (L : forall n, Old.sub_len E (read_sub (ids (K := K) n)) = n) by (clear; induction n; cbn; auto).
  induction n as [|n IH]; [reflexivity|]. cbn [ids read_sub Old.sub_lookup read_tm]. rewrite L. destruct (Nat.eqb_spec i n); [now subst|exact IH].
Qed.
Lemma read_len (s : Sub K) : Old.sub_len E (read_sub s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma read_kappa m k i : i < S (m + m) -> Old.sub_lookup E (read_sub (kappa m k)) i = Old.var i.
Proof.
  intros lt. induction k as [|k IH]; [apply read_ids_lookup|]. cbn [kappa_at read_sub Old.sub_lookup Old.sub_len]. rewrite read_len, kappa_len.
  destruct (Nat.eqb_spec i (S (S (m + k + (m + k))))); [lia|]. destruct (Nat.eqb_spec i (S (m + k + (m + k)))); [lia|exact IH].
Qed.
Lemma read_coherence m k A : read_tm (coh_ cell (tower_ctx m k) A (kappa m k)) = Old.coh (DesArity.disk m) (read_ty (subst_ty A (kappa m k))) (old_ids (S (m + m))).
Proof. unfold coh_. rewrite coherence_tower by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]). cbn [read_tm index]. now rewrite read_base, pick_ids by (apply read_kappa). Qed.
(* The composite of one cell, and the cell *)
Lemma unit_side m k : m + k <> 0 -> side (tower_ctx m 0) (eqv (T_ m k) (coh_ cell (tower_ctx m k) (shape m k) (kappa m k)) (rho m k)) = true.
Proof.
  intros pos. set (t := coh_ cell (tower_ctx m k) (shape m k) (kappa m k)).
  assert (cells : side (tower_ctx m 0) (eqv (T_ m k) t (rho m k)) = GraySupport.gray_coherence (read_ctx (tower_ctx (K := K) m 0)) (read_ty (T_ m k)) (read_tm t) (read_tm (rho m k))).
  { unfold side. change (last_gaps (eqv (T_ m k) t (rho m k))) with (last_gaps (T_ m k)). rewrite type_last. cbn [andb]. unfold side_cells.
    destruct k as [|k]; [destruct m; [lia|reflexivity]|]. rewrite type_step. reflexivity. }
  rewrite cells, read_base. unfold t. rewrite read_coherence, kappa_shape. destruct k as [|k].
  - assert (e : GraySupport.top_support (Old.coh (DesArity.disk (K := E) m) (read_ty (T_ m 0)) (old_ids (S (m + m)))) = [[m + m]]).
    { change (T_ m 0) with (arrows (K := K) m). rewrite read_arrows, old_ids_id, DesUnits.unary_top. destruct m; [lia|reflexivity]. }
    apply join; [exact pos|rewrite e; reflexivity|intros _; rewrite e; now left].
  - apply join; [exact pos| |discriminate]. rewrite cell_next, read_coherence, refl_type. reflexivity.
Qed.
(* The pattern of refl over a shape is a CaTT pattern *)
Lemma refl_glob B m k u ix s : generic B = shape m k -> poles B = poles (shape m k) -> dim B = m + k ->
  refl_ B u = former (cell plain_name) ix s -> exists D A A0 keep, ix = index D A (tower_ctx m 0) A0 keep /\ globular_accept (tower_ctx m 0) A0 = true.
Proof.
  intros g p d e. rewrite (refl_of_shape cell B m k u g p d) in e. unfold coh_ in e. rewrite coherence_tower in e by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]).
  injection e as <- _. do 4 eexists. split; [reflexivity|]. unfold globular_accept. rewrite tower_pure, base_pasting. cbn [andb]. change (side (tower_ctx m 0) (subst_ty (eqv (shape m k) (var (K := K) ((m + k) + (m + k))) (var ((m + k) + (m + k)))) (kappa m k)) = true). rewrite refl_type. apply refl_side.
Qed.
End Sides.

(* The closed facts, for any table that has the rule *)
Section Facts.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).
Local Notation T_ := (type_at refl_).
Local Notation rho := (cell_at refl_).
Local Notation kappa := (kappa_at refl_).
Lemma pair_ok P G : ok_ctx P -> ok_ty P G -> let P2 := extend (extend P G) G in ok_ctx P2 * ok_ty P2 G * ok_tm P2 (var (len P)) G * ok_tm P2 (var (S (len P))) G.
Proof.
  intros w t P2. assert (w1 : ok_ctx (extend P G)) by now constructor. assert (t1 : ok_ty (extend P G) G) by now apply wk_ty. repeat split.
  - now constructor.
  - now apply wk_ty.
  - constructor. apply lookup_wk, lookup_last.
  - constructor. exact (lookup_last (extend P G) G).
Qed.
Lemma shape_ok m k : ok_ctx (poles (shape m k)) * ok_ty (poles (shape m k)) (shape m k).
Proof.
  induction k as [|k [w t]].
  - cbn [shape]. induction m as [|m [w t]]; [repeat constructor|]. destruct (pair_ok _ _ w t) as [[[a b] c] d]. rewrite (proj2 (sphere_arrows m)) in c, d.
    unfold poles. cbn [arrows sphere_at]. rewrite (proj1 (sphere_arrows m)). cbn [fst]. split; [exact a|]. constructor; auto. now destruct m.
  - destruct (pair_ok _ _ w t) as [[[a b] c] d]. rewrite poles_len in c, d. unfold poles. cbn [shape sphere_at]. rewrite (proj1 (sphere_shape m k)). cbn [fst]. split; [exact a|]. constructor; auto.
Qed.
Lemma tower_ok m k : ok_ctx (tower_ctx m k).
Proof. rewrite <- disk_shape. unfold disk. rewrite generic_of. constructor; apply shape_ok. Qed.
Lemma top_ok m k : ok_ty (tower_ctx m k) (shape m k) * ok_tm (tower_ctx m k) (var ((m + k) + (m + k))) (shape m k).
Proof.
  rewrite <- disk_shape. unfold disk. rewrite generic_of. split; [apply wk_ty; apply shape_ok|]. rewrite <- (poles_len (K := K) m k). constructor. apply lookup_last.
Qed.
Lemma mixed_shape m k : mixed_ty cell (same_name K T) (shape m k) = true.
Proof. induction k as [|k IH]; cbn [shape mixed_ty mixed_tm]; [induction m as [|m IH]; cbn [arrows mixed_ty mixed_tm]; auto; now rewrite IH|now rewrite IH]. Qed.
Lemma mixed_tower m k : mixed_ctx cell (same_name K T) (tower_ctx m k) = true.
Proof.
  rewrite <- disk_shape. unfold disk. rewrite generic_of. cbn [mixed_ctx]. rewrite mixed_shape, andb_true_r. induction k as [|k IH].
  - cbn [shape]. induction m as [|m IH]; [reflexivity|]. unfold poles. cbn [arrows sphere_at]. rewrite (proj1 (sphere_arrows m)). cbn [fst mixed_ctx]. rewrite IH. pose proof (mixed_shape m 0) as e. cbn [shape] in e. now rewrite e.
  - unfold poles. cbn [shape sphere_at]. rewrite (proj1 (sphere_shape m k)). cbn [fst mixed_ctx]. now rewrite IH, !mixed_shape.
Qed.
Lemma mixed_ids n : mixed_sub cell (same_name K T) (ids n) = true. Proof. induction n as [|n IH]; [reflexivity|]. cbn [ids mixed_sub mixed_tm]. now rewrite IH. Qed.
Local Notation dty := (pdeep_ty cell (same_name K T)). Local Notation dtm := (pdeep_tm cell (same_name K T)).
Lemma deep_shape m k : dty (shape m k) = true.
Proof. induction k as [|k IH]; cbn [shape pdeep_ty pdeep_tm]; [induction m as [|m IH]; cbn [arrows pdeep_ty pdeep_tm]; auto; now rewrite IH|now rewrite IH]. Qed.
Lemma deep_tower m k : pdeep_ctx cell (same_name K T) (tower_ctx m k) = true.
Proof. rewrite <- disk_shape. unfold disk. deepen. destruct (pdeep_sphere cell (same_name K T) _ (deep_shape m k)) as (h1 & h2 & _). now rewrite h1, h2. Qed.
Lemma deep_kappa m k : pdeep_sub cell (same_name K T) (kappa m k) = true.
Proof.
  assert (all : dty (T_ m k) = true /\ dtm (rho m k) = true /\ pdeep_sub cell (same_name K T) (kappa m k) = true); [|apply all].
  induction k as [|k (h1 & h2 & h3)]; [repeat split; [exact (deep_shape m 0)|apply pdeep_ids]|].
  assert (h4 : dtm (rho m (S k)) = true) by (rewrite cell_step; now apply (pdeep_refl cell (same_name K T) name_refl)).
  rewrite type_step. cbn [kappa_at]. deepen. now rewrite h1, h2, h3, h4.
Qed.
Lemma tower_coherence m k A G s : ok_sub (tower_ctx m 0) (kappa m k) (tower_ctx m k) -> pdeep_ty cell (same_name K T) A = true -> side (tower_ctx m 0) (subst_ty A (kappa m k)) = true ->
  ok_ty (tower_ctx m k) A -> ok_sub G s (tower_ctx m k) -> ok_tm G (coh_ cell (tower_ctx m k) A s) (subst_ty A s).
Proof.
  intros dk deep side_ dA args. pose proof (proj1 (pdeep_mixed cell (same_name K T)) A deep) as mixed. unfold coh_. rewrite coherence_tower by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]). eapply (by_row T).
  - apply rows; [|cbn [deep_index index]; now rewrite deep_tower, (proj1 (pdeep_subst cell (same_name K T)) _ _ deep (deep_kappa m k))]. unfold coh_rows. rewrite (plain_row cell (same_name K T) name_refl _ _ _ _ _ _ (full_pasting cell _ _ _ _ (contract_tower refl_ (refl_in cell) m k (fun _ => refl_steady_ cell)) (base_pasting m))).
    unfold globular_accept. rewrite !mixed_tower, mixed, tower_pure, base_pasting, side_. reflexivity.
  - exact dA.
  - exact (tower_ok m k).
  - cbn [premises]. constructor; [|constructor]. constructor; [exact (tower_ok m 0)|exact dk].
  - exact args.
  - reflexivity.
Qed.
Lemma refl_shape m k : ok_sub (tower_ctx m 0) (kappa m k) (tower_ctx m k) -> refl_good cell T (shape m k).
Proof.
  intros dk. unfold refl_good, top. rewrite generic_of, disk_shape, poles_len, (refl_of_shape cell (shape m k) m k _ (generic_of m k) eq_refl (shape_dim m k)), boundary_of.
  change (sub_extend (ids ?n) (var ?n)) with (ids (K := K) (S n)). rewrite <- (proj1 (subst_ids (S ((m + k) + (m + k)))) (eqv (shape m k) _ _)) at 2. destruct (top_ok m k) as [dT dv]. apply tower_coherence; [exact dk|..].
  - deepen. now rewrite deep_shape.
  - rewrite refl_type. apply refl_side.
  - constructor; auto.
  - rewrite <- (tower_len (K := K) m k). apply (ids_into K T); [auto|apply tower_ok].
Qed.
Lemma kappa_ok m k : ok_sub (tower_ctx m 0) (kappa m k) (tower_ctx m k) * ok_tm (tower_ctx m 0) (rho m k) (T_ m k) * ok_ty (tower_ctx m 0) (T_ m k).
Proof.
  induction k as [|k [[dk dr] dT]].
  - destruct (top_ok m 0) as [a b]. rewrite Nat.add_0_r in b. repeat split; [|exact b|exact a]. cbn [kappa_at]. rewrite <- (base_len (K := K) m). apply (ids_into K T); [auto|apply tower_ok].
  - assert (next : ok_tm (tower_ctx m 0) (rho m (S k)) (T_ m (S k))).
    { rewrite cell_step, type_step. apply refl_typed; auto using tower_ok, type_low. destruct (shape_facts cell T (T_ m k)) as [to _]. apply to. rewrite (proj1 (type_shape refl_ m k)). exact (refl_shape m k dk). }
    repeat split; [|exact next|rewrite type_step; now constructor]. cbn [kappa_at tower_ctx]. constructor; [constructor; [exact dk|now rewrite kappa_shape]|].
    rewrite type_step in next. cbn [shape subst_ty subst_tm]. rewrite (proj1 unused) by (rewrite kappa_len; apply shape_in; lia). rewrite kappa_shape.
    rewrite sub_before by (rewrite kappa_len; lia). rewrite kappa_last, sub_last by apply kappa_len. exact next.
Qed.
Theorem refl_every m k : refl_good cell T (shape m k). Proof. apply refl_shape, kappa_ok. Qed.
Lemma pattern_at m k : pattern cell (shape m k) = coh_ cell (tower_ctx m k) (shape m k) (ids (S ((m + k) + (m + k)))).
Proof. unfold pattern. now rewrite generic_of, disk_shape, tower_len. Qed.
Theorem pattern_every m k : m + k <> 0 -> pattern_good cell T (shape m k).
Proof.
  intros pos. unfold pattern_good. rewrite pattern_at, generic_of, disk_shape. split.
  - unfold coh_. rewrite coherence_tower by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]). unfold is_pattern, is_plain. rewrite name_refl, tower_len. apply (eqb_refl K (same_name K T) name_refl).
  - set (B := shape m k). rewrite <- (proj1 (subst_ids (S ((m + k) + (m + k)))) B) at 2. unfold B. destruct (top_ok m k) as [dT _]. apply tower_coherence; [apply kappa_ok|apply deep_shape| |exact dT|].
    + rewrite kappa_shape. now apply type_side.
    + rewrite <- (tower_len (K := K) m k). apply (ids_into K T); [auto|apply tower_ok].
Qed.
(* The composite of one cell is joined to the cell *)
Definition unit_cell (A : Ty K) : Tm K := coh_ cell (disk A) (eqv (generic A) (pattern cell A) (top A)) (ids (len (disk A))).
Theorem unit_every m k : m + k <> 0 -> ok_tm (disk (shape m k)) (unit_cell (shape m k)) (eqv (shape m k) (pattern cell (shape m k)) (top (shape m k))).
Proof.
  intros pos. unfold unit_cell, top. rewrite generic_of, disk_shape, tower_len, poles_len. set (A := eqv _ _ _). rewrite <- (proj1 (subst_ids (S ((m + k) + (m + k)))) A) at 2. destruct (top_ok m k) as [dT dv].
  pose proof (snd (pattern_every m k pos)) as dp. rewrite generic_of, disk_shape in dp. apply tower_coherence; [apply kappa_ok|..].
  - unfold A. deepen. now rewrite deep_shape, pattern_at, (pdeep_coh cell (same_name K T) name_refl _ _ _ (deep_tower m k) (deep_shape m k) (pdeep_ids _ _ _)).
  - unfold A. cbn [subst_ty subst_tm]. rewrite kappa_shape, kappa_last, pattern_at. unfold coh_. rewrite coherence_subst.
    rewrite <- (kappa_len refl_ m k) at 1. rewrite compose_ids. now apply unit_side.
  - unfold A. constructor; auto.
  - rewrite <- (tower_len (K := K) m k). apply (ids_into K T); [auto|apply tower_ok].
Qed.
End Facts.
