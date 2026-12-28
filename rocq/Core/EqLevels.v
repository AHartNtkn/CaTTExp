(* Levels of ≡ over any disk, and their contraction (S127 (i)): ContractShapes.v's
   towers with the disk of dimension m replaced by the disk of any type A₀ whose
   sphere is its own (sphere A₀ = (P₀, A₀, ids b)) and whose disk has no entry of
   type ≡. The disk of A₀ with j levels of ≡ is the disk of A₀ followed by j
   pairs: a cell v of the type so far, and a cell u ≡ v. Contracting the j cells
   u ≡ v leaves the disk of A₀. κ sends the i-th pair to ρ_i and ρ_{i+1} = r at ρ_i,
   where ρ_0 is the top cell of the disk, and the type becomes T_j, with
   T_{i+1} = (ρ_i ≡ ρ_i). The proofs are ContractShapes.v's, with b for m + m. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.Variables Core.ContractRun Core.ContractInduction Core.ContractShapes.
Import ListNotations.

Section Levels.
Context {K : Type}.
Variables (P0 : Ctx K) (A0 : Ty K) (b : nat).
Hypothesis sph : sphere A0 = (P0, A0, ids b).
Hypothesis plen : len P0 = b.
Hypothesis base_in : ctx_in (extend P0 A0) = true.
Hypothesis base_lists : lists_at false A0 = true.
Hypothesis base_no_eqv : forall c B x y, lookup (extend P0 A0) c <> Some (eqv B x y).

Fixpoint eshape (j : nat) : Ty K := match j with 0 => A0 | S j => eqv (eshape j) (var (b + j + j)) (var (S (b + j + j))) end.
Fixpoint etower (j : nat) : Ctx K := match j with 0 => extend P0 A0 | S j => extend (extend (etower j) (eshape j)) (eshape (S j)) end.
Lemma sphere_eshape j : sphere (eshape j) = (poles (eshape j), eshape j, ids (b + j + j)) /\ len (poles (eshape j)) = b + j + j.
Proof.
  induction j as [|j [IH L]].
  - unfold poles. cbn [eshape]. rewrite sph. cbn [fst]. split; [rewrite !Nat.add_0_r; reflexivity|rewrite plen; lia].
  - unfold poles in *. cbn [eshape sphere_at]. destruct (sphere (eshape j)) as [[P G] s]. cbn [fst] in *. injection IH as -> ->.
    cbn [fst snd len]. rewrite L. split; [|lia]. replace (b + S j + S j) with (S (S (b + j + j))) by lia. reflexivity.
Qed.
Lemma egeneric j : generic (eshape j) = eshape j. Proof. unfold generic. now rewrite (proj1 (sphere_eshape j)). Qed.
Lemma eboundary j : boundary (eshape j) = ids (b + j + j). Proof. unfold boundary. now rewrite (proj1 (sphere_eshape j)). Qed.
Lemma epoles_len j : len (poles (eshape j)) = b + j + j. Proof. apply sphere_eshape. Qed.
Lemma edisk j : disk (eshape j) = etower j.
Proof.
  unfold disk. rewrite egeneric. induction j as [|j IH]; [unfold poles; cbn [eshape etower]; now rewrite sph|].
  cbn [etower]. rewrite <- IH. f_equal. unfold poles at 1. cbn [eshape sphere_at]. now rewrite (proj1 (sphere_eshape j)).
Qed.
Lemma etower_len j : len (etower j) = S (b + j + j).
Proof. rewrite <- edisk. unfold disk. cbn [len]. now rewrite epoles_len. Qed.
Lemma A0_in : ty_in b A0 = true.
Proof. cbn [ctx_in] in base_in. apply andb_true_iff in base_in as [_ h]. now rewrite plen in h. Qed.
Lemma eshape_in j n : b + j + j <= n -> ty_in n (eshape j) = true.
Proof.
  revert n. induction j as [|j IH]; intros n le; cbn [eshape].
  - refine (proj1 (in_more _ _ _) _ A0_in). lia.
  - cbn [ty_in tm_in]. rewrite IH by lia. cbn [andb]. rewrite andb_true_iff, !Nat.ltb_lt. lia.
Qed.
Lemma eshape_lists j : lists_at false (eshape j) = true.
Proof. induction j as [|j IH]; [exact base_lists|exact IH]. Qed.

Lemma edim j : dim (eshape j) = dim A0 + j. Proof. induction j as [|j IH]; cbn [eshape dim]; lia. Qed.

Section Contraction.
Context (r : Ty K -> Tm K -> Tm K).
Hypothesis r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true.
Fixpoint etw (j : nat) : Ty K * Tm K := match j with 0 => (A0, var b) | S j => let '(T, p) := etw j in (eqv T p p, r T p) end.
Definition etype j := fst (etw j).
Definition ecell j := snd (etw j).
Fixpoint ekappa (j : nat) : Sub K := match j with 0 => ids (S b) | S j => sub_extend (sub_extend (ekappa j) (ecell j)) (ecell (S j)) end.
Lemma etype_step j : etype (S j) = eqv (etype j) (ecell j) (ecell j). Proof. unfold etype, ecell. cbn [etw]. now destruct (etw j). Qed.
Lemma ecell_step j : ecell (S j) = r (etype j) (ecell j). Proof. unfold etype, ecell. cbn [etw]. now destruct (etw j). Qed.
Lemma ekappa_len j : sub_len (ekappa j) = S (b + j + j).
Proof. induction j as [|j IH]; cbn [ekappa sub_len]; [rewrite ids_len|rewrite IH]; lia. Qed.
Lemma ekappa_first i j : j < S b -> sub_lookup (ekappa i) j = var j.
Proof. intros l. induction i as [|i IH]; [apply ids_lookup|]. cbn [ekappa]. rewrite !sub_before by (cbn [sub_len]; rewrite ekappa_len; lia). exact IH. Qed.
Lemma eboundary_at j : sub_extend (boundary (etype j)) (ecell j) = ekappa j.
Proof.
  induction j as [|j IH]; [unfold etype, ecell; cbn [etw fst snd ekappa]; unfold boundary; rewrite sph; reflexivity|].
  rewrite etype_step. cbn [ekappa]. rewrite <- IH. f_equal. unfold boundary. cbn [sphere_at]. now destruct (sphere (etype j)) as [[P G] s].
Qed.
Lemma etower_scope j : ty_in (S b) (etype j) = true /\ tm_in (S b) (ecell j) = true /\ sub_in (S b) (ekappa j) = true.
Proof.
  induction j as [|j (h1 & h2 & h3)].
  - unfold etype, ecell. cbn [etw fst snd ekappa]. split; [exact (eshape_in 0 (S b) ltac:(lia))|]. split; [apply Nat.ltb_lt; lia|now apply ids_in].
  - rewrite etype_step. assert (d : tm_in (S b) (ecell (S j)) = true).
    { rewrite ecell_step. apply r_in; [lia| |exact h2]. rewrite <- eboundary_at in h3. cbn [sub_in] in h3. now apply andb_true_iff in h3 as [h3 _]. }
    cbn [ty_in ekappa sub_in]. now rewrite h1, h2, h3, d.
Qed.
Lemma ekappa_last j : sub_lookup (ekappa j) (b + j + j) = ecell j.
Proof. rewrite <- eboundary_at. pose proof (ekappa_len j) as L. rewrite <- eboundary_at in L. cbn [sub_len] in L. apply sub_last. lia. Qed.
Lemma ekappa_more j A s t : ty_in (S (b + j + j)) A = true -> subst_ty A (sub_extend (sub_extend (ekappa j) s) t) = subst_ty A (ekappa j).
Proof. intros inside. rewrite !(proj1 unused); [reflexivity|..]; cbn [sub_len]; rewrite ekappa_len; [exact inside|]. exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ inside). Qed.
Lemma ekappa_shape j : subst_ty (eshape j) (ekappa j) = etype j.
Proof.
  induction j as [|j IH]; [unfold etype; cbn [etw fst ekappa eshape]; apply (proj1 (subst_ids _))|].
  rewrite etype_step. cbn [eshape ekappa subst_ty]. rewrite ekappa_more by (apply eshape_in; lia). rewrite IH.
  assert (one : forall t, sub_lookup (sub_extend (sub_extend (ekappa j) (ecell j)) t) (b + j + j) = ecell j).
  { intros t. rewrite !sub_before by (cbn [sub_len]; rewrite ekappa_len; lia). apply ekappa_last. }
  cbn [subst_tm]. rewrite one. f_equal. rewrite sub_before by (cbn [sub_len]; rewrite ekappa_len; lia). apply sub_last. apply ekappa_len.
Qed.

Local Abbreviation base := (etower 0).
Lemma ebase_len : len base = S b. Proof. rewrite etower_len. lia. Qed.
(* An entry of type ≡ has dimension at most dim A₀ + j, and only the last one has it. *)
Lemma etower_cells j c A : lookup (etower j) c = Some A -> (exists B x y, A = eqv B x y) -> dim A <= dim A0 + j /\ (dim A = dim A0 + j -> S c = len (etower j)).
Proof.
  induction j as [|j IH]; intros at_ eq_.
  - exfalso. destruct eq_ as (B & x & y & ->). exact (base_no_eqv c B x y at_).
  - assert (dj : forall i, dim (eshape i) = dim A0 + i) by (clear; induction i as [|i IH]; cbn [eshape dim]; lia).
    cbn [etower] in *. cbn [lookup len] in at_. destruct (Nat.eqb_spec c (S (len (etower j)))) as [->|]; [injection at_ as <-; cbn [eshape dim]; rewrite dj; cbn [len]; lia|].
    destruct (Nat.eqb_spec c (len (etower j))); [injection at_ as <-; rewrite dj; lia|]. specialize (IH at_ eq_). lia.
Qed.
Context (k : nat) (r_steady : 0 < k -> steady r).
Local Abbreviation D := (etower k).
Local Abbreviation N := (len D).
Local Abbreviation kap := (ekappa k).
Local Abbreviation at_ j := (S (b + j + j)).
Lemma lookup_etower j : j <= k -> forall i, i < at_ j -> lookup D i = lookup (etower j) i.
Proof.
  clear r_steady. induction 1 as [|k' le IH]; intros i lt; [reflexivity|]. cbn [etower]. rewrite !lookup_down by (cbn [len]; rewrite etower_len; lia). now apply IH.
Qed.
Lemma etower_y j : j < k -> lookup D (at_ j) = Some (eshape j) /\ lookup D (S (at_ j)) = Some (eshape (S j)).
Proof.
  intros lt. rewrite !(lookup_etower (S j)) by lia. cbn [etower]. split; [rewrite lookup_down by (cbn [len]; rewrite etower_len; lia)|]; [pose proof (lookup_top (etower j) (eshape j)) as h|pose proof (lookup_top (extend (etower j) (eshape j)) (eshape (S j))) as h; cbn [len] in h]; now rewrite etower_len in h.
Qed.
Lemma ekappa_low j : j <= k -> forall i, i < at_ j -> sub_lookup kap i = sub_lookup (ekappa j) i.
Proof. clear r_steady. induction 1 as [|k' le IH]; intros i lt; [reflexivity|]. cbn [ekappa]. rewrite !sub_before by (cbn [sub_len]; rewrite ekappa_len; lia). now apply IH. Qed.
Lemma ekappa_pair j : j < k -> sub_lookup kap (at_ j) = ecell j /\ sub_lookup kap (S (at_ j)) = ecell (S j) /\ sub_lookup kap (b + j + j) = ecell j.
Proof.
  intros lt. rewrite !(ekappa_low (S j)) by lia. pose proof (ekappa_last j) as l. cbn [ekappa]. split; [|split].
  - rewrite sub_before by (cbn [sub_len]; rewrite ekappa_len; lia). apply sub_last. apply ekappa_len.
  - apply sub_last. cbn [sub_len]. now rewrite ekappa_len.
  - now rewrite !sub_before by (cbn [sub_len]; rewrite ekappa_len; lia).
Qed.
Record edown (j : nat) (s : Sub K) : Prop := {
  edown_len : sub_len s = N;
  edown_left : forall i, i < at_ j -> sub_lookup s i = var i;
  edown_gone : forall i, at_ j <= i -> i < N -> is_left s i = false;
  edown_in : forall i, i < N -> tm_in (at_ j) (sub_lookup s i) = true;
  edown_kappa : forall i, i < N -> subst_tm (sub_lookup s i) kap = sub_lookup kap i }.
Lemma edown_start : edown k (ids N).
Proof.
  constructor; [apply ids_len|intros; apply ids_lookup|intros; rewrite etower_len in *; lia| |intros; now rewrite ids_lookup]. intros i lt. rewrite ids_lookup. cbn [tm_in]. rewrite etower_len in lt. now apply Nat.ltb_lt.
Qed.
Lemma edown_next j s : j < k -> edown (S j) s -> next all D s = Some (S (at_ j)).
Proof.
  intros lt d. pose proof (next_ok all D s) as h. destruct (etower_y j lt) as [_ e2]. assert (here : to_go all D s (S (at_ j)) = true) by (apply to_go_ok; split; [reflexivity|]; split; [apply (edown_left _ _ d); lia|]; now exists (eshape j), (var (b + j + j)), (var (at_ j))).
  assert (lN : S (at_ j) < N) by (rewrite etower_len; lia). destruct (next all D s) as [c|]; [|now rewrite h in here]. destruct h as [lc [gc top]]. f_equal. pose proof gc as gc'. apply to_go_ok in gc as (_ & kc & eq_).
  assert (lj : c < at_ (S j)) by (destruct (Nat.lt_ge_cases c (at_ (S j))) as [|ge]; [assumption|]; pose proof (edown_gone _ _ d c ge lc) as no; apply is_left_ok in kc; congruence).
  specialize (top _ lN here). unfold level in top. rewrite e2, edim in top. destruct eq_ as (B & x & y & ec). rewrite ec in top. rewrite (lookup_etower (S j)) in ec by (assumption || lia).
  destruct (etower_cells _ _ _ ec) as [u v]; [now exists B, x, y|]. specialize (v ltac:(lia)). rewrite etower_len in v. lia.
Qed.
Lemma edown_take j s : j < k -> edown (S j) s -> exists s', take r all D s (S (at_ j)) = Some s' /\ edown j s'.
Proof.
  intros lt d. destruct (r_steady ltac:(lia)) as [r_subst r_solid]. destruct (etower_y j lt) as [_ e2]. assert (lN : S (at_ j) < N) by (rewrite etower_len; lia). set (y := at_ j) in *. set (u := var (K := K) (b + j + j)).
  assert (low : forall A, ty_in (at_ (S j)) A = true -> subst_ty A s = A) by (intros A inA; apply (proj1 fixes); intros i hi; apply (edown_left _ _ d); pose proof (proj1 (proj1 vars_below _ _) inA) as f; rewrite Forall_forall in f; now apply f).
  assert (one : subst_ty (eshape j) (set_var N y u) = eshape j).
  { apply (proj1 fixes). intros i hi. rewrite lookup_set by lia. pose proof (proj1 (proj1 vars_below _ _) (eshape_in j _ (le_n _))) as f. rewrite Forall_forall in f. specialize (f i hi). destruct (Nat.eqb_spec i y); [lia|reflexivity]. }
  set (st := step r N y (S y) (eshape j) u).
  assert (sa : forall i, i < N -> sub_lookup st i = if Nat.eqb i (S y) then r (eshape j) u else if Nat.eqb i y then u else var i) by (intros i hi; unfold st, step; rewrite put_at by exact hi; now rewrite one).
  assert (t : take r all D s (S y) = Some (compose s st)).
  { unfold take, entry. rewrite e2, low by (apply eshape_in; lia). cbn [eshape gone_end all Bool.eqb]. replace (Nat.ltb (b + j + j) (S (b + j + j))) with true by (symmetry; apply Nat.ltb_lt; lia). cbn [tm_vars is_in existsb].
    replace (Nat.eqb (S (b + j + j)) (b + j + j)) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [orb].
    assert (no : is_in (S y) (ty_vars (eshape (S j))) = false) by (apply (proj1 vars_in); apply eshape_in; unfold y; lia). cbn [eshape] in no. rewrite no. reflexivity. }
  assert (leN : at_ (S j) <= N) by (rewrite etower_len; lia).
  exists (compose s st). split; [exact t|]. destruct d as [dl dleft dgone din dk].
  assert (rin : tm_in y (r (eshape j) u) = true) by (apply r_in; [unfold y; lia|rewrite eboundary; apply ids_in; unfold y; lia|unfold u; cbn [tm_in]; apply Nat.ltb_lt; unfold y; lia]).
  assert (stin : forall i, i < at_ (S j) -> tm_in y (sub_lookup st i) = true).
  { intros i hi. rewrite sa by (rewrite etower_len; lia). destruct (Nat.eqb_spec i (S y)); [exact rin|]. destruct (Nat.eqb_spec i y); unfold u; cbn [tm_in]; apply Nat.ltb_lt; unfold y in *; lia. }
  constructor.
  - now rewrite compose_len.
  - intros i hi. rewrite compose_at by (rewrite dl; lia). rewrite dleft by lia. cbn [subst_tm]. rewrite sa by lia. destruct (Nat.eqb_spec i (S y)); [unfold y in *; lia|]. destruct (Nat.eqb_spec i y); [unfold y in *; lia|reflexivity].
  - intros i ge hi. unfold is_left. rewrite compose_at by lia. destruct (Nat.lt_ge_cases i (at_ (S j))) as [l|g].
    + rewrite dleft by exact l. cbn [subst_tm]. rewrite sa by exact hi. destruct (Nat.eqb_spec i (S y)); [pose proof (r_solid (eshape j) u) as v; now destruct (r (eshape j) u)|]. destruct (Nat.eqb_spec i y) as [->|]; [apply Nat.eqb_neq; unfold y; lia|unfold y in *; lia].
    + assert (h : tm_in y (subst_tm (sub_lookup s i) st) = true).
      { pose proof (din i hi) as h. apply (proj1 (proj2 vars_below)). apply Forall_forall. intros x hx. apply vars_through in hx as [z [h1 h2]]. pose proof (proj1 (proj1 (proj2 vars_below) _ _) h) as f. rewrite Forall_forall in f. specialize (stin z (f z h1)). pose proof (proj1 (proj1 (proj2 vars_below) _ _) stin) as f'. rewrite Forall_forall in f'. now apply f'. }
      destruct (subst_tm (sub_lookup s i) st) as [z| |]; [|reflexivity..]. cbn [tm_in] in h. apply Nat.ltb_lt in h. apply Nat.eqb_neq. unfold y in *. lia.
  - intros i hi. rewrite compose_at by lia. pose proof (din i hi) as h. apply (proj1 (proj2 vars_below)). apply Forall_forall. intros x hx. apply vars_through in hx as [z [h1 h2]]. pose proof (proj1 (proj1 (proj2 vars_below) _ _) h) as f. rewrite Forall_forall in f. specialize (stin z (f z h1)). pose proof (proj1 (proj1 (proj2 vars_below) _ _) stin) as f'. rewrite Forall_forall in f'. now apply f'.
  - intros i hi. rewrite compose_at by lia. rewrite <- (dk i hi). rewrite (proj1 (proj2 assoc)) by (unfold st, step; rewrite put_len; exact (proj1 (proj2 (in_more _ _ leN)) _ (din i hi))).
    apply (proj1 (proj2 agree)). intros z hz. pose proof (proj1 (proj1 (proj2 vars_below) _ _) (din i hi)) as f. rewrite Forall_forall in f. specialize (f z hz). assert (zN : z < N) by (rewrite etower_len; lia).
    rewrite compose_at by (unfold st, step; rewrite put_len; exact zN). rewrite sa by exact zN. destruct (ekappa_pair j lt) as (k1 & k2 & k3).
    destruct (Nat.eqb_spec z (S y)) as [->|]; [|destruct (Nat.eqb_spec z y) as [->|]; [unfold u; cbn [subst_tm]; unfold y; now rewrite k1, k3|reflexivity]].
    unfold y at 1. rewrite k2, ecell_step, r_subst by (apply eshape_lists). unfold u. cbn [subst_tm]. rewrite k3. f_equal. rewrite <- ekappa_shape. apply (proj1 agree). intros x hx. apply ekappa_low; [lia|]. pose proof (proj1 (proj1 vars_below _ _) (eshape_in j _ (le_n _))) as f'. rewrite Forall_forall in f'. specialize (f' x hx). lia.
Qed.
Lemma edown_all j : j <= k -> forall fuel s, j <= fuel -> edown j s -> exists s', reduce r all fuel D s = Some s' /\ edown 0 s'.
Proof.
  induction j as [|j IH]; intros le fuel s f d.
  - exists s. split; [|exact d]. apply reduce_done, next_none. intros c lc. destruct (to_go all D s c) eqn:g; [|reflexivity]. exfalso. apply to_go_ok in g as (_ & kc & eq_).
    assert (l0 : c < at_ 0) by (destruct (Nat.lt_ge_cases c (at_ 0)) as [|ge]; [assumption|]; pose proof (edown_gone _ _ d c ge lc) as no; apply is_left_ok in kc; congruence). destruct eq_ as (B & x & y & ec). rewrite (lookup_etower 0) in ec by (lia || assumption).
    exact (base_no_eqv c B x y ec).
  - destruct fuel as [|fuel]; [lia|]. cbn [reduce]. rewrite (edown_next j s) by (assumption || lia). destruct (edown_take j s) as [s1 [t d1]]; [lia|exact d|]. rewrite t. apply IH; [lia|lia|exact d1].
Qed.
Theorem contract_etower : contract r all D = Some (base, kap, ids (S b)).
Proof.
  destruct (edown_all k (le_n _) N (ids N)) as [s [e d]]; [rewrite etower_len; lia|exact edown_start|]. destruct d as [dl dleft dgone din dk]. rewrite ?Nat.add_0_r in *.
  assert (small : S b <= N) by (rewrite etower_len; lia).
  assert (sk : s = kap).
  { apply sub_ext; [now rewrite dl, ekappa_len, etower_len|]. intros i hi. rewrite dl in hi. rewrite <- (dk i hi). symmetry. apply (proj1 (proj2 fixes)). intros x hx. pose proof (proj1 (proj1 (proj2 vars_below) _ _) (din i hi)) as f. rewrite Forall_forall in f. specialize (f x hx).
    rewrite <- (dk x) by lia. rewrite dleft by lia. cbn [subst_tm]. rewrite (ekappa_low 0) by lia. cbn [ekappa]. apply ids_lookup. }
  assert (xs : filter (is_left s) (seq 0 N) = seq 0 (S b)).
  { replace N with (S b + (N - S b)) by lia. rewrite seq_app, filter_app. rewrite (filter_ext_in _ (fun _ => true)), filter_true; [|intros x hx; apply in_seq in hx; apply is_left_ok, dleft; lia].
    rewrite (filter_ext_in _ (fun _ => false)), filter_false; [apply app_nil_r|]. intros x hx. apply in_seq in hx. apply dgone; lia. }
  rewrite (contract_result r all D s _ e xs). cbn zeta. set (new := arguments (map _ (seq 0 N))).
  assert (nx : forall i, i < S b -> sub_lookup new i = var i) by (intros i hi; unfold new; rewrite lookup_list by lia; now rewrite index_seq).
  assert (ek : compose s new = kap).
  { rewrite sk. apply (proj2 (proj2 fixes)). intros i hi. apply nx. pose proof (proj1 (proj2 (proj2 vars_below) _ _) (proj2 (proj2 (etower_scope k)))) as f. rewrite Forall_forall in f. now apply f. }
  rewrite ek, (arguments_ids (S b) var) by reflexivity. f_equal. f_equal. f_equal. transitivity (context (map (entry base) (seq 0 (len base)))); [rewrite ebase_len; f_equal|apply context_entries]. apply map_ext_in. intros x hx. apply in_seq in hx.
  unfold entry. rewrite (lookup_etower 0) by lia. change (match lookup base x with Some A => A | None => star end) with (entry base x).
  apply (proj1 fixes). intros i hi. pose proof (entry_scope base x base_in) as f. apply vars_below in f. rewrite Forall_forall in f. specialize (f i hi). rewrite (ekappa_low 0) by lia. apply ids_lookup.
Qed.
End Contraction.

(* The coherences over these contexts, computed (ContractShapes.v, Computed) *)
Section Computed.
Context (cell : coh_name -> K).
Hypothesis base_kept : is_pasting (extend P0 A0) || negb (pure_ctx (extend P0 A0)) = true.
Local Abbreviation refl_at := (refl_at cell).
Local Abbreviation refl_ := (refl_ cell).
Local Abbreviation v j := (var (K := K) (b + j + j)).
Local Abbreviation d0 := (dim A0).
Lemma coherence_etower r (r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true) j (r_steady : 0 < j -> steady r) A s :
  coherence cell r (etower j) A s = former (cell plain_name) (index (etower j) A (etower 0) (subst_ty A (ekappa r j)) (ids (S b))) s.
Proof. unfold coherence. rewrite (contract_etower r r_in j r_steady). cbn [option_map]. unfold arranged. cbn [etower]. now rewrite base_kept. Qed.
Lemma etype_dim (r : Ty K -> Tm K -> Tm K) j : dim (etype r j) = d0 + j.
Proof. induction j as [|j IH]; [unfold etype; cbn; lia|]. rewrite etype_step. cbn [dim]. rewrite IH. lia. Qed.
Lemma etype_shape (r : Ty K -> Tm K -> Tm K) j : generic (etype r j) = eshape j /\ poles (etype r j) = poles (eshape j).
Proof.
  induction j as [|j [g p]]; [split; [exact (egeneric 0)|reflexivity]|]. rewrite etype_step. unfold generic, poles in *. cbn [eshape sphere_at].
  destruct (sphere (etype r j)) as [[P G] s]. cbn [fst snd] in *. subst P G. destruct (sphere_eshape j) as [e L]. rewrite e. cbn [fst snd]. unfold poles in L. rewrite e in L. cbn [fst] in L. rewrite L.
  split; reflexivity.
Qed.
Lemma erefl_at_shape f B j u : generic B = eshape j -> poles B = poles (eshape j) ->
  refl_at (S f) B u = coherence cell (refl_at f) (etower j) (eqv (eshape j) (v j) (v j)) (sub_extend (boundary B) u).
Proof. intros g p. cbn [Contract.refl_at]. rewrite g, p, epoles_len. rewrite <- edisk. unfold disk. now rewrite egeneric. Qed.
Lemma estable j : forall f, d0 + j <= f -> etw (refl_at f) j = etw refl_ j /\ ekappa (refl_at f) j = ekappa refl_ j.
Proof.
  induction j as [|j IH]; intros f le; [now split|]. destruct (IH f ltac:(lia)) as [a b'].
  assert (t : etype (refl_at f) j = etype refl_ j) by (unfold etype; now rewrite a).
  assert (c : ecell (refl_at f) j = ecell refl_ j) by (unfold ecell; now rewrite a).
  assert (d : ecell (refl_at f) (S j) = ecell refl_ (S j)).
  { rewrite !ecell_step, t, c. destruct f as [|f]; [lia|]. unfold Contract.refl_. rewrite etype_dim. destruct (etype_shape refl_ j) as [g p].
    fold refl_. rewrite !(erefl_at_shape _ _ j) by assumption. rewrite !coherence_etower by (first [intros; now apply refl_at_in|intros pos; first [destruct f as [|f]; [lia|apply refl_steady]|destruct (d0 + j) eqn:e_; [lia|apply refl_steady]]]).
    destruct (IH f ltac:(lia)) as [_ ->]. now destruct (IH (d0 + j) ltac:(lia)) as [_ ->]. }
  split.
  - transitivity (etype (refl_at f) (S j), ecell (refl_at f) (S j)); [apply surjective_pairing|]. rewrite d, etype_step, t, c. rewrite <- etype_step. symmetry. apply surjective_pairing.
  - cbn [ekappa]. now rewrite b', c, d.
Qed.
Local Abbreviation T_ := (etype refl_).
Local Abbreviation rho := (ecell refl_).
Local Abbreviation kappa := (ekappa refl_).
Lemma erefl_of_shape B j u : generic B = eshape j -> poles B = poles (eshape j) -> dim B = d0 + j ->
  refl_ B u = coh_ cell (etower j) (eqv (eshape j) (v j) (v j)) (sub_extend (boundary B) u).
Proof.
  intros g p d. unfold Contract.refl_ at 1. rewrite d, (erefl_at_shape _ _ j) by assumption. unfold coh_. fold refl_. rewrite !coherence_etower; [|exact (refl_in cell)|intros _; exact (refl_steady_ cell)|intros; now apply refl_at_in|intros pos; destruct (d0 + j) eqn:e_; [lia|apply refl_steady]].
  now destruct (estable j (d0 + j) (Nat.le_refl _)) as [_ ->].
Qed.
Lemma ecell_next j : rho (S j) = coh_ cell (etower j) (eqv (eshape j) (v j) (v j)) (kappa j).
Proof. rewrite ecell_step. destruct (etype_shape refl_ j) as [g p]. rewrite (erefl_of_shape _ j) by (auto using etype_dim). now rewrite eboundary_at. Qed.
Lemma erefl_type j : subst_ty (eqv (eshape j) (v j) (v j)) (kappa j) = T_ (S j).
Proof. rewrite etype_step. cbn [subst_ty subst_tm]. now rewrite ekappa_shape, ekappa_last. Qed.
(* ρ_{j+1} is one plain coherence over the disk of A₀ with j levels, read at the disk of A₀ *)
Lemma ecell_former j : rho (S j) = former (cell plain_name) (index (etower j) (eqv (eshape j) (v j) (v j)) (etower 0) (T_ (S j)) (ids (S b))) (kappa j).
Proof. rewrite ecell_next. unfold coh_. rewrite coherence_etower by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]). now rewrite erefl_type. Qed.
(* refl at the generic cell of A₀ with j levels: the same coherence at the variables *)
Lemma erefl_generic j : refl_ (eshape j) (var (b + j + j)) = former (cell plain_name) (index (etower j) (eqv (eshape j) (v j) (v j)) (etower 0) (T_ (S j)) (ids (S b))) (ids (S (b + j + j))).
Proof.
  rewrite (erefl_of_shape _ j); [|apply egeneric|reflexivity|apply edim]. rewrite eboundary. change (sub_extend (ids (b + j + j)) (var (b + j + j))) with (ids (K := K) (S (b + j + j))).
  unfold coh_. rewrite coherence_etower by (first [exact (refl_in cell)|intros _; exact (refl_steady_ cell)]). now rewrite erefl_type.
Qed.
End Computed.
End Levels.
