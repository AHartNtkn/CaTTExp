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
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractInduction.
From CaTTExp Require GraySupport GraySupportFacts StrictReach DesArity DesIdentity DesUnits.
Import ListNotations.

Section Tower.
Context {K : Type}.
Fixpoint tower_ctx (m k : nat) : Ctx K := match k with 0 => disk (arrows m) | S k => extend (extend (tower_ctx m k) (shape m k)) (shape m (S k)) end.
Lemma sphere_arrows m : sphere (K := K) (arrows m) = (poles (arrows m), arrows m, ids (m + m)) /\ len (poles (K := K) (arrows m)) = m + m.
Proof.
  unfold poles. induction m as [|m [IH L]]; [now split|]. cbn [arrows sphere]. destruct (sphere (arrows m)) as [[P G] s]. cbn [fst] in *. injection IH as -> ->.
  cbn [fst snd len]. rewrite L. split; [|lia]. replace (S m + S m) with (S (S (m + m))) by lia. reflexivity.
Qed.
Lemma sphere_shape m k : sphere (K := K) (shape m k) = (poles (shape m k), shape m k, ids ((m + k) + (m + k))) /\ len (poles (K := K) (shape m k)) = (m + k) + (m + k).
Proof.
  induction k as [|k [IH L]]; [rewrite Nat.add_0_r; exact (sphere_arrows m)|]. unfold poles in *. cbn [shape sphere]. destruct (sphere (shape m k)) as [[P G] s]. cbn [fst] in *. injection IH as -> ->.
  cbn [fst snd len]. rewrite L. split; [|lia]. replace ((m + S k) + (m + S k)) with (S (S ((m + k) + (m + k)))) by lia. reflexivity.
Qed.
Lemma generic_of m k : generic (K := K) (shape m k) = shape m k. Proof. unfold generic. now rewrite (proj1 (sphere_shape m k)). Qed.
Lemma boundary_of m k : boundary (K := K) (shape m k) = ids ((m + k) + (m + k)). Proof. unfold boundary. now rewrite (proj1 (sphere_shape m k)). Qed.
Lemma poles_len m k : len (poles (K := K) (shape m k)) = (m + k) + (m + k). Proof. apply sphere_shape. Qed.
Lemma disk_shape m k : disk (K := K) (shape m k) = tower_ctx m k.
Proof.
  unfold disk. rewrite generic_of. induction k as [|k IH]; [unfold tower_ctx, disk; pose proof (generic_of m 0) as g; cbn [shape] in *; now rewrite g|].
  cbn [tower_ctx]. rewrite <- IH. f_equal. unfold poles at 1. cbn [shape sphere]. now rewrite (proj1 (sphere_shape m k)).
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
  { induction m as [|m IH]; [reflexivity|]. unfold poles. cbn [arrows sphere]. rewrite (proj1 (sphere_arrows m)). cbn [fst ctx_in len]. rewrite IH, (proj2 (sphere_arrows m)).
    pose proof (shape_in m 0 (m + m) ltac:(lia)) as a. pose proof (shape_in m 0 (S (m + m)) ltac:(lia)) as b. cbn [shape] in *. now rewrite a, b. }
  unfold tower_ctx, disk. cbn [ctx_in]. rewrite all. pose proof (generic_of m 0) as g. cbn [shape] in g. rewrite g, (proj2 (sphere_arrows m)). exact (shape_in m 0 (m + m) ltac:(lia)).
Qed.
Lemma tower_pure m : pure_ctx (K := K) (tower_ctx m 0) = true.
Proof.
  assert (all : forall m, all_arrows (arrows (K := K) m) = true) by (clear; induction m; cbn; auto).
  destruct (pure_sphere (arrows m) (all m)) as [a b]. unfold tower_ctx, disk. cbn [pure_ctx]. now rewrite a, b.
Qed.

Section Contraction.
(* refl one dimension down, and what is used of it *)
Context (r : Ty K -> Tm K -> Tm K).
Hypothesis r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true.
Context (m : nat).
Fixpoint tower (k : nat) : Ty K * Tm K := match k with 0 => (arrows m, var (m + m)) | S k => let '(T, p) := tower k in (eqv T p p, r T p) end.
Definition type_at k := fst (tower k).
Definition cell_at k := snd (tower k).
Fixpoint kappa_at (k : nat) : Sub K := match k with 0 => ids (S (m + m)) | S k => sub_extend (sub_extend (kappa_at k) (cell_at k)) (cell_at (S k)) end.
Fixpoint labels_at (k : nat) : labels := match k with 0 => [] | S k => labels_at k ++ [(S (S ((m + k) + (m + k))), gone true)] end.
Lemma type_step k : type_at (S k) = eqv (type_at k) (cell_at k) (cell_at k). Proof. unfold type_at, cell_at. cbn [tower]. now destruct (tower k). Qed.
Lemma cell_step k : cell_at (S k) = r (type_at k) (cell_at k). Proof. unfold type_at, cell_at. cbn [tower]. now destruct (tower k). Qed.
Lemma kappa_len k : sub_len (kappa_at k) = S ((m + k) + (m + k)).
Proof. induction k as [|k IH]; cbn [kappa_at sub_len]; [rewrite ids_len|rewrite IH]; lia. Qed.
Lemma boundary_at k : sub_extend (boundary (type_at k)) (cell_at k) = kappa_at k.
Proof.
  induction k as [|k IH]; [cbn; pose proof (boundary_of m 0) as b; cbn [shape] in b; rewrite b; now rewrite Nat.add_0_r|].
  rewrite type_step. cbn [kappa_at]. rewrite <- IH. f_equal. unfold boundary. cbn [sphere]. now destruct (sphere (type_at k)) as [[P G] s].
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
Lemma plan_leaves G : pure_ctx G = true -> plan r G = Some ({| kept := numbered G; image := ids (len G) |}, []).
Proof.
  induction G as [|G IH A]; intros pure; [reflexivity|]. cbn [pure_ctx] in pure. apply andb_true_iff in pure as [pure pA]. cbn [plan]. rewrite (IH pure). cbn [image].
  rewrite (proj1 (subst_ids (len G))). now destruct A.
Qed.
Lemma no_choice (st : state (K := K)) c T p : choose st c (eqv T p p) = None.
Proof.
  unfold choose. set (ok := match p with var i => _ | _ => _ end). assert (no : ok = false); [|now rewrite no].
  unfold ok. destruct p as [i| |]; try reflexivity. cbn. rewrite Nat.eqb_refl. cbn. apply andb_false_r.
Qed.
Lemma one_choice k (y := S ((m + k) + (m + k))) im c : choose {| kept := numbered base ++ [(y, type_at k)]; image := im |} c (eqv (type_at k) (cell_at k) (var y)) = Some (gone true).
Proof.
  pose proof (proj1 (proj2 (tower_scope k))) as inside. unfold choose. cbn [kept].
  assert (has : is_kept {| kept := numbered base ++ [(y, type_at k)]; image := im |} y = true) by (unfold is_kept; cbn [kept]; rewrite existsb_app; cbn; rewrite Nat.eqb_refl; apply orb_true_r).
  rewrite has, (proj1 (proj2 vars_in) (cell_at k) y) by (refine (proj1 (proj2 (in_more _ _ _)) _ inside); unfold y; lia). cbn [negb andb].
  rewrite numbered_lacks by (rewrite base_len; unfold y; lia). cbn [place]. rewrite Nat.eqb_refl, base_len.
  replace (Nat.ltb _ _) with false; [now rewrite andb_false_r|]. symmetry. apply Nat.ltb_ge. destruct (cell_at k) as [i| |]; try lia. cbn [tm_in] in inside. apply Nat.ltb_lt in inside.
  rewrite numbered_keeps by (rewrite base_len; exact inside). lia.
Qed.
Lemma set_next y (u : Tm K) : set_var (S y) y u = sub_extend (ids y) u.
Proof.
  unfold set_var. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc, Nat.eqb_refl, arguments_ids; [reflexivity|]. intros i below. destruct (Nat.eqb_spec i y); [lia|reflexivity].
Qed.
Lemma fixed_all y (u : Tm K) n : n <= y -> (forall A : Ty K, ty_in n A = true -> subst_ty A (sub_extend (ids y) u) = A) /\ (forall s : Sub K, sub_in n s = true -> compose s (sub_extend (ids y) u) = s).
Proof.
  intros le. split; intros x inside; [rewrite (proj1 unused)|rewrite (proj2 (proj2 unused))]; rewrite ?ids_len; try apply (subst_ids y).
  - exact (proj1 (in_more _ _ le) _ inside).
  - exact (proj2 (proj2 (in_more _ _ le)) _ inside).
Qed.
Lemma remove_next k im (y := S ((m + k) + (m + k))) : compose im (sub_extend (ids y) (cell_at k)) = im -> sub_len im = y ->
  remove r {| kept := numbered base ++ [(y, type_at k)]; image := sub_extend im (var y) |} (S y) y (cell_at k) (type_at k) = {| kept := numbered base; image := sub_extend (sub_extend im (cell_at k)) (r (type_at k) (cell_at k)) |}.
Proof.
  intros same L. destruct (tower_scope k) as (inT & _ & _). pose proof (fixed_all y (cell_at k) (S (m + m)) ltac:(unfold y; lia)) as [keep _].
  unfold remove. rewrite set_next. cbn [kept image]. rewrite (keep _ inT), filter_app. cbn [filter fst]. rewrite Nat.eqb_refl. cbn [negb]. rewrite app_nil_r.
  rewrite filter_below. 2: { eapply Forall_impl; [|exact (numbered_below base)]. intros e lt. cbv beta in *. rewrite base_len in lt. unfold y. lia. }
  rewrite (numbered_map (fun T => subst_ty T (sub_extend (ids y) (cell_at k)))); [|intros i A below inside; apply keep; rewrite base_len in below; exact (proj1 (in_more i (S (m + m)) ltac:(lia)) _ inside)|exact (tower_in m)].
  f_equal. f_equal. cbn [compose subst_tm]. rewrite same. f_equal. apply sub_last. apply ids_len.
Qed.
Theorem plan_tower k : plan r (tower_ctx m k) = Some ({| kept := numbered base; image := kappa_at k |}, labels_at k).
Proof.
  induction k as [|k IH]; [rewrite plan_leaves, base_len by apply tower_pure; reflexivity|]. set (y := S ((m + k) + (m + k))).
  cbn [tower_ctx plan]. rewrite IH. cbn [image]. rewrite kappa_shape.
  assert (none : choose {| kept := numbered base; image := kappa_at k |} (len (tower_ctx m k)) (type_at k) = None).
  { destruct k as [|k]; [unfold type_at; cbn; now destruct m|]. rewrite type_step. apply no_choice. }
  rewrite none. cbn [take_entry]. unfold leave. cbn [kept image len]. rewrite tower_len, (next_shape k), one_choice. fold y. cbn [take_entry].
  assert (has : is_kept {| kept := numbered base ++ [(y, type_at k)]; image := sub_extend (kappa_at k) (var y) |} y = true) by (unfold is_kept; cbn [kept]; rewrite existsb_app; cbn; rewrite Nat.eqb_refl; apply orb_true_r).
  destruct (tower_scope k) as (_ & inside & ins).
  rewrite has, (proj1 (proj2 vars_in) (cell_at k) y) by (refine (proj1 (proj2 (in_more _ _ _)) _ inside); unfold y; lia). cbn [negb andb].
  unfold y at 1 2 3 4. rewrite remove_next; [|apply (fixed_all _ _ (S (m + m))); [lia|exact ins]|apply kappa_len].
  cbn [kappa_at labels_at]. now rewrite cell_step.
Qed.
End Contraction.

(* The labels that [plan] finds make [run] do the same steps. *)
Lemma label_next ls c l i : Forall (fun e : nat * label => fst e < c) ls -> label_at (ls ++ [(c, l)]) i = if Nat.eqb i c then Some l else label_at ls i.
Proof.
  unfold label_at. induction 1 as [|[x l'] ls below _ IH]; cbn [app find fst].
  - now destruct (Nat.eqb i c).
  - cbn [fst] in below. destruct (Nat.eqb_spec i x) as [->|other]; [|exact IH]. destruct (Nat.eqb_spec x c); [lia|reflexivity].
Qed.
Lemma label_none ls c i : Forall (fun e : nat * label => fst e < c) ls -> c <= i -> label_at ls i = None.
Proof. unfold label_at. induction 1 as [|[x l] ls below _ IH]; intros le; [reflexivity|]. cbn [find fst] in *. destruct (Nat.eqb_spec i x); [lia|exact (IH le)]. Qed.
Lemma plan_run r (G : Ctx K) st ls : plan r G = Some (st, ls) -> Forall (fun e => fst e < len G) ls /\
  forall ls', (forall i, i < len G -> label_at ls' i = label_at ls i) -> run r G ls' = Some st.
Proof.
  revert st ls. induction G as [|G IH A]; intros st ls; cbn [plan len].
  - intros [= <- <-]. split; [constructor|reflexivity].
  - destruct (plan r G) as [[st0 ls0]|]; [|discriminate]. destruct (IH st0 ls0 eq_refl) as [below runs]. clear IH.
    set (l := choose st0 (len G) _). destruct (take_entry r st0 (len G) _ l) as [st1|] eqn:taken; [|discriminate]. intros [= <- <-].
    assert (more : Forall (fun e => fst e < S (len G)) ls0) by (eapply Forall_impl; [|exact below]; cbn; lia).
    split; [destruct l; [apply Forall_app; split; [exact more|repeat constructor]|exact more]|].
    intros ls' same. cbn [run]. rewrite runs.
    + rewrite same by lia. destruct l as [l|]; [rewrite label_next, Nat.eqb_refl by exact below|rewrite (label_none _ (len G)) by (auto; lia)]; exact taken.
    + intros i lt. rewrite same by lia. destruct l as [l|]; [|reflexivity]. rewrite label_next by exact below. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity].
Qed.
Lemma names_fix (f : nat -> Tm K) a n : a <= n -> (forall i, i < a -> f i = var i) ->
  (forall A : Ty K, ty_in a A = true -> subst_ty A (arguments (map f (seq 0 n))) = A) /\ (forall s : Sub K, sub_in a s = true -> compose s (arguments (map f (seq 0 n))) = s).
Proof.
  intros le names. induction le as [|n le [IH1 IH2]].
  - rewrite arguments_ids by exact names. split; intros; apply (subst_ids a).
  - rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc.
    assert (L : sub_len (arguments (map f (seq 0 n))) = n).
    { clear. induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app. cbn [map plus]. rewrite arguments_snoc. cbn. now rewrite IH. }
    split; intros x inside; [rewrite (proj1 unused)|rewrite (proj2 (proj2 unused))]; rewrite ?L; auto; [exact (proj1 (in_more _ _ le) _ inside)|exact (proj2 (proj2 (in_more _ _ le)) _ inside)].
Qed.
Theorem contract_tower r (r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true) m k :
  labels_for r (tower_ctx m k) = labels_at m k /\ contract r (tower_ctx m k) (labels_at m k) = Some (tower_ctx m 0, kappa_at r m k, ids (S (m + m))).
Proof.
  pose proof (plan_tower r r_in m k) as planned. split; [unfold labels_for; now rewrite planned|].
  destruct (plan_run _ _ _ _ planned) as [_ runs]. unfold contract. rewrite (runs _ (fun _ _ => eq_refl)). cbn [kept image]. rewrite (names (tower_ctx m 0)), base_len.
  set (new := arguments (map _ (seq 0 _))).
  assert (fix_ : (forall A : Ty K, ty_in (S (m + m)) A = true -> subst_ty A new = A) /\ (forall s : Sub K, sub_in (S (m + m)) s = true -> compose s new = s)).
  { apply names_fix; [rewrite tower_len; lia|]. intros i lt. rewrite <- (base_len m) in lt. now rewrite (proj2 (numbered_has _ i lt)). }
  destruct fix_ as [fT fs]. rewrite (fs _ (proj2 (proj2 (tower_scope r r_in m k)))). f_equal. f_equal. f_equal.
  transitivity (context (map snd (numbered (tower_ctx m 0)))); [|apply context_numbered]. f_equal.
  rewrite <- (numbered_map (fun T => subst_ty T new) (tower_ctx m 0)) at 2; [now rewrite map_map| |apply tower_in].
  intros i A lt inside. apply fT. rewrite base_len in lt. exact (proj1 (in_more i (S (m + m)) ltac:(lia)) _ inside).
Qed.
End Tower.

(* The coherences over these contexts, computed *)
Section Computed.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_at := (refl_at cell).
Local Notation refl_ := (refl_ cell).
Local Notation v m k := (var (K := K) ((m + k) + (m + k))).
Lemma coherence_in (r : Ty K -> Tm K -> Tm K) D A s n : sub_in n s = true -> tm_in n (coherence cell r D A s) = true.
Proof. intros inside. unfold coherence. now destruct (contract r D (labels_for r D)) as [[[? ?] ?]|]. Qed.
Lemma refl_at_in f n B u : 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (refl_at f B u) = true.
Proof. intros pos b t. destruct f as [|f]; [now apply Nat.ltb_lt|]. cbn [Contract.refl_at]. apply coherence_in. cbn [sub_in]. now rewrite b, t. Qed.
Lemma refl_in n B u : 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (refl_ B u) = true.
Proof. apply refl_at_in. Qed.
Lemma coherence_tower r (r_in : forall n B u, 0 < n -> sub_in n (boundary B) = true -> tm_in n u = true -> tm_in n (r B u) = true) m k A s :
  coherence cell r (tower_ctx m k) A s = former (cell plain_name) (index (tower_ctx m k) (labels_at m k) A (tower_ctx m 0) (subst_ty A (kappa_at r m k)) (ids (S (m + m)))) s.
Proof. unfold coherence. destruct (contract_tower r r_in m k) as [-> ->]. reflexivity. Qed.
Lemma type_dim (r : Ty K -> Tm K -> Tm K) m k : dim (type_at r m k) = m + k.
Proof. induction k as [|k IH]; [exact (shape_dim m 0)|]. rewrite type_step. cbn [dim]. rewrite IH. lia. Qed.
Lemma type_shape (r : Ty K -> Tm K -> Tm K) m k : generic (type_at r m k) = shape m k /\ poles (type_at r m k) = poles (shape (K := K) m k).
Proof.
  induction k as [|k [g p]]; [split; [exact (generic_of m 0)|reflexivity]|]. rewrite type_step. unfold generic, poles in *. cbn [shape sphere].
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
    fold refl_. rewrite !(refl_at_shape _ _ m k) by assumption. rewrite !coherence_tower by (intros; now apply refl_at_in).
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
  intros g p d. unfold Contract.refl_ at 1. rewrite d, (refl_at_shape _ _ m k) by assumption. unfold coh_. fold refl_. rewrite !coherence_tower; [|exact refl_in|intros; now apply refl_at_in].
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
  rewrite g' in *. unfold poles. cbn [sphere arrows]. rewrite (proj1 (sphere_arrows m)). cbn [fst read_ctx]. rewrite g in IH. cbn [read_ctx] in IH. rewrite IH.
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
    { destruct k as [|k]; [destruct m; [lia|reflexivity]|]. rewrite type_step. reflexivity. }
    rewrite cells, read_base. apply join; auto. intros ->. now left.
Qed.
Lemma type_side m k : m + k <> 0 -> side (tower_ctx m 0) (T_ m k) = true.
Proof.
  destruct k as [|k]; [|intros _; apply refl_side]. destruct m as [|m]; [lia|]. intros _. unfold type_at. cbn [tower fst arrows side read_tm]. rewrite read_base, read_arrows. apply DesUnits.disk_top_side.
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
Proof. unfold coh_. rewrite coherence_tower by exact (refl_in cell). cbn [read_tm index]. now rewrite read_base, pick_ids by (apply read_kappa). Qed.
(* The composite of one cell, and the cell *)
Lemma unit_side m k : m + k <> 0 -> side (tower_ctx m 0) (eqv (T_ m k) (coh_ cell (tower_ctx m k) (shape m k) (kappa m k)) (rho m k)) = true.
Proof.
  intros pos. set (t := coh_ cell (tower_ctx m k) (shape m k) (kappa m k)).
  assert (cells : side (tower_ctx m 0) (eqv (T_ m k) t (rho m k)) = GraySupport.gray_coherence (read_ctx (tower_ctx (K := K) m 0)) (read_ty (T_ m k)) (read_tm t) (read_tm (rho m k))).
  { destruct k as [|k]; [destruct m; [lia|reflexivity]|]. rewrite type_step. reflexivity. }
  rewrite cells, read_base. unfold t. rewrite read_coherence, kappa_shape. destruct k as [|k].
  - assert (e : GraySupport.top_support (Old.coh (DesArity.disk (K := E) m) (read_ty (T_ m 0)) (old_ids (S (m + m)))) = [[m + m]]).
    { change (T_ m 0) with (arrows (K := K) m). rewrite read_arrows, old_ids_id, DesUnits.unary_top. destruct m; [lia|reflexivity]. }
    apply join; [exact pos|rewrite e; reflexivity|intros _; rewrite e; now left].
  - apply join; [exact pos| |discriminate]. rewrite cell_next, read_coherence, refl_type. reflexivity.
Qed.
End Sides.

(* The closed facts, for any table that has the rule *)
Section Facts.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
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
    unfold poles. cbn [arrows sphere]. rewrite (proj1 (sphere_arrows m)). cbn [fst]. split; [exact a|]. constructor; auto. now destruct m.
  - destruct (pair_ok _ _ w t) as [[[a b] c] d]. rewrite poles_len in c, d. unfold poles. cbn [shape sphere]. rewrite (proj1 (sphere_shape m k)). cbn [fst]. split; [exact a|]. constructor; auto.
    destruct k; [now destruct m|reflexivity].
Qed.
Lemma tower_ok m k : ok_ctx (tower_ctx m k).
Proof. rewrite <- disk_shape. unfold disk. rewrite generic_of. constructor; apply shape_ok. Qed.
Lemma top_ok m k : ok_ty (tower_ctx m k) (shape m k) * ok_tm (tower_ctx m k) (var ((m + k) + (m + k))) (shape m k).
Proof.
  rewrite <- disk_shape. unfold disk. rewrite generic_of. split; [apply wk_ty; apply shape_ok|]. rewrite <- (poles_len (K := K) m k). constructor. apply lookup_last.
Qed.
Lemma shape_cells m k : of_cells (shape (K := K) m k) = true. Proof. destruct k; [now destruct m|reflexivity]. Qed.
Lemma mixed_shape m k : mixed_ty cell (same_name K T) (shape m k) = true.
Proof. induction k as [|k IH]; cbn [shape mixed_ty mixed_tm]; [induction m as [|m IH]; cbn [arrows mixed_ty mixed_tm]; auto; now rewrite IH|now rewrite IH]. Qed.
Lemma mixed_tower m k : mixed_ctx cell (same_name K T) (tower_ctx m k) = true.
Proof.
  rewrite <- disk_shape. unfold disk. rewrite generic_of. cbn [mixed_ctx]. rewrite mixed_shape, andb_true_r. induction k as [|k IH].
  - cbn [shape]. induction m as [|m IH]; [reflexivity|]. unfold poles. cbn [arrows sphere]. rewrite (proj1 (sphere_arrows m)). cbn [fst mixed_ctx]. rewrite IH. pose proof (mixed_shape m 0) as e. cbn [shape] in e. now rewrite e.
  - unfold poles. cbn [shape sphere]. rewrite (proj1 (sphere_shape m k)). cbn [fst mixed_ctx]. now rewrite IH, !mixed_shape.
Qed.
Lemma mixed_ids n : mixed_sub cell (same_name K T) (ids n) = true. Proof. induction n as [|n IH]; [reflexivity|]. cbn [ids mixed_sub mixed_tm]. now rewrite IH. Qed.
Lemma base_pasting m : is_pasting (tower_ctx (K := K) m 0) = true.
Proof. assert (all : all_arrows (arrows (K := K) m) = true) by (induction m; cbn; auto). exact (proj1 (unit_shape (arrows m) all)). Qed.
Lemma tower_coherence m k A G s : ok_sub (tower_ctx m 0) (kappa m k) (tower_ctx m k) -> mixed_ty cell (same_name K T) A = true -> side (tower_ctx m 0) (subst_ty A (kappa m k)) = true ->
  ok_ty (tower_ctx m k) A -> ok_sub G s (tower_ctx m k) -> ok_tm G (coh_ cell (tower_ctx m k) A s) (subst_ty A s).
Proof.
  intros dk mixed side_ dA args. unfold coh_. rewrite coherence_tower by exact (refl_in cell). eapply (by_row T).
  - rewrite rows. unfold index. cbn [coh_rows coh_rows_with]. unfold globular_accept. unfold contraction. rewrite (proj2 (contract_tower refl_ (refl_in cell) m k)).
    rewrite (proj1 (proj2 (proj2 (eqb_refl K (same_name K T) name_refl)))), (proj1 (eqb_refl K (same_name K T) name_refl)), (proj1 (proj2 (proj2 (proj2 (eqb_refl K (same_name K T) name_refl))))).
    rewrite mixed_tower, mixed, tower_pure, base_pasting, side_. reflexivity.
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
  - cbn [mixed_ty mixed_tm]. now rewrite mixed_shape.
  - rewrite refl_type. apply refl_side.
  - constructor; auto using shape_cells.
  - rewrite <- (tower_len (K := K) m k). apply (ids_into K T); [auto|apply tower_ok].
Qed.
Lemma kappa_ok m k : ok_sub (tower_ctx m 0) (kappa m k) (tower_ctx m k) * ok_tm (tower_ctx m 0) (rho m k) (T_ m k) * ok_ty (tower_ctx m 0) (T_ m k).
Proof.
  induction k as [|k [[dk dr] dT]].
  - destruct (top_ok m 0) as [a b]. rewrite Nat.add_0_r in b. repeat split; [|exact b|exact a]. cbn [kappa_at]. rewrite <- (base_len (K := K) m). apply (ids_into K T); [auto|apply tower_ok].
  - assert (cells : of_cells (T_ m k) = true) by (rewrite <- kappa_shape by exact (refl_in cell); rewrite of_cells_subst; apply shape_cells).
    assert (next : ok_tm (tower_ctx m 0) (rho m (S k)) (T_ m (S k))).
    { rewrite cell_step, type_step. apply refl_typed; auto using tower_ok. destruct (shape_facts cell T (T_ m k)) as [to _]. apply to. rewrite (proj1 (type_shape refl_ m k)). exact (refl_shape m k dk). }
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
  - unfold coh_. rewrite coherence_tower by exact (refl_in cell). unfold is_pattern, is_plain. rewrite name_refl, tower_len. apply (eqb_refl K (same_name K T) name_refl).
  - set (B := shape m k). rewrite <- (proj1 (subst_ids (S ((m + k) + (m + k)))) B) at 2. unfold B. destruct (top_ok m k) as [dT _]. apply tower_coherence; [apply kappa_ok|apply mixed_shape| |exact dT|].
    + rewrite kappa_shape. now apply type_side.
    + rewrite <- (tower_len (K := K) m k). apply (ids_into K T); [auto|apply tower_ok].
Qed.
(* The composite of one cell is joined to the cell *)
Definition unit_cell (A : Ty K) : Tm K := coh_ cell (disk A) (eqv (generic A) (pattern cell A) (top A)) (ids (len (disk A))).
Theorem unit_every m k : m + k <> 0 -> ok_tm (disk (shape m k)) (unit_cell (shape m k)) (eqv (shape m k) (pattern cell (shape m k)) (top (shape m k))).
Proof.
  intros pos. unfold unit_cell, top. rewrite generic_of, disk_shape, tower_len, poles_len. set (A := eqv _ _ _). rewrite <- (proj1 (subst_ids (S ((m + k) + (m + k)))) A) at 2. destruct (top_ok m k) as [dT dv].
  pose proof (snd (pattern_every m k pos)) as dp. rewrite generic_of, disk_shape in dp. apply tower_coherence; [apply kappa_ok|..].
  - unfold A. cbn [mixed_ty mixed_tm]. rewrite mixed_shape, pattern_at. unfold coh_. rewrite coherence_tower by exact (refl_in cell). cbn [mixed_tm]. unfold is_plain. rewrite name_refl.
    now rewrite mixed_ids.
  - unfold A. cbn [subst_ty subst_tm]. rewrite kappa_shape, kappa_last, pattern_at. unfold coh_. rewrite coherence_subst.
    rewrite <- (kappa_len refl_ m k) at 1. rewrite compose_ids. now apply unit_side.
  - unfold A. constructor; auto using shape_cells.
  - rewrite <- (tower_len (K := K) m k). apply (ids_into K T); [auto|apply tower_ok].
Qed.
End Facts.
