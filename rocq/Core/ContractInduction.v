(* Induction on t ≡ u from the coherence rule of Core/Contract.v
   (spec chapter 3, Proposition 3.3.1).

   Θ is any context, a : B in it, and A a type of cells over Θ, y : B, c : a ≡ y,
   with any formers in it. From d : A[a, refl] contraction (con) gives ind : A at any
   y, c, and (con-β) says that ind at a, refl is d (Core/ContractPoint.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractPoint Core.ContractRun Core.ContractDeep.
Import ListNotations.

(* A table has the coherence rule when it has every row of the globular rule. It may
   accept more, as with the planar condition. *)
Lemma has_rows {K} (cell : coh_name -> K) (T : table K) : (forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix) ->
  forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Proof. intros e c ix r <- _. apply e. Qed.

Section Contraction.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).

(* In the order of the contraction, the row has the contraction as it is computed. *)
Lemma contraction_names chosen D G k l : contraction cell chosen D = Some (G, k, l) -> exists xs, l = arguments (map (var (K := K)) xs) /\ NoDup xs /\ len G = length xs.
Proof. intros h. apply contract_names in h as (s & xs & _ & el & nd & _ & _ & ->). exists xs. now rewrite context_len, length_map. Qed.
Lemma plain_row_with same (name_refl : forall k, same k k = true) extra accept D A G k l : full_contraction cell D = Some (G, k, l) ->
  coh_rows_with cell same extra accept plain_name (index D A G (subst_ty A k) l) =
  if mixed_ctx_with cell same extra D && (mixed_ctx_with cell same extra G && (mixed_ty_with cell same extra A && accept G (subst_ty A k))) then Some {| premises := [is_sub G k D]; arity := D; result := A |} else None.
Proof.
  intros c. unfold index. cbn [coh_rows_with]. pose proof (eqb_refl K same name_refl) as (r1 & _ & r2 & r3 & _). now rewrite c, r1, r2, r3.
Qed.
Lemma plain_row same (name_refl : forall k, same k k = true) accept D A G k l : full_contraction cell D = Some (G, k, l) ->
  coh_rows_with cell same (fun _ => false) accept plain_name (index D A G (subst_ty A k) l) =
  if mixed_ctx cell same D && (mixed_ctx cell same G && (mixed_ty cell same A && accept G (subst_ty A k))) then Some {| premises := [is_sub G k D]; arity := D; result := A |} else None.
Proof. intros c. rewrite (plain_row_with same name_refl _ _ _ _ _ _ _ c), !mixed_none_ctx, mixed_none_ty. reflexivity. Qed.

(* Θ, y : B, c : a ≡ y, d : A[a, refl] *)
Local Notation start := (start cell).
Definition ind_ctx P B a A : Ctx K := extend (motive_ctx P B a) (subst_ty A (start P B a)).
(* The set {c}, for the instances of the second form of the rule that contract c alone *)
Definition ind_labels (P : Ctx K) : labels := [S (len P)].
Context (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K) (inP : ctx_in P = true) (inB : ty_in (len P) B = true) (ina : tm_in (len P) a = true)
  (inr : tm_in (len P) (refl_ B a) = true) (inA : ty_in (S (S (len P))) A = true).
Local Notation n := (len P).
Lemma fixed s : (forall A : Ty K, ty_in n A = true -> subst_ty A (sub_extend (ids n) s) = A) /\ (forall t : Tm K, tm_in n t = true -> subst_tm t (sub_extend (ids n) s) = t).
Proof.
  split; intros x inside; [rewrite (proj1 unused)|rewrite (proj1 (proj2 unused))]; rewrite ?ids_len; auto; apply (subst_ids n).
Qed.
Lemma refl_no_var (B' : Ty K) u : is_var (refl_ B' u) = false.
Proof. unfold Contract.refl_. cbn [refl_at]. unfold coherence. now destruct (option_map _ _) as [[[? ?] ?]|]. Qed.
(* The one step, in any context over Θ, y, c where c is the one cell to contract *)
Lemma one_step chosen (D : Ctx K) : lookup D (S n) = Some (eqv B a (var n)) -> (forall c, c < len D -> to_go chosen D (ids (len D)) c = true <-> c = S n) -> gone_end chosen a (var n) = Some (n, a) ->
  reduce refl_ chosen (len D) D (ids (len D)) = Some (put (len D) n (S n) a (refl_ B a)).
Proof.
  intros at_ only end_. pose proof (lookup_below _ _ _ at_) as ln. set (s := put (len D) n (S n) a (refl_ B a)).
  assert (st : take refl_ chosen D (ids (len D)) (S n) = Some s).
  { unfold take, entry. rewrite at_, (proj1 (subst_ids (len D))), end_. rewrite (proj1 (proj2 vars_in) a n ina). cbn [orb].
    assert (no : is_in (S n) (ty_vars (eqv B a (var n))) = false) by (apply (proj1 vars_in); cbn [ty_in tm_in]; rewrite (proj1 (in_more n (S n) ltac:(lia)) _ inB), (proj1 (proj2 (in_more n (S n) ltac:(lia))) _ ina); cbn; apply Nat.leb_refl).
    rewrite no. unfold step. rewrite (proj1 fixes).
    - fold s. f_equal. rewrite <- (put_len (len D) n (S n) a (refl_ B a)). apply compose_ids.
    - intros i hi. rewrite lookup_set by lia. pose proof (proj1 (proj1 vars_below _ _) inB) as f. rewrite Forall_forall in f. specialize (f i hi). destruct (Nat.eqb_spec i n); [lia|reflexivity]. }
  assert (e : exists N, len D = S N) by (destruct (len D); [lia|eauto]). destruct e as [N e]. rewrite e at 1. cbn [reduce].
  rewrite (next_one chosen D _ (S n) ln); [|now apply only|intros d ld hd; now apply only]. rewrite st. apply reduce_done, next_none. intros c lc. destruct (to_go chosen D s c) eqn:g; [|reflexivity]. exfalso.
  apply to_go_ok in g as (g1 & g2 & g3). assert (c = S n) as -> by (apply only; [exact lc|]; apply to_go_ok; repeat split; auto using ids_lookup). unfold s in g2. rewrite put_at, Nat.eqb_refl in g2 by exact ln.
  pose proof (refl_no_var B a) as v. now rewrite g2 in v.
Qed.
Lemma entry_scope (G : Ctx K) x : ctx_in G = true -> ty_in x (entry G x) = true.
Proof.
  unfold entry. induction G as [|G IH C]; [reflexivity|]. cbn [ctx_in lookup]. intros h. parts. destruct (Nat.eqb_spec x (len G)) as [->|]; [assumption|now apply IH].
Qed.
Lemma put_below N i (u t : Tm K) : i < n -> n <= N -> sub_lookup (put N n (S n) u t) i = var i.
Proof. intros h h'. rewrite put_at by lia. destruct (Nat.eqb_spec i (S n)) as [E_|_]; [lia|]. destruct (Nat.eqb_spec i n) as [E_|_]; [lia|reflexivity]. Qed.
Lemma fix_ty s x (C : Ty K) : (forall i, i < n -> sub_lookup s i = var i) -> x <= n -> ty_in x C = true -> subst_ty C s = C.
Proof. intros h le inC. apply (proj1 fixes). intros i hi. apply h. pose proof (proj1 (proj1 vars_below _ _) inC) as f. rewrite Forall_forall in f. specialize (f i hi). lia. Qed.
Lemma fix_tm s (t : Tm K) : (forall i, i < n -> sub_lookup s i = var i) -> tm_in n t = true -> subst_tm t s = t.
Proof. intros h inC. apply (proj1 (proj2 fixes)). intros i hi. apply h. pose proof (proj1 (proj1 (proj2 vars_below) _ _) inC) as f. rewrite Forall_forall in f. exact (f i hi). Qed.
Lemma types_kept (D : Ctx K) s : (forall i, i < n -> sub_lookup s i = var i) -> (forall x, x < n -> entry D x = entry P x) -> map (fun x => subst_ty (entry D x) s) (seq 0 n) = map (entry P) (seq 0 n).
Proof. intros h e. apply map_ext_in. intros x hx. apply in_seq in hx. rewrite e by lia. apply (fix_ty s x); [exact h|lia|now apply entry_scope]. Qed.
Lemma put_left N x (u t : Tm K) : x < N -> is_var t = false -> ~ In n (tm_vars u) -> is_left (put N n (S n) u t) x = negb (Nat.eqb x n) && negb (Nat.eqb x (S n)).
Proof.
  intros lt v no. unfold is_left. rewrite put_at by exact lt. destruct (Nat.eqb_spec x (S n)) as [->|_]; [destruct (Nat.eqb_spec (S n) n) as [E_|_]; [lia|]; destruct t; [discriminate|reflexivity..]|].
  destruct (Nat.eqb_spec x n) as [->|_]; [|cbn; apply Nat.eqb_refl]. destruct u as [y| |]; [|reflexivity..]. destruct (Nat.eqb_spec y n) as [->|_]; [destruct no; now left|reflexivity].
Qed.
Lemma a_no : ~ In n (tm_vars a).
Proof. intros h. pose proof (proj1 (proj1 (proj2 vars_below) _ _) ina) as f. rewrite Forall_forall in f. specialize (f n h). lia. Qed.
Lemma filter_seq (f : nat -> bool) m : (forall x, x < m -> f x = true) -> filter f (seq 0 m) = seq 0 m.
Proof. intros h. rewrite (filter_ext_in _ (fun _ => true)); [apply filter_true|]. intros x hx. apply in_seq in hx. apply h. lia. Qed.
Definition motive_labels_fit chosen := (forall c, c < n -> match lookup P c with Some (eqv _ _ _) => chosen c | _ => false end = false) /\ match B with eqv _ _ _ => chosen n | _ => false end = false /\
  chosen (S n) = true /\ match a with var x => chosen x = chosen n | _ => True end.
Lemma end_fits chosen : motive_labels_fit chosen -> gone_end chosen a (var n) = Some (n, a).
Proof. intros (_ & _ & _ & h). destruct a as [x| |]; [|reflexivity..]. cbn [gone_end]. rewrite h, eqb_reflx. cbn [tm_in] in ina. now rewrite ina. Qed.
Lemma lookup_motive_P c : c < n -> lookup (motive_ctx P B a) c = lookup P c.
Proof. intros h. unfold motive_ctx. now rewrite !lookup_down by (cbn; lia). Qed.
Lemma motive_only chosen c : motive_labels_fit chosen -> c < S (S n) -> to_go chosen (motive_ctx P B a) (ids (S (S n))) c = true <-> c = S n.
Proof.
  intros (h1 & h2 & h3 & _) lc. rewrite to_go_ok, ids_lookup. split.
  - intros (g1 & _ & (C & t & u & g2)). destruct (Nat.eq_dec c (S n)) as [|ne]; [assumption|exfalso]. destruct (Nat.eq_dec c n) as [->|ne'].
    + unfold motive_ctx in g2. rewrite lookup_down, lookup_top in g2 by (cbn; lia). injection g2 as g2. rewrite g2 in h2. congruence.
    + rewrite lookup_motive_P in g2 by lia. specialize (h1 c ltac:(lia)). rewrite g2 in h1. congruence.
  - intros ->. repeat split; [exact h3|]. exists B, a, (var n). unfold motive_ctx. exact (lookup_top (extend P B) _).
Qed.
Theorem contraction_motive chosen : motive_labels_fit chosen -> contraction cell chosen (motive_ctx P B a) = Some (P, start P B a, ids n).
Proof.
  intros fit. set (M := motive_ctx P B a). set (s := put (len M) n (S n) a (refl_ B a)).
  assert (small : forall i, i < n -> sub_lookup s i = var i) by (intros i hi; apply put_below; [exact hi|cbn; lia]).
  unfold contraction. rewrite (contract_result refl_ chosen M s (seq 0 n)).
  - cbn zeta. set (new := arguments (map (fun i => var (index_in i (seq 0 n))) (seq 0 (len M)))).
    assert (nl : sub_len new = S (S n)) by (unfold new; now rewrite arguments_length, length_map, length_seq).
    assert (ne : forall i, i < n -> sub_lookup new i = var i) by (intros i hi; unfold new; rewrite lookup_list by (cbn; lia); now rewrite index_seq).
    assert (sl : sub_len s = S (S n)) by apply put_len.
    assert (ek : compose s new = start P B a).
    { apply sub_ext; [rewrite compose_len, sl; cbn [start sub_len]; now rewrite ids_len|]. rewrite compose_len, sl. intros i hi. rewrite compose_at by lia. unfold s. rewrite put_at by exact hi. unfold start.
      destruct (Nat.eqb_spec i (S n)) as [->|ne1]; [rewrite snoc_last by (cbn [sub_len]; now rewrite ids_len); now apply fix_tm|]. rewrite snoc_old by (cbn [sub_len]; rewrite ids_len; lia).
      destruct (Nat.eqb_spec i n) as [->|ne2]; [rewrite snoc_last by (now rewrite ids_len); now apply fix_tm|]. rewrite snoc_old, ids_lookup by (rewrite ids_len; lia). apply ne. lia. }
    rewrite ek. assert (es : forall i, i < n -> sub_lookup (start P B a) i = var i) by (intros i hi; unfold start; rewrite !snoc_old, ids_lookup by (cbn [sub_len]; rewrite ids_len; lia); reflexivity).
    rewrite types_kept, context_entries, arguments_ids; auto. intros x hx. unfold entry, M. now rewrite lookup_motive_P.
  - apply one_step; [unfold M, motive_ctx; exact (lookup_top (extend P B) _)|intros c hc; now apply motive_only|now apply end_fits].
  - assert (lf : forall x, x < S (S n) -> is_left s x = negb (Nat.eqb x n) && negb (Nat.eqb x (S n))) by (intros x hx; apply (put_left (len M)); [exact hx|apply refl_no_var|exact a_no]).
    change (len M) with (S (S n)). rewrite !seq_S, !filter_app. cbn [plus filter]. rewrite !lf by lia. rewrite !Nat.eqb_refl, andb_false_r. cbn [negb andb]. rewrite !app_nil_r.
    apply filter_seq. intros x hx. rewrite lf by lia. destruct (Nat.eqb_spec x n) as [E_|_]; [lia|]. destruct (Nat.eqb_spec x (S n)) as [E_|_]; [lia|reflexivity].
Qed.
Lemma marked_ind c : marked (ind_labels P) c = Nat.eqb c (S n).
Proof. unfold marked, ind_labels. cbn [existsb]. apply orb_false_r. Qed.
Lemma ind_fit : motive_labels_fit (marked (ind_labels P)).
Proof.
  unfold motive_labels_fit. rewrite !marked_ind, Nat.eqb_refl. replace (Nat.eqb n (S n)) with false by (symmetry; apply Nat.eqb_neq; lia). split; [|split; [now destruct B|split; [reflexivity|]]].
  - intros c hc. rewrite marked_ind. replace (Nat.eqb c (S n)) with false by (symmetry; apply Nat.eqb_neq; lia). now destruct (lookup P c) as [[]|].
  - destruct a as [x| |]; auto. cbn [tm_in] in ina. apply Nat.ltb_lt in ina. rewrite marked_ind. apply Nat.eqb_neq. lia.
Qed.
End Contraction.

Section Typed.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).

(* The generic cell of the shape of A, with its poles *)
Definition disk (A : Ty K) : Ctx K := extend (poles A) (generic A).
Definition top (A : Ty K) : Tm K := var (len (poles A)).
Definition pattern (A : Ty K) : Tm K := coh_ cell (disk A) (generic A) (ids (len (disk A))).
(* What is asked of a shape: refl at the generic cell, and the pattern "a cell of
   the type of the generic cell". Both are closed facts, decided by the checker. *)
Definition refl_good (A : Ty K) : Type := ok_tm (disk A) (refl_ (generic A) (top A)) (eqv (generic A) (top A) (top A)).
Definition pattern_good (A : Ty K) : Type := (is_pattern cell (same_name K T) (disk A) (pattern A) = true) * ok_tm (disk A) (pattern A) (generic A).

Lemma generic_dim_at mid A : dim (snd (fst (sphere_at mid A))) = @dim K A.
Proof. revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [reflexivity|..]; sphere_cases IH mid B t; cbn [fst snd dim] in *; congruence. Qed.
Lemma generic_dim A : dim (generic A) = @dim K A. Proof. apply generic_dim_at. Qed.
Lemma coherence_subst r D A (s q : Sub K) : subst_tm (coherence cell r D A s) q = coherence cell r D A (compose s q).
Proof. unfold coherence. now destruct (option_map arranged (contract r all D)) as [[[? ?] ?]|]. Qed.
Lemma refl_generic A a : compose (ids (len (poles A))) (boundary A) = boundary A -> subst_tm (refl_ (generic A) (top A)) (sub_extend (boundary A) a) = refl_ A a.
Proof.
  intros b. unfold Contract.refl_. cbn [refl_at]. rewrite coherence_subst, generic_dim. destruct (generic_shape A) as [-> [-> ->]].
  cbn [compose subst_tm]. f_equal. f_equal; [|unfold top; apply sub_last; rewrite <- b, compose_len; apply ids_len].
  rewrite ids_past, b; [reflexivity|]. rewrite <- b, compose_len, ids_len. lia.
Qed.
(* No condition on G is needed. Contraction uses this over lists of entries that
   are not in the order of dependency (ContractTyped.v). *)
Lemma refl_typed_at G A a : refl_good A -> low_gaps A = true -> ok_ty G A -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a).
Proof.
  intros good low ty da. destruct (sphere_ok T G A ty low) as [[[wP tP] bP] back]. pose proof (sub_length T _ _ _ bP) as L.
  assert (into : ok_sub G (sub_extend (boundary A) a) (disk A)) by (constructor; [exact bP|now rewrite back]).
  assert (wD : ok_ctx (disk A)) by now constructor.
  pose proof (tm_subst K T _ _ _ into (ctx_scope K T _ wD) _ _ good) as moved. rewrite refl_generic in moved by (rewrite <- L; apply compose_ids).
  cbn [subst_ty] in moved. unfold top in moved. cbn [subst_tm] in moved. rewrite (sub_last _ _ _ L) in moved.
  rewrite (proj1 unused) in moved by (rewrite L; exact (ty_scope K T _ _ tP)). now rewrite back in moved.
Qed.
Lemma refl_typed G A a : refl_good A -> low_gaps A = true -> ok_ctx G -> ok_ty G A -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a).
Proof. intros g l _. now apply refl_typed_at. Qed.
(* Substitution keeps the shape when each source read as a list is one (Cells.v, lists_at) *)
Lemma sphere_subst_at mid (A : Ty K) s : lists_at mid A = true ->
  fst (fst (sphere_at mid (subst_ty A s))) = fst (fst (sphere_at mid A)) /\ snd (fst (sphere_at mid (subst_ty A s))) = snd (fst (sphere_at mid A)) /\
  snd (sphere_at mid (subst_ty A s)) = compose (snd (sphere_at mid A)) s.
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid hs; [now cbn|..]; cbn [subst_ty].
  - destruct (sumbool_of_bool (mid && is_star B)) as [ms|ms].
    + apply andb_true_iff in ms as [-> sB]. destruct B; try discriminate. unfold lists_at in hs. cbn [mid_srcs_at forallb] in hs.
      destruct t as [| |k ix l]; try discriminate. cbn [subst_ty subst_tm sphere_at fst snd compose]. now rewrite compose_len.
    + assert (nm : ~ (mid = true /\ B = star)) by (intros [-> ->]; discriminate).
      assert (nm' : ~ (mid = true /\ subst_ty B s = star)) by (intros [-> e]; destruct B; try discriminate; apply nm; now split).
      rewrite (sphere_step mid (subst_ty B s)), (sphere_step mid B) by (intros (f1 & f2 & _); tauto).
      unfold lists_at in hs. rewrite (mid_srcs_step mid B t u g nm) in hs. destruct (IH _ hs) as (e1 & e2 & e3).
      destruct (sphere_at _ (subst_ty B s)) as [[P' G'] r'], (sphere_at _ B) as [[P G] r]. cbn [fst snd compose] in *. subst. now repeat split.
  - unfold lists_at in hs. cbn [mid_srcs_at] in hs. destruct (IH _ hs) as (e1 & e2 & e3). cbn [sphere_at].
    destruct (sphere_at _ (subst_ty B s)) as [[P' G'] r'], (sphere_at _ B) as [[P G] r]. cbn [fst snd compose] in *. subst. now repeat split.
Qed.
Lemma sphere_subst A s : lists_at false A = true -> poles (subst_ty A s) = @poles K A /\ generic (subst_ty A s) = @generic K A.
Proof. intros h. unfold poles, generic. destruct (sphere_subst_at false A s h) as (? & ? & _). now split. Qed.
Lemma boundary_subst (A : Ty K) s : lists_at false A = true -> boundary (subst_ty A s) = compose (boundary A) s.
Proof. intros h. apply (sphere_subst_at false A s h). Qed.
Lemma refl_at_subst f B u s : lists_at false B = true -> subst_tm (refl_at cell (S f) B u) s = refl_at cell (S f) (subst_ty B s) (subst_tm u s).
Proof. intros h. cbn [refl_at]. rewrite coherence_subst. destruct (sphere_subst B s h) as [-> ->]. now rewrite boundary_subst. Qed.
Lemma refl_at_no_var f B u : is_var (refl_at cell (S f) B u) = false.
Proof. cbn [refl_at]. unfold coherence. now destruct (option_map _ _) as [[[? ?] ?]|]. Qed.
Lemma refl_subst B u s : lists_at false B = true -> subst_tm (refl_ B u) s = refl_ (subst_ty B s) (subst_tm u s).
Proof. intros h. unfold Contract.refl_. rewrite dim_subst. now apply refl_at_subst. Qed.

Context (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis sA : is_star A = false. Hypothesis dA : ok_ty (motive_ctx P B a) A.
(* refl is typed at a: by refl_typed when B is low (refl_good B, low_gaps B), and at
   middle gaps by MiddleTowersKernel.refl_middle *)
Hypothesis reflB : ok_tm P (refl_ B a) (eqv B a a).
Local Notation n := (len P).
Definition base_ty : Ty K := subst_ty A (start cell P B a).
Definition ind (co : bool) (s : Sub K) : Tm K := con cell co (motive_ctx P B a) A s.

Lemma start_ok : ok_sub P (start cell P B a) (motive_ctx P B a). Proof. exact (point_sub cell T true P B a wP dB da reflB). Qed.
Lemma wM : ok_ctx (motive_ctx P B a). Proof. now apply motive_ok. Qed.
Lemma base_ok : ok_ty P base_ty. Proof. exact (point_ty_ok cell T true P B a wP dB da reflB A dA). Qed.
Lemma wD0 : ok_ctx (extend P base_ty). Proof. constructor; [exact wP|exact base_ok]. Qed.
Let con_rows co ix r : coh_rows cell (same_name K T) (con_name co) ix = Some r -> term_rows K T (cell (con_name co)) ix = Some r.
Proof. intros e. now apply rows. Qed.
(* Induction: from d : A[a, refl] a term of A, at any arguments for Θ, y, c *)
Theorem ind_ok G s : ok_sub G s (ind_ctx cell P B a A) -> ok_tm G (ind false s) (subst_ty A s).
Proof. exact (con_ok cell T con_rows name_refl true P B a wP dB da reflB A sA dA G s). Qed.
(* At y := a, c := refl it is joined to d *)
Theorem ind_at_base G s : ok_sub G s (extend P base_ty) -> ok_tm G (ind true s) (subst_ty (eqv base_ty (ind false (sub_extend (start cell P B a) (var n))) (var n)) s).
Proof. exact (con_beta_ok cell T con_rows name_refl true P B a wP dB da reflB A sA dA G s). Qed.
End Typed.

(* c : a ≡ b gives b ≡ a, over the context itself and at any type where refl is typed *)
Section Turn.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Definition turn_at (G : Ctx K) (A : Ty K) (a b c : Tm K) : Tm K :=
  ind cell G A a (eqv A (var (len G)) a) false (sub_extend (sub_extend (sub_extend (ids (len G)) b) c) (refl_ cell A a)).
Lemma turn_at_ok G A a b c : ok_ctx K T G -> ok_tm K T G c (eqv A a b) -> ok_tm K T G (refl_ cell A a) (eqv A a a) -> ok_tm K T G (turn_at G A a b c) (eqv A b a).
Proof.
  intros wG dc dr. set (n := len G). assert (all : (ok_ty K T G A * ok_tm K T G a A * ok_tm K T G b A)%type) by (pose proof (typed_type K T _ _ _ wG dc) as h; inversion h; subst; now repeat split).
  destruct all as [[dA da] db]. pose proof (motive_ok T G A a wG dA da) as wM. assert (w1 : ok_ctx K T (extend G A)) by now constructor.
  assert (dM : ok_ty K T (motive_ctx G A a) (eqv A (var n) a)).
  { unfold motive_ctx in *. apply eqv_ok; [exact wM|..]; (apply wk_tm; [exact w1|]); [apply last_ok|now apply wk_tm]. }
  assert (at_ : forall x y, subst_ty (eqv A (var n) a) (sub_extend (sub_extend (ids n) x) y) = eqv A x a).
  { intros x y. pose proof (ty_scope K T _ _ dA) as iA. pose proof (tm_scope K T _ _ _ da) as ia. cbn [subst_ty]. rewrite !(proj1 unused A), !(proj1 (proj2 unused) a) by (cbn [sub_len]; rewrite ids_len; first [assumption|refine (proj1 (in_more n _ _) _ iA); lia|refine (proj1 (proj2 (in_more n _ _)) _ ia); lia]).
    rewrite (proj1 (subst_ids n)), (proj1 (proj2 (subst_ids n))). f_equal. cbn [subst_tm]. rewrite sub_before by (cbn [sub_len]; rewrite ids_len; lia). apply sub_last, ids_len. }
  assert (into : ok_sub K T G (sub_extend (sub_extend (ids n) b) c) (motive_ctx G A a)).
  { apply motive_sub; rewrite ?(proj1 (subst_ids n)), ?(proj1 (proj2 (subst_ids n))); auto. now apply ids_into. }
  assert (e : subst_ty (eqv A (var n) a) (sub_extend (sub_extend (sub_extend (ids n) b) c) (refl_ cell A a)) = eqv A b a).
  { rewrite (proj1 unused); [apply at_|]. cbn [sub_len]. rewrite ids_len. exact (ty_scope K T _ _ dM). }
  rewrite <- e. apply (ind_ok cell T rows name_refl G A a (eqv A (var n) a) wG dA da eq_refl dM dr). unfold ind_ctx. constructor; [exact into|].
  unfold start. fold n. rewrite at_, (proj1 unused) by (cbn [sub_len]; rewrite ids_len; refine (proj1 (in_more n _ _) _ (ty_scope K T _ _ (eqv_ok T G A a a wG da da))); lia). cbn [sub_len]. rewrite (proj1 unused) by (rewrite ids_len; exact (ty_scope K T _ _ (eqv_ok T G A a a wG da da))). now rewrite (proj1 (subst_ids n)).
Qed.
End Turn.

(* The shapes of types of cells: m levels of →, then k levels of ≡. The two
   closed facts above are about the shape only. *)
Section Shapes.
Context {K : Type}.
Fixpoint arrows (m : nat) : Ty K := match m with 0 => star | S m => arr (arrows m) (var (m + m)) (var (S (m + m))) end.
Fixpoint shape (m k : nat) : Ty K := match k with 0 => arrows m | S k => eqv (shape m k) (var ((m + k) + (m + k))) (var (S ((m + k) + (m + k)))) end.
Lemma arrows_shape (A : Ty K) : all_arrows A = true -> exists m, generic A = arrows m /\ dim A = m /\ len (poles A) = m + m.
Proof.
  unfold generic, poles. induction A as [|B IH t u [|g]|B IH t u]; cbn [all_arrows]; try discriminate; intros all; [now exists 0|].
  destruct (IH all) as (m & g & d & l). exists (S m). cbn [sphere_at dim]. destruct (sphere B) as [[P G] s]. cbn [fst snd] in *. cbn [arrows len]. rewrite g, d, l. repeat split. lia.
Qed.
Lemma arrows_last m : last_gaps (arrows m) = true. Proof. induction m; cbn; auto. Qed.
Lemma shape_last m k : last_gaps (shape m k) = true. Proof. induction k; cbn; auto using arrows_last. Qed.
Lemma has_shape (T : table K) G (A : Ty K) : ok_ty K T G A -> last_gaps A = true -> exists m k, generic A = shape m k /\ dim A = m + k /\ len (poles A) = (m + k) + (m + k).
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; intros d last; cbn [last_gaps] in last; try discriminate.
  - now exists 0, 0.
  - destruct (arrows_shape (arr B t u)) as (m & g & e & l); [inversion d; subst; exact (arrows_below T G B ltac:(assumption) ltac:(assumption))|]. exists m, 0. rewrite !Nat.add_0_r. auto.
  - inversion d; subst. destruct (IH ltac:(assumption) last) as (m & k & g & e & l). exists m, (S k). revert g e l. unfold generic, poles. cbn [sphere_at dim]. destruct (sphere B) as [[P H] s]. cbn [fst snd].
    intros -> -> l. cbn [shape len]. rewrite l. repeat split; lia.
Qed.
Lemma shape_facts (cell : coh_name -> K) (T : table K) (A : Ty K) : (refl_good cell T (generic A) -> refl_good cell T A) * (pattern_good cell T (generic A) -> pattern_good cell T A).
Proof.
  unfold refl_good, pattern_good, pattern, disk, top. destruct (generic_shape A) as [-> [-> _]]. now split.
Qed.
End Shapes.
#[export] Hint Resolve arrows_last shape_last : lists.
