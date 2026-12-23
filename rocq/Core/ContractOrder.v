(* A context has at most one coherence of each type (`contraction_unique`): two
   accepted indexes of the first form over the same Δ and A are equal. Γ₀, A₀ and
   the order in which Γ₀ lists what is left are stored in an index because reading a
   term is by recursion on it, and they are not a choice. This is for the globular
   condition (coh_rows). With the planar condition of PlanarTree.v other orders of Γ₀
   pass, so it fails there (Core/PlanarOrderExamples.v, notes/planar-order-of-gamma0.md).

   The contraction is computed, so both indexes list the same variables. The two
   orders differ by a renaming between two pasting contexts, and that is the identity
   (PasteRigid.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteRigid PastingCheck.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Maps Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractNatural Core.ContractDual Core.ContractDualSide Core.ContractDualRow Core.ContractDualCells.
Import ListNotations.

(* What is used of the table: a coherence over Δ at A has arity Δ and type A. It holds for
   the coherence rule with any condition and any further heads ([with_reads]). *)
Definition plain_reads {K} (cell : coh_name -> K) (T : table K) : Prop := forall D A G0 A0 keep r,
  term_rows K T (cell plain_name) (index D A G0 A0 keep) = Some r -> arity r = D /\ result r = A.
Lemma with_reads {K} (cell : coh_name -> K) (T : table K) extra accept :
  (forall ix, term_rows K T (cell plain_name) ix = coh_rows_with cell (same_name K T) extra accept plain_name ix) -> plain_reads cell T.
Proof.
  intros rows D A G0 A0 keep r. rewrite rows. unfold index. cbn [coh_rows_with]. destruct (contraction cell all D) as [[[G k] l]|]; [|discriminate].
  destruct (_ && _); [|discriminate]. now intros [= <-].
Qed.

Section Order.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).

(* A typed term with the head of refl is refl. *)
Hypothesis plain : plain_reads cell T.
Hypothesis name_refl : forall k, same k k = true.
Lemma refl_head B1 u1 k R s1 B2 u2 : refl_ B1 u1 = former k R s1 -> generic B1 = generic B2 -> poles B1 = poles B2 -> refl_ B2 u2 = former k R (sub_extend (boundary B2) u2).
Proof.
  unfold Contract.refl_. intros e g p. assert (d : dim B1 = dim B2) by (rewrite <- (generic_dim B1), <- (generic_dim B2), g; reflexivity). rewrite d in e. cbn [refl_at] in *. rewrite g, p in e. unfold coherence in *.
  destruct (contract _ _ _) as [[[? ?] ?]|]; [|discriminate]. injection e as <- <- _. reflexivity.
Qed.
Lemma refl_result B1 u1 k R s1 r : refl_ B1 u1 = former k R s1 -> term_rows K T k R = Some r -> let v := var (len (poles B1)) in arity r = disk B1 /\ result r = eqv (generic B1) v v.
Proof.
  unfold Contract.refl_. cbn [refl_at]. unfold coherence. match goal with |- context [contract ?r ?c ?D] => destruct (contract r c D) as [[[G0 k0] l0]|]; [|discriminate] end. intros [= <- <- _] row. exact (plain _ _ _ _ _ _ row).
Qed.
Lemma refl_typed_as G B1 u1 k R s1 B2 a b s2 : refl_ B1 u1 = former k R s1 -> generic B1 = generic B2 -> poles B1 = poles B2 -> ok_tm G (former k R s2) (eqv B2 a b) -> a = b /\ former k R s2 = refl_ B2 a.
Proof.
  intros e g p d. rewrite (refl_head _ _ _ _ _ B2 a e g p). inversion d as [| |? ? ? r ? row _ args eG ek eA]; subst.
  destruct (refl_result _ _ _ _ _ _ e row) as [er eres]. rewrite er in args. rewrite eres in eA. inversion args as [|? s ? t ? ds dt]; subst. pose proof (sub_length T _ _ _ ds) as Ls.
  cbn [subst_ty subst_tm] in eA. rewrite snoc_last in eA by congruence. injection eA as eB ea eb. subst a b. split; [reflexivity|]. f_equal. f_equal. rewrite <- eB, boundary_subst.
  destruct (generic_shape B1) as [_ [_ ->]]. rewrite ids_past by lia. rewrite <- Ls. symmetry. apply compose_ids.
Qed.

Lemma pure_lookup (G : Ctx K) i A : pure_ctx G = true -> lookup G i = Some A -> pure_ty A = true.
Proof. induction G as [|G IH B]; [discriminate|]. cbn [pure_ctx lookup]. intros h. apply andb_true_iff in h as [a b]. destruct (Nat.eqb _ _); [intros [= <-]; exact b|auto]. Qed.
Lemma plain_lookup (G : Ctx K) i : Old.lookup (plain_ctx G) i = option_map plain_ty (lookup G i).
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [plain_ctx Old.lookup lookup]. rewrite plain_len. now destruct (Nat.eqb i (len G)). Qed.
Lemma ctx_ext (G H : Ctx K) : len G = len H -> (forall i, i < len G -> lookup G i = lookup H i) -> G = H.
Proof.
  revert H. induction G as [|G IH A]; intros [|H B] l e; try discriminate; [reflexivity|]. cbn [len] in *. injection l as l. f_equal.
  - apply IH; [exact l|]. intros i lt. specialize (e i ltac:(lia)). now rewrite !lookup_down in e by lia.
  - specialize (e (len G) ltac:(lia)). rewrite lookup_top in e. rewrite l, lookup_top in e. now injection e.
Qed.

Section Two.
Context (D : Ctx K) (wD : ok_ctx D) (G : Ctx K) (k l : Sub K) (c : contraction cell all D = Some (G, k, l)) (ys : list nat) (el : l = arguments (map (var (K := K)) ys)) (nd : NoDup ys).
Local Notation iD := (ctx_scope K T D wD).
Definition through (xs : list nat) : Sub K := compose k (reordering l (arguments (map var xs))).
Lemma through_ty xs A : ty_in (len D) A = true -> subst_ty A (through xs) = subst_ty (subst_ty A k) (reordering l (arguments (map var xs))).
Proof. intros h. symmetry. apply assoc. now rewrite (proj1 (contraction_scope cell D iD _ _ _ _ c)). Qed.
Lemma through_tm xs t : tm_in (len D) t = true -> subst_tm t (through xs) = subst_tm (subst_tm t k) (reordering l (arguments (map var xs))).
Proof. intros h. symmetry. apply assoc. now rewrite (proj1 (contraction_scope cell D iD _ _ _ _ c)). Qed.
Lemma reordering_at xs w : w < length ys -> sub_lookup (reordering l (arguments (map (var (K := K)) xs))) w = var (index_in (nth w ys 0) xs).
Proof.
  intros lt. rewrite el, reordering_vars, <- (map_map (fun y => index_in y xs) (var (K := K))), lookup_arguments by (now rewrite length_map). f_equal.
  rewrite (nth_indep _ 0 (index_in 0 xs)) by (now rewrite length_map). apply (map_nth (fun y => index_in y xs)).
Qed.
(* A variable that is left is kept, and what has a variable for its value has the value of one that is left. *)
Lemma left_kept y : In y ys -> y < len D /\ sub_lookup k y = var (index_in y ys).
Proof.
  intros h. destruct (contract_names _ _ _ _ _ _ c) as (s & zs & r & el' & _ & left_ & ek & _).
  assert (zs = ys) as -> by (rewrite <- (vars_arguments (K := K) zs), <- el', el; apply vars_arguments). destruct (proj1 (left_ y) h) as [ly ky]. split; [exact ly|]. apply is_left_ok in ky.
  destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r) as (hs & e & _). destruct (elim_scope cell D iD s hs e) as [L _]. rewrite ek, compose_at, ky by lia. cbn [subst_tm]. now rewrite lookup_list by exact ly.
Qed.
Lemma value_var t i xs : tm_in (len D) t = true -> subst_tm t (through xs) = var i -> exists w, w < length ys /\ subst_tm t k = var w /\ i = index_in (nth w ys 0) xs.
Proof.
  intros st_ e. rewrite through_tm in e by exact st_. destruct (var_before _ _ _ e) as [w [ew e']]. exists w. assert (lw : w < length ys).
  { destruct (contraction_scope cell D iD _ _ _ _ c) as [Lk sk]. assert (h : tm_in (sub_len l) (subst_tm t k) = true) by (apply subst_in; [now rewrite Lk|exact sk]). rewrite ew, el, arguments_length, length_map in h. now apply Nat.ltb_lt in h. }
  split; [exact lw|]. split; [exact ew|]. rewrite reordering_at in e' by exact lw. now injection e'.
Qed.

(* Two orders, each a pasting context *)
Record order (G1 : Ctx K) (xs : list nat) : Prop := { o_len : length xs = len G1; o_ys : length xs = length ys; o_in : incl ys xs; o_typed : inhabited (ok_sub G1 (through xs) D) }.
Lemma order_nodup G1 xs : order G1 xs -> NoDup xs. Proof. intros o. apply (NoDup_incl_NoDup nd); [rewrite (o_ys _ _ o); lia|exact (o_in _ _ o)]. Qed.
Lemma order_back G1 xs : order G1 xs -> incl xs ys. Proof. intros o. apply NoDup_length_incl; [exact nd|rewrite (o_ys _ _ o); lia|exact (o_in _ _ o)]. Qed.
Lemma through_left G1 xs y : order G1 xs -> In y ys -> sub_lookup (through xs) y = var (index_in y xs).
Proof.
  intros o h. destruct (left_kept y h) as [ly ky]. unfold through. rewrite compose_at by (now rewrite (proj1 (contraction_scope cell D iD _ _ _ _ c))). rewrite ky. cbn [subst_tm].
  destruct (In_nth _ _ 0 h) as [w [lw e]]. rewrite <- e at 1. rewrite index_nth by assumption. now rewrite reordering_at, e.
Qed.
Lemma order_entry G1 xs j : order G1 xs -> j < length xs -> exists A, lookup D (nth j xs 0) = Some A /\ lookup G1 j = Some (subst_ty A (through xs)).
Proof.
  intros o lt. set (y := nth j xs 0). assert (h : In y ys) by (apply (order_back _ _ o), nth_In, lt). destruct (left_kept y h) as [ly _].
  assert (there : exists A, lookup D y = Some A). { clear -ly. induction D as [|H IH B]; cbn [len lookup] in *; [lia|]. destruct (Nat.eqb_spec y (len H)); [eauto|]. apply IH. lia. }
  destruct there as [A at_]. exists A. split; [exact at_|]. destruct (o_typed _ _ o) as [d]. pose proof (var_subst K T D _ _ d iD y A at_) as v. rewrite (through_left _ _ _ o h) in v. unfold y in v at 1. rewrite index_nth in v by (eauto using order_nodup). now inversion v.
Qed.
Lemma renames G1 xs1 G2 xs2 : order G1 xs1 -> order G2 xs2 -> pure_ctx G1 = true -> PasteRigid.renaming (plain_ctx G1) (plain_ctx G2) (fun j => index_in (nth j xs1 0) xs2) (fun j => index_in (nth j xs2 0) xs1).
Proof.
  intros o1 o2 pu1. assert (go : forall H1 H2 zs1 zs2, order H1 zs1 -> order H2 zs2 -> forall j, j < length zs1 -> index_in (nth j zs1 0) zs2 < length zs2 /\ nth (index_in (nth j zs1 0) zs2) zs2 0 = nth j zs1 0).
  { intros H1 H2 zs1 zs2 a1 a2 j lt. assert (h : In (nth j zs1 0) zs2) by (apply (o_in _ _ a2), (order_back _ _ a1), nth_In, lt). destruct (In_nth _ _ 0 h) as [i [li e]]. rewrite <- e, index_nth by (eauto using order_nodup). now split. }
  constructor; rewrite ?plain_len.
  - rewrite <- (o_len _ _ o1), <- (o_len _ _ o2), (o_ys _ _ o1), (o_ys _ _ o2). reflexivity.
  - intros p lt. rewrite <- (o_len _ _ o1) in lt. rewrite <- (o_len _ _ o2). now apply (go G1 G2).
  - intros p lt. rewrite <- (o_len _ _ o1) in lt. rewrite (proj2 (go G1 G2 xs1 xs2 o1 o2 p lt)). apply index_nth; eauto using order_nodup.
  - intros p s t [B e]. rewrite plain_lookup in e. destruct (lookup G1 p) as [A1|] eqn:e1; [|discriminate]. pose proof (lookup_below _ _ _ e1) as lt. rewrite <- (o_len _ _ o1) in lt.
    destruct (order_entry _ _ p o1 lt) as [A [eA e1']]. rewrite e1 in e1'. injection e1' as ->. pose proof (pure_lookup _ _ _ pu1 e1) as pA. destruct (go G1 G2 xs1 xs2 o1 o2 p lt) as [lq nq].
    destruct (order_entry _ _ _ o2 lq) as [A' [eA' e2]]. rewrite nq, eA in eA'. injection eA' as <-.
    injection e as e. destruct A as [|C a b|C a b|]; try discriminate. cbn [subst_ty plain_ty pure_ty] in e, pA. apply andb_true_iff in pA as [_ pA]. apply andb_true_iff in pA as [pa pb].
    injection e as _ ea eb. pose proof (lookup_scope _ _ _ iD eA) as sc. cbn [ty_in] in sc. apply andb_true_iff in sc as [_ sc]. apply andb_true_iff in sc as [sa sb].
    assert (one : forall t i, tm_in (len D) t = true -> pure_tm (subst_tm t (through xs1)) = true -> plain_tm (subst_tm t (through xs1)) = Old.var i -> subst_tm t (through xs2) = var (index_in (nth i xs1 0) xs2)).
    { intros t0 i st_ pt h. destruct (subst_tm t0 (through xs1)) as [i'|? ? ?|? ? ?] eqn:e0; try discriminate. injection h as ->. destruct (value_var _ _ _ st_ e0) as [w [lw [ew ->]]].
      rewrite through_tm, ew by exact st_. cbn [subst_tm]. rewrite reordering_at by exact lw. do 2 f_equal. assert (h : In (nth w ys 0) xs1) by (apply (o_in _ _ o1), nth_In, lw).
      destruct (In_nth _ _ 0 h) as [z [lz ez]]. rewrite <- ez, index_nth by (eauto using order_nodup). reflexivity. }
    exists (plain_ty (subst_ty C (through xs2))). rewrite plain_lookup, e2. cbn [option_map subst_ty plain_ty]. now rewrite (one a s sa pa ea), (one b t sb pb eb).
Qed.
Lemma one_order G1 xs1 G2 xs2 : order G1 xs1 -> order G2 xs2 -> pure_ctx G1 = true -> pure_ctx G2 = true -> is_pasting G1 = true -> is_pasting G2 = true -> G1 = G2 /\ xs1 = xs2.
Proof.
  intros o1 o2 u1 u2 p1 p2. destruct (PasteRigid.pasting_rigid no_name (fun k => match k with end) _ _ _ _ p1 p2 (renames _ _ _ _ o1 o2 u1) (renames _ _ _ _ o2 o1 u2)) as [_ idf]. rewrite plain_len in idf.
  assert (ll : length xs1 = length xs2) by (now rewrite (o_ys _ _ o1), (o_ys _ _ o2)).
  assert (e : xs1 = xs2).
  { apply (nth_ext _ _ 0 0 ll). intros j lt. assert (h : In (nth j xs1 0) xs2) by (apply (o_in _ _ o2), (order_back _ _ o1), nth_In, lt). destruct (In_nth _ _ 0 h) as [i [li ei]].
    specialize (idf j ltac:(rewrite <- (o_len _ _ o1); exact lt)). cbn beta in idf. rewrite <- ei, index_nth in idf by (eauto using order_nodup). now rewrite <- ei, idf. }
  split; [|exact e]. subst xs2. apply ctx_ext; [now rewrite <- (o_len _ _ o1), <- (o_len _ _ o2)|]. intros j lt. rewrite <- (o_len _ _ o1) in lt.
  destruct (order_entry _ _ j o1 lt) as [A [a1 ->]]. destruct (order_entry _ _ j o2 lt) as [A' [a2 ->]]. congruence.
Qed.
End Two.
Theorem contraction_unique D A G1 A1 keep1 r1 G2 A2 keep2 r2 : ok_ctx D ->
  coh_rows cell same plain_name (index D A G1 A1 keep1) = Some r1 -> ok_all K T (premises r1) ->
  coh_rows cell same plain_name (index D A G2 A2 keep2) = Some r2 -> ok_all K T (premises r2) -> index D A G1 A1 keep1 = index D A G2 A2 keep2 /\ r1 = r2.
Proof.
  intros wD f1 g1 f2 g2.
  destruct (plain_facts_of cell T _ _ _ _ _ _ f1) as [(G & k & l & ys & c & el & nd & _ & xs1 & ek1 & a1 & a2 & a3 & eA1 & er1) _ [pu1 [pa1 _]]].
  destruct (plain_facts_of cell T _ _ _ _ _ _ f2) as [(G' & k' & l' & ys' & c' & el' & nd' & _ & xs2 & ek2 & b1 & b2 & b3 & eA2 & er2) _ [pu2 [pa2 _]]].
  rewrite c in c'. injection c' as <- <- <-. assert (ys' = ys) as -> by (rewrite <- (vars_arguments (K := K) ys'), <- el', el; apply vars_arguments).
  subst r1 r2 A1 A2 keep1 keep2. cbn [premises] in g1, g2. inversion g1 as [|? ? t1 _]; subst. inversion t1; subst. inversion g2 as [|? ? t2 _]; subst. inversion t2; subst.
  destruct (one_order D wD G k (arguments (map var ys)) c ys eq_refl nd G1 xs1 G2 xs2) as [-> ->]; auto; constructor; auto; now constructor.
Qed.
End Order.
