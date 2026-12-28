(* A context has at most one coherence of each type (`contraction_unique`): two
   accepted indexes of the first form over the same Δ and A are equal, with any
   condition on Γ₀ and A₀. Γ₀, A₀ and the order in which Γ₀ lists what is left are
   stored in an index because reading a term is by recursion on it, and they are not a
   choice: the rule computes all three. Core/ContractArrange.v says why the order that
   is computed is enough: a pasting context has no other. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.Variables Core.ContractRun Core.ContractInduction.
Import ListNotations.

(* What is used of the table: a coherence over Δ at A has arity Δ and type A. It holds for
   the coherence rule with any condition and any further heads ([with_reads]). *)
Definition plain_reads {K} (cell : coh_name -> K) (T : table K) : Prop := forall D A G0 A0 keep r,
  term_rows K T (cell plain_name) (index D A G0 A0 keep) = Some r -> arity r = D /\ result r = A.
Lemma with_reads {K} (cell : coh_name -> K) (T : table K) extra accept :
  (forall ix, term_rows K T (cell plain_name) ix = coh_rows_with cell (same_name K T) extra accept plain_name ix) -> plain_reads cell T.
Proof.
  intros rows D A G0 A0 keep r. rewrite rows. unfold index. cbn [coh_rows_with]. destruct (full_contraction cell D) as [[[G k] l]|]; [|discriminate].
  destruct (_ && _); [|discriminate]. now intros [= <-].
Qed.
Lemma side_last {K} (G : Ctx K) A : side G A = true -> last_gaps A = true.
Proof. unfold side. now intros [l _]%andb_true_iff. Qed.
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
  destruct (option_map arranged (contract _ _ _)) as [[[? ?] ?]|]; [|discriminate]. injection e as <- <- _. reflexivity.
Qed.
Lemma refl_result B1 u1 k R s1 r : refl_ B1 u1 = former k R s1 -> term_rows K T k R = Some r -> let v := var (len (poles B1)) in arity r = disk B1 /\ result r = eqv (generic B1) v v.
Proof.
  unfold Contract.refl_. cbn [refl_at]. unfold coherence. match goal with |- context [contract ?r ?c ?D] => destruct (option_map arranged (contract r c D)) as [[[G0 k0] l0]|]; [|discriminate] end. intros [= <- <- _] row. exact (plain _ _ _ _ _ _ row).
Qed.
Lemma refl_typed_as G B1 u1 k R s1 B2 a b s2 : lists_at false B1 = true -> refl_ B1 u1 = former k R s1 -> generic B1 = generic B2 -> poles B1 = poles B2 -> ok_tm G (former k R s2) (eqv B2 a b) -> a = b /\ former k R s2 = refl_ B2 a.
Proof.
  intros lB e g p d. rewrite (refl_head _ _ _ _ _ B2 a e g p). inversion d as [| |? ? ? r ? row _ args eG ek eA]; subst.
  destruct (refl_result _ _ _ _ _ _ e row) as [er eres]. rewrite er in args. rewrite eres in eA. inversion args as [|? s ? t ? ds dt]; subst. pose proof (sub_length T _ _ _ ds) as Ls.
  cbn [subst_ty subst_tm] in eA. rewrite snoc_last in eA by congruence. injection eA as eB ea eb. subst a b. split; [reflexivity|]. f_equal. f_equal. rewrite <- eB, boundary_subst by exact (lists_generic_at false B1 lB).
  destruct (generic_shape B1) as [_ [_ ->]]. rewrite ids_past by lia. rewrite <- Ls. symmetry. apply compose_ids.
Qed.

Theorem contraction_unique extra accept D A G1 A1 keep1 r1 G2 A2 keep2 r2 :
  coh_rows_with cell same extra accept plain_name (index D A G1 A1 keep1) = Some r1 -> coh_rows_with cell same extra accept plain_name (index D A G2 A2 keep2) = Some r2 ->
  index D A G1 A1 keep1 = index D A G2 A2 keep2 /\ r1 = r2.
Proof.
  assert (reads : forall G0 A0 keep0 r, coh_rows_with cell same extra accept plain_name (index D A G0 A0 keep0) = Some r ->
    exists k, full_contraction cell D = Some (G0, k, keep0) /\ subst_ty A k = A0 /\ r = {| premises := [is_sub G0 k D]; arity := D; result := A |}).
  { intros G0 A0 keep0 r. unfold index. cbn [coh_rows_with]. destruct (full_contraction cell D) as [[[G k] keep]|]; [|discriminate]. destruct (_ && _) eqn:e; [|discriminate]. intros [= <-].
    rewrite !andb_true_iff in e. destruct e as (a1 & a2 & a3 & _). apply (eqb_sound K same (same_name_sound K T)) in a1, a2, a3. subst. now exists k. }
  intros f1 f2. apply reads in f1 as (k & e1 & <- & ->). apply reads in f2 as (k' & e2 & <- & ->). rewrite e1 in e2. injection e2 as <- <- <-. now split.
Qed.
End Order.
