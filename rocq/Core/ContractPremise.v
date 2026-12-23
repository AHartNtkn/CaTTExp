(* The first form of the coherence rule can be read without its premise.

   The row of Core/Contract.v asks that κ is a substitution from Γ₀ to Δ. For a
   context Δ and an index that the rule accepts, that holds exactly when Γ₀ is Δ
   after contraction: the types of the variables that are left, carried along κ
   ([premise_iff]). κ is always typed there (Core/ContractTyped.v), and a pasting
   context is a context ([pasting_ok]). So in the rule "Δ contracts to Γ₀" is a
   computation and a comparison, with nothing to derive.

   The table keeps the premise: the proof that the rule does not see definitions
   (Core/ContractNatural.v) is by recursion on derivations, and uses the
   derivation of κ. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Pasting PastingCheck DerivedWithBase.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractNatural Core.ContractDualSide Core.ContractOrder Core.Eliminate Core.ContractComplete Core.ContractTyped.
Import ListNotations.

Section Pasting.
Context {K : Type}.
(* The types in a pasting context are made of variables. *)
Fixpoint simple (A : Old.Ty Empty_set) : bool := match A with
  | Old.star => true | Old.arr B (Old.var _) (Old.var _) => simple B | _ => false end.
Fixpoint simple_ctx (G : Old.Ctx Empty_set) : bool := match G with Old.empty => true | Old.extend G A => simple_ctx G && simple A end.
Lemma dangling_simple G x A : Pasting.dangling G x A -> simple_ctx G = true /\ simple A = true.
Proof.
  induction 1 as [|G x A d [IH1 IH2]|G f A x y d [IH1 IH2]]; cbn [simple simple_ctx] in *; [now split|rewrite IH1, IH2; now split|now split].
Qed.
Lemma simple_deep (A : Ty K) : pure_ty A = true -> simple (plain_ty A) = true -> deep_ty A = true.
Proof.
  induction A as [|B IH t u|B IH t u|k ix s]; intros p h; try reflexivity; try discriminate. cbn [pure_ty plain_ty simple] in p, h.
  apply andb_true_iff in p as [pB p]. apply andb_true_iff in p as [pt pu]. destruct t as [x|? ? ?|? ? ?]; try discriminate. destruct u as [y|? ? ?|? ? ?]; try discriminate.
  cbn [deep_ty deep_tm]. now rewrite IH.
Qed.
Lemma simple_ctx_deep (G : Ctx K) : pure_ctx G = true -> simple_ctx (plain_ctx G) = true -> deep_ctx G = true.
Proof. induction G as [|G IH A]; [reflexivity|]. cbn [pure_ctx plain_ctx simple_ctx deep_ctx]. rewrite !andb_true_iff. intros [a b] [c d]. split; [now apply IH|now apply simple_deep]. Qed.
End Pasting.

Section Premise.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).
Local Notation same := (same_name K T).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_sub := (ok_sub K T).

Theorem pasting_ok (G : Ctx K) : pure_ctx G = true -> is_pasting G = true -> ok_ctx G.
Proof.
  intros pu ps. unfold is_pasting in ps. apply PastingCheck.check_pasting_sound in ps; [|intros []].
  assert (d : deep_ctx G = true) by (apply simple_ctx_deep; [exact pu|destruct ps as [G' x h]; now apply dangling_simple in h]).
  rewrite <- (proj1 (proj2 (proj2 up_plain)) G d). destruct sides as [s1 [s2 s3]]. apply (up_ok_ctx T s1 s2 s3). apply DerivedWithBase.pasting_wf; [intros []|intros []|exact ps].
Qed.

(* The variables that are left, with the types of Δ carried along κ *)
Definition listed (D : Ctx K) (k : Sub K) (xs : list nat) : Ctx K := context (map (fun x => subst_ty (entry D x) k) xs).

Context (D : Ctx K) (wD : ok_ctx D).
Theorem premise_iff A G0 A0 keep r : coh_rows cell same plain_name (index D A G0 A0 keep) = Some r ->
  (inhabited (ok_all K T (premises r)) <->
   exists G k l, contraction cell all D = Some (G, k, l) /\ G0 = listed D (compose k (reordering l keep)) (sub_vars keep)).
Proof.
  intros found. destruct (plain_facts_of cell T _ _ _ _ _ _ found) as [(G & k & l & ys & c & el & nd & _ & xs & ek & a1 & a2 & a3 & eA & er) _ [p1 [p2 _]]].
  subst r keep. cbn [premises]. rewrite vars_arguments. split.
  - intros [given_]. exists G, k, l. split; [exact c|]. inversion given_ as [|? ? t1 _]; subst. inversion t1; subst.
    assert (o : order T D k (arguments (map var ys)) ys G0 xs) by (constructor; auto; now constructor).
    apply ctx_ext; [unfold listed; now rewrite context_len, length_map|]. intros j lt. rewrite <- a2 in lt.
    destruct (order_entry cell T D wD G k _ c ys eq_refl nd G0 xs j o lt) as [B [e1 ->]].
    unfold listed. rewrite context_lookup, nth_error_map, (nth_error_nth' _ 0 lt). cbn [option_map]. unfold entry. now rewrite e1.
  - intros (G' & k' & l' & c' & e0). rewrite c in c'. injection c' as <- <- <-.
    destruct (contract_names _ _ _ _ _ _ c) as (s & L & r_ & el' & ndL & inL & ek' & _). destruct (reduce_steps cell D _ _ _ _ _ (starts cell D) r_) as (hs & e & _ & _).
    assert (L = ys) as -> by (rewrite <- (vars_arguments (K := K) L), <- el', el; apply vars_arguments).
    assert (ll : lists_left D s ys) by now split.
    assert (lx : lists_left D s xs).
    { split; [apply (NoDup_incl_NoDup nd); [lia|exact a3]|]. intros x. split; [intros h; apply inL; refine (NoDup_length_incl nd _ a3 x h); lia|intros h; now apply a3, inL]. }
    change (compose s _) with (renamed D s ys) in ek'. rewrite ek', el, (renamed_again cell T D wD s hs ys xs e ll lx) in e0 |- *.
    pose proof (reduce_typed cell T (has_rows cell T rows) name_refl D wD all _ _ _ _ (starts cell D) (typed_start T D wD) r_) as d.
    pose proof (left_typed cell T D wD s xs (ex_intro _ hs e) d (proj2 lx) (proj1 lx)) as dk. cbn zeta in dk.
    constructor. repeat constructor; [now apply pasting_ok|]. rewrite e0. exact dk.
Qed.
End Premise.
