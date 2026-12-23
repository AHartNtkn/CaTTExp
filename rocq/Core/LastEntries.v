(* What a last structure's signature may contain (spec/kernel-summary.md §6, "Δ is last").

   A last structure exists when the forgetful functor from structures to their
   carriers creates colimits. The rows secure this by the form of the entries:
   [kernel_last_entries] says that if any row of a last structure fires, its index is a
   signature E, followed by nothing or, at (unit) and (unit-β), by a displayed type C
   ((nat) and (nat-β) have no last rows), and every entry of E after the parameters
     - is a carrier, or
     - is an operation, or a cell between operations, whose source is a carrier, or
     - belongs to the pair of entries of grpd_1 or grpd_2 at a carrier.
   So no truncation datum is among them, wherever it stands and whatever it is
   combined with: the first entry of trunc n is an operation from ⊤, P₁X, P₂X or
   P₃X, and no operation here starts anywhere but at a carrier
   ([kernel_last_operations]). StructuresGrpdExamples.v has the refused examples.

   That entries of these three forms give a forgetful functor that creates
   colimits is an argument on paper, not proved here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.Kernel.
Import ListNotations.
Section LastEntries.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool).
(* The two ends, objects, at the bottom of a type *)
Fixpoint base (A : Ty K) : option (Tm K * Tm K) := match A with arr star s t => Some (s,t) | arr B _ _ | eqv B _ _ => base B | _ => None end.
(* A carrier, or an operation or cell whose source is a carrier *)
Definition from_carrier q (E : Ctx K) (A : Ty K) := A = star \/ exists (T : Tm K) k, base A = Some (var k, T) /\ @Brep.sort_at K q E k = true.
Lemma ends_src q (E : Ctx K) S T : ends_ok false q E S T = true -> exists k, S = var k /\ @Brep.sort_at K q E k = true.
Proof. unfold ends_ok. destruct (classify q E S) as [[k|]|] eqn:e; [| destruct (classify q E T); discriminate | discriminate]. intros _.
  unfold classify in e. destruct S as [j|D A s|h ix s].
  - destruct (sort_at q E j) eqn:e'; [eauto|]. destruct (Nat.ltb j q); discriminate.
  - destruct (uses_from q (coh D A s)); discriminate.
  - destruct (uses_from q (former h ix s)); discriminate. Qed.
Lemma entry_source q (E : Ctx K) A : entry_ok false q E A = true -> from_carrier q E A.
Proof.
  unfold entry_ok. intros h.
  destruct A as [|B u v|B u v|f ix]; [now left| | |cbn in h; discriminate]; right; cbn [cshape_of] in h.
  all: repeat match type of h with
    | context [match ?x with _ => _ end] => lazymatch type of x with Ty K => destruct x; try discriminate h end
    end.
  all: destruct (ends_src _ _ _ _ h) as (k & -> & ok); eexists _, k; split; [reflexivity|exact ok].
Qed.
Lemma sig_entries q (E : Ctx K) : signature false q E = true -> forall j A, q <= j -> lookup E j = Some A -> from_carrier q E A.
Proof. unfold signature. rewrite andb_true_iff, forallb_forall. intros [le h] j A qj l.
  assert (j < len E). { clear -l. induction E as [|E IH B]; [discriminate|]. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|]. specialize (IH l). lia. }
  specialize (h j ltac:(apply in_seq; lia)). rewrite l in h. now apply entry_source. Qed.
Lemma lookup_take n (E : Ctx K) j : j < n -> lookup (Brep.take n E) j = lookup E j.
Proof. induction E as [|E IH B]; [reflexivity|]. intros h. cbn [Brep.take]. destruct (Nat.leb_spec (len (extend E B)) n); [reflexivity|].
  rewrite IH by exact h. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|reflexivity]. Qed.
(* The entry j belongs to the grpd_k pair of a carrier x, at l and l + 1 *)
Definition in_grpd_pair q (E : Ctx K) j := exists x l (A B : Ty K) k, sort_entry q E x = true /\ (l = j \/ S l = j) /\ lookup E l = Some A /\ lookup E (S l) = Some B
  /\ In k (grades_for st cell false (var x) l) /\ eqb_tys eqK [A;B] k = true.
Lemma prefix_data q E fuel : forall b j, prefix_len st cell eqK fuel false q E b <= j < b -> in_grpd_pair q E j.
Proof. induction fuel as [|f IH]; intros b j h; cbn [prefix_len] in h; [lia|].
  destruct (Nat.leb (q+2) b && datum_at st cell eqK false q E (b-2)) eqn:c; [|lia].
  destruct (Nat.lt_ge_cases j (b-2)); [apply (IH (b-2)); lia|].
  apply andb_true_iff in c as [c d]. apply Nat.leb_le in c. unfold datum_at in d.
  destruct (lookup E (b-2)) as [A|] eqn:lA; [|discriminate]. destruct (lookup E (S (b-2))) as [B|] eqn:lB; [|discriminate].
  apply existsb_exists in d as [x [_ d]]. apply andb_true_iff in d as [s d]. apply existsb_exists in d as [k [i e]].
  exists x, (b-2), A, B, k. repeat split; auto. lia. Qed.
Lemma take_all n (E : Ctx K) : len E <= n -> Brep.take n E = E.
Proof. destruct E; [reflexivity|]. intros h. cbn [Brep.take]. apply Nat.leb_le in h. now rewrite h. Qed.
Lemma prefix_le q E fuel : forall b, prefix_len st cell eqK fuel false q E b <= b.
Proof. induction fuel as [|f IH]; intros b; cbn [prefix_len]; [lia|]. destruct (_ && _); [|lia]. specialize (IH (b-2)). lia. Qed.
(* The rows of Core/Structures.v for a last structure: the index is a signature, with
   nothing after it, or with a type C after it at (unit) and (unit-β). (nat) and (nat-β)
   have no last rows, and a base is only for a first signature. *)
Lemma sig_last q iy (E : Ctx K) : structure_sig st cell false q iy = Some E -> iy = d_ctx E [] d_nil /\ signature false q E = true.
Proof. unfold structure_sig. intros T.
  repeat match type of T with match ?x with _ => _ end = _ => destruct x eqn:?; try discriminate T end; try discriminate.
  all: try (injection T as <-; auto). Qed.
Definition shown kd (rest : Data K) := rest = d_nil \/ ((kd = s_unit \/ kd = s_unit_beta) /\ exists C, unit_parts rest = Some (d_nil, C)).
Lemma st_last q i kd iy r : st_rows st cell (mk_st kd false q i) iy = Some r ->
  exists E rest, iy = d_ctx E [] rest /\ signature false q E = true /\ shown kd rest.
Proof. unfold st_rows; cbn [s_kind s_first s_q s_i]. intros h.
  destruct kd.
  all: try (destruct (structure_sig st cell false q iy) as [E|] eqn:T; [|discriminate h];
            destruct (sig_last _ _ _ T) as [-> s]; exists E, d_nil; repeat split; [exact s|now left]).
  all: try (destruct iy as [|G ls rest|A0 d0|a0 d0|s0 d0]; try discriminate h; destruct ls; try discriminate h;
            destruct (unit_parts rest) as [[base C]|] eqn:u; [|discriminate h];
            destruct (structure_sig st cell false q (d_ctx G [] base)) as [E|] eqn:T; [|discriminate h];
            destruct (sig_last _ _ _ T) as [[= <- ->] s]; exists G, rest; repeat split; [exact s|right; split; [auto|eauto]]).
  all: destruct iy as [|G ls rest|A0 d0|a0 d0|s0 d0]; try discriminate h; destruct ls; try discriminate h;
       repeat match type of h with match ?x with _ => _ end = _ => lazymatch type of x with Data K => destruct x; try discriminate h end end;
       cbv zeta in h; rewrite ?andb_false_r in h; discriminate h.
Qed.
(* Any row of a last structure: the index is a signature E, followed by nothing or, at
   (unit) and (unit-β), by a type C, and every entry of E at or after q is a carrier,
   starts at a carrier, or belongs to a grpd_k pair. *)
Theorem last_entries q i kd ix r : grpd_rows st cell eqK (mk_st kd false q i) ix = Some r ->
  exists E rest, ix = d_ctx E [] rest /\ forall j A, q <= j -> lookup E j = Some A ->
    from_carrier q (Brep.take (data_start st cell eqK false q E) E) A \/ in_grpd_pair q E j.
Proof.
  intros h.
  assert (Hs : exists E rest, ix = d_ctx E [] rest /\ signature false q (Brep.take (data_start st cell eqK false q E) E) = true).
  { unfold grpd_rows in h; cbv zeta in h; cbn [s_kind s_first s_q s_i] in h.
    destruct ix as [|G ls rest|A0 d0|a0 d0|s0 d0]; try (destruct (st_last _ _ _ _ _ h) as (E' & ? & [=] & _); fail).
    destruct ls as [|p ls]; [|destruct (st_last _ _ _ _ _ h) as (E' & ? & [=] & _)].
    exists G, rest. split; [reflexivity|].
    destruct (Nat.eqb_spec (data_start st cell eqK false q G) (len G)) as [e|ne].
    - assert (st_rows st cell (mk_st kd false q i) (d_ctx G [] rest) = Some r) as h'.
      { destruct rest; try exact h; revert h; destruct kd; try tauto; destruct (unit_parts _) as [[[] C]|]; tauto. }
      destruct (st_last _ _ _ _ _ h') as (E' & ? & [= <- _] & s & _). rewrite e, take_all by lia. exact s.
    - destruct rest.
      1: destruct (signature false q _); [reflexivity|discriminate].
      all: destruct kd; try (destruct (st_last _ _ _ _ _ h) as (E' & ? & [= <- <-] & _ & [d|[[d|d] _]]); discriminate d).
      all: match type of h with context [unit_parts ?x] => destruct (unit_parts x) as [[[] C]|] eqn:u end.
      all: try (destruct (signature false q _); [reflexivity|discriminate h]).
      all: destruct (st_last _ _ _ _ _ h) as (E' & rest' & e' & _ & [dd|[_ (C' & u')]]); injection e' as <- <-; [discriminate dd|rewrite u in u'; discriminate u']. }
  destruct Hs as (G & rest & -> & s). exists G, rest. split; [reflexivity|]. intros j A qj l.
  destruct (Nat.lt_ge_cases j (data_start st cell eqK false q G)) as [a|a].
  - left. eapply sig_entries; eauto. now rewrite lookup_take.
  - right. apply (prefix_data q G (len G) (len G)). split; [exact a|].
    clear -l. induction G as [|E IH B]; [discriminate|]. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|]. specialize (IH l). lia.
Qed.
(* So every operation of such a signature starts at a carrier. *)
Corollary last_operations q i kd E rest r : grpd_rows st cell eqK (mk_st kd false q i) (d_ctx E [] rest) = Some r ->
  forall j S T, q <= j -> lookup E j = Some (arr star S T) -> exists k, S = var k.
Proof. intros h j S T qj l. destruct (last_entries _ _ _ _ _ h) as (E' & rest0 & [= <- _] & H).
  destruct (H _ _ qj l) as [[?|(T' & k & e & _)]|(x & m & A & B & g & _ & w & lA & lB & i0 & e)]; [discriminate|injection e; eauto|].
  exfalso. destruct i0 as [<-|[<-|[]]]; cbn [eqb_tys grpd1 grpd2] in e; rewrite !andb_true_iff in e; destruct e as (e1 & e2 & _);
  destruct w as [<-|<-]; rewrite l in *; first [injection lA as <-; discriminate e1|injection lB as <-; discriminate e2]. Qed.
End LastEntries.

(* The same for the kernel's table *)
Section InKernel.
Context {N : Type} (eq_name : N -> N -> bool) (q i : nat) (kd : st_kind).
Let last := @structure N (mk_st kd false q i).
Corollary kernel_last_entries ix r : kernel_rows eq_name last ix = Some r ->
  exists E rest, ix = d_ctx E [] rest /\ forall j A, q <= j -> lookup E j = Some A ->
    from_carrier q (Brep.take (data_start structure rule (same_head eq_name) false q E) E) A \/ in_grpd_pair structure rule (same_head eq_name) q E j.
Proof. exact (last_entries structure rule (same_head eq_name) q i kd ix r). Qed.
Corollary kernel_last_operations E rest r : kernel_rows eq_name last (d_ctx E [] rest) = Some r ->
  forall j S T, q <= j -> lookup E j = Some (arr star S T) -> exists k, S = var k.
Proof. exact (last_operations structure rule (same_head eq_name) q i kd E rest r). Qed.
End InKernel.
