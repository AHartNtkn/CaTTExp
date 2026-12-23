(* What a last structure's signature may contain (spec/kernel-summary.md §6, "Δ is last").

   A last structure exists when the forgetful functor from structures to their
   carriers creates colimits. The rows secure this by the form of the entries:
   [kernel_last_entries] says that if any row of a last structure fires, other than
   (nat), (unit) and their β (whose index displays a type C besides the signature), then
   every entry after the parameters
     - is a carrier, or
     - is an operation, or a cell between operations, whose source is a carrier X or a
       carrier extended at an earlier entry x : X → P, N ↓ X or X ↓ N, or
     - belongs to the pair of entries of grpd_1 or grpd_2 at a carrier.
   So no truncation datum is among them, wherever it stands and whatever it is
   combined with: the first entry of trunc n is an operation from ⊤, P₁X, P₂X or
   P₃X, and no operation here starts anywhere but at a carrier
   ([kernel_last_operations]). StructuresGrpdExamples.v has the refused examples.

   That entries of these three forms give a forgetful functor that creates
   colimits is an argument on paper, not proved here (for the extended sources,
   notes/extension-by-comma.md §1). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.Kernel.
Import ListNotations.
Section LastEntries.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool) (eqK_sound : forall a b, eqK a b = true -> a = b).
(* The two ends, objects, at the bottom of a type *)
Fixpoint base (A : Ty K) : option (Tm K * Tm K) := match A with arr star s t => Some (s,t) | arr B _ _ | eqv B _ _ => base B | _ => None end.
(* The carrier k, or the carrier k extended at an entry d : k → P after the parameters,
   along n : N → P with N, P, n over the parameters: N ↓ X or X ↓ N *)
Definition at_carrier q (E : Ctx K) (S : Tm K) k := @Brep.sort_at K q E k = true /\
  (S = var k \/ exists dir (N P n : Tm K) d, S = ext_head st dir N P n (var k) (var d) /\
     uses_from q N = false /\ uses_from q P = false /\ uses_from q n = false /\ k < d /\ q <= d /\
     lookup E d = Some (arr star (var k) P)).
(* A carrier, or an operation or cell whose source is at a carrier *)
Definition from_carrier q (E : Ctx K) (A : Ty K) := A = star \/ exists (S T : Tm K) k, base A = Some (S, T) /\ at_carrier q E S k.
Lemma ext_args_sound t N P n X x : ext_args st eqK t = Some (N, P, n, X, x) -> exists dir, t = ext_head st dir N P n X x.
Proof. unfold ext_args. destruct t as [|D A s|h ix s]; try discriminate.
  repeat match goal with |- match ?x with _ => _ end = _ -> _ => lazymatch type of x with bool => fail | _ => destruct x; try discriminate end end.
  destruct (eqK h (st (mk_st s_form false 5 5))) eqn:e1; [|discriminate]. apply eqK_sound in e1 as ->. cbn [andb].
  destruct (eqb_ctx K eqK c (ext_sig (K := K) true)) eqn:e2; cbn [orb].
  - intros [= <- <- <- <- <-]. apply (proj1 (proj2 (proj2 (eqb_sound K eqK eqK_sound)))) in e2 as ->. now exists true.
  - destruct (eqb_ctx K eqK c (ext_sig (K := K) false)) eqn:e3; [|discriminate].
    intros [= <- <- <- <- <-]. apply (proj1 (proj2 (proj2 (eqb_sound K eqK eqK_sound)))) in e3 as ->. now exists false. Qed.
Ltac const_case e := cbn iota in e;
  lazymatch type of e with context [uses_from ?q ?t] => destruct (uses_from q t) end; [discriminate e|injection e as <-; cbn in *; discriminate].
Lemma ends_src q (E : Ctx K) S T : ends_ok st eqK false q E S T = true -> exists k, at_carrier q E S k.
Proof. unfold ends_ok. destruct (classify st eqK q E S) as [c|] eqn:e; [|discriminate].
  destruct (classify st eqK q E T) as [ct|]; [|discriminate]. intros h0.
  assert (h : match c with p_const => false | _ => true end = true) by (destruct ct, c; cbn in *; congruence). clear h0.
  unfold classify in e.
  destruct S as [j|D A s|f ix s].
  - destruct (sort_at q E j) eqn:sj; [injection e as <-; exists j; split; auto|].
    destruct (Nat.ltb j q); [injection e as <-|]; discriminate.
  - cbn in e. destruct (sub_uses q s); [discriminate|injection e as <-; discriminate].
  - destruct (ext_args st eqK (former f ix s)) as [[[[[N P] n] X] x]|] eqn:a; [|const_case e].
    destruct X as [k| |]; [|const_case e|const_case e]. destruct x as [d| |]; [|const_case e|const_case e].
    destruct (_ && _) eqn:c'; [|const_case e]. injection e as <-.
    rewrite !andb_true_iff in c'. destruct c' as ((((nu & sk) & kd) & qd) & l).
    rewrite negb_true_iff, !orb_false_iff in nu. destruct nu as ((uN & uP) & un).
    apply Nat.ltb_lt in kd. apply Nat.leb_le in qd.
    destruct (lookup E d) as [B|] eqn:lB; [|discriminate].
    destruct B as [|B0 S0 P'|B0 S0 P'|]; try discriminate. destruct B0; try discriminate. destruct S0 as [k'| |]; try discriminate.
    apply andb_true_iff in l as [kk pp]. apply Nat.eqb_eq in kk as <-.
    apply (proj1 (proj2 (eqb_sound K eqK eqK_sound))) in pp as ->.
    destruct (ext_args_sound _ _ _ _ _ _ a) as [dir ->]. exists k; split; [exact sk|right].
    exists dir, N, P, n, d. repeat split; auto. Qed.
Lemma entry_source q (E : Ctx K) A : entry_ok st eqK false q E A = true -> from_carrier q E A.
Proof.
  unfold entry_ok. intros h.
  destruct A as [|B u v|B u v|f ix]; [now left| | |cbn in h; discriminate]; right; cbn [cshape_of] in h.
  all: repeat match type of h with
    | context [match ?x with _ => _ end] => lazymatch type of x with Ty K => destruct x; try discriminate h end
    end.
  all: destruct (ends_src _ _ _ _ h) as (k & ok); eexists _, _, k; split; [reflexivity|exact ok].
Qed.
Lemma sig_entries q (E : Ctx K) : signature st eqK false q E = true -> forall j A, q <= j -> lookup E j = Some A -> from_carrier q E A.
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
(* Any row of a last structure with a plain index: every entry at or after q is a
   carrier, starts at a carrier, or belongs to a grpd_k pair. *)
Theorem last_entries q i kd ix r : kd <> s_nat -> kd <> s_nat_beta -> kd <> s_unit -> kd <> s_unit_beta -> grpd_rows st cell eqK (mk_st kd false q i) ix = Some r ->
  exists E, ix = d_ctx E [] d_nil /\ forall j A, q <= j -> lookup E j = Some A ->
    from_carrier q (Brep.take (data_start st cell eqK false q E) E) A \/ in_grpd_pair q E j.
Proof.
  intros n1 n2 n3 n4 h.
  assert (S0 : forall ix, st_rows st cell eqK (mk_st kd false q i) ix = Some r -> exists E, ix = d_ctx E [] d_nil /\ signature st eqK false q E = true).
  { clear h. intros iy h. unfold st_rows in h; cbn [s_kind s_first s_q s_i] in h.
    assert (T : exists E, structure_sig st cell eqK false q iy = Some E) by (destruct kd; try congruence; destruct (structure_sig st cell eqK false q iy); eauto; discriminate).
    destruct T as [E T]. unfold structure_sig in T. repeat match type of T with match ?x with _ => _ end = _ => destruct x eqn:?; try discriminate T end; try discriminate. eauto. }
  unfold grpd_rows in h; cbn [s_kind s_first s_q s_i] in h.
  destruct ix as [|G ls rest|A0 d0|a0 d0|s0 d0]; try (destruct (S0 _ h) as (E' & [=] & _); fail).
  destruct ls as [|p ls]; [|destruct (S0 _ h) as (E' & [=] & _)].
  destruct rest; try (destruct (S0 _ h) as (E' & [=] & _); fail).
  exists G. split; [reflexivity|]. intros j A qj l.
  destruct (Nat.eqb_spec (data_start st cell eqK false q G) (len G)) as [e|ne].
  - destruct (S0 _ h) as (E' & [= <-] & s). left. rewrite e, take_all by lia. eapply sig_entries; eauto.
  - destruct (signature st eqK false q (Brep.take (data_start st cell eqK false q G) G)) eqn:s; [|discriminate].
    destruct (Nat.lt_ge_cases j (data_start st cell eqK false q G)) as [a|a].
    + left. eapply sig_entries; eauto. now rewrite lookup_take.
    + right. apply (prefix_data q G (len G) (len G)). split; [exact a|].
      clear -l. induction G as [|E IH B]; [discriminate|]. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|]. specialize (IH l). lia.
Qed.
(* So every operation of such a signature starts at a carrier, or at a carrier extended. *)
Corollary last_operations q i kd E r : kd <> s_nat -> kd <> s_nat_beta -> kd <> s_unit -> kd <> s_unit_beta -> grpd_rows st cell eqK (mk_st kd false q i) (d_ctx E [] d_nil) = Some r ->
  forall j S T, q <= j -> lookup E j = Some (arr star S T) -> exists k, at_carrier q (Brep.take (data_start st cell eqK false q E) E) S k.
Proof. intros a b c d h j S T qj l. destruct (last_entries _ _ _ _ _ a b c d h) as (E' & [= <-] & H).
  destruct (H _ _ qj l) as [[?|(S' & T' & k & e & ok)]|(x & m & A & B & g & _ & w & lA & lB & i0 & e)]; [discriminate|injection e as <- <-; eauto|].
  exfalso. destruct i0 as [<-|[<-|[]]]; cbn [eqb_tys grpd1 grpd2] in e; rewrite !andb_true_iff in e; destruct e as (e1 & e2 & _);
  destruct w as [<-|<-]; rewrite l in *; first [injection lA as <-; discriminate e1|injection lB as <-; discriminate e2]. Qed.
End LastEntries.

(* The same for the kernel's table *)
Section InKernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (q i : nat) (kd : st_kind).
Let last := @structure N (mk_st kd false q i).
Corollary kernel_last_entries ix r : kd <> s_nat -> kd <> s_nat_beta -> kd <> s_unit -> kd <> s_unit_beta -> kernel_rows eq_name last ix = Some r ->
  exists E, ix = d_ctx E [] d_nil /\ forall j A, q <= j -> lookup E j = Some A ->
    from_carrier structure q (Brep.take (data_start structure rule (same_head eq_name) false q E) E) A \/ in_grpd_pair structure rule (same_head eq_name) q E j.
Proof. exact (last_entries structure rule (same_head eq_name) (same_head_sound eq_name eq_sound) q i kd ix r). Qed.
Corollary kernel_last_operations E r : kd <> s_nat -> kd <> s_nat_beta -> kd <> s_unit -> kd <> s_unit_beta -> kernel_rows eq_name last (d_ctx E [] d_nil) = Some r ->
  forall j S T, q <= j -> lookup E j = Some (arr star S T) ->
    exists k, at_carrier structure q (Brep.take (data_start structure rule (same_head eq_name) false q E) E) S k.
Proof. exact (last_operations structure rule (same_head eq_name) (same_head_sound eq_name eq_sound) q i kd E r). Qed.
End InKernel.
