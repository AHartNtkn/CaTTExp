(* What a last structure's signature may contain (spec/kernel-summary.md §6, "Δ is last").

   A last structure exists when the forgetful functor from structures to their
   carriers creates colimits. The rows secure this by the form of the entries:
   [kernel_last_entries] says that if any row of a last structure fires, its index is a
   signature E, followed by nothing or, at (unit) and (unit-β), by a displayed type C,
   possibly over a frame ((nat) and (nat-β) have no last rows); and every
   entry of E after the parameters
     - is a carrier, or
     - is an operation, or a cell between operations, whose source is a carrier X or a
       carrier extended at an earlier entry x : X → P, N ↓ X or X ↓ N, or (for an
       operation) a list ⟪K⃗, X, K⃗′⟫ with one carrier X and the K's over the parameters,
       or X × K, the product former with one carrier X and the other place over the
       parameters (X.N at P := ⊤).
   An index that displays data has no last row: a last signature carries no grade
   (Core/StructuresGrpd.v, `no_last_data`; Core(Y) is the last structure of Core/CoreCan.v).
   So no truncation datum is among them, wherever it stands and whatever it is
   combined with: the first entry of trunc n is an operation from ⊤, P₁X, P₂X or
   P₃X, and no operation here starts anywhere but at a carrier
   ([kernel_last_operations]). StructuresGrpdExamples.v has the refused examples.

   That entries of these forms give a forgetful functor that creates
   colimits is an argument on paper, not proved here (for the extended sources,
   notes/extension-by-comma.md §1). The table's test of equal heads is assumed sound, which is
   needed to read N ↓ X off [ext_source]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.Kernel.
Import ListNotations.
Section LastEntries.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool) (eqK_sound : forall a b, eqK a b = true -> a = b) (mm : Multimap.mm_name -> K).
(* The two ends, objects, at the bottom of a type *)
Fixpoint base (A : Ty K) : option (Tm K * Tm K) := match A with arr star s t => Some (s,t) | arr B _ _ | eqv B _ _ => base B | _ => None end.
(* The carrier k, or the carrier k extended at an entry d : k → P after the parameters,
   along n : N → P with N, P, n over the parameters: N ↓ X or X ↓ N *)
Definition at_carrier q (E : Ctx K) (S : Tm K) k := @Brep.sort_at K q E k = true /\
  (S = var k \/ (exists dir (N P n : Tm K) d, S = ext_head st dir N P n (var k) (var d) /\
     uses_from q N = false /\ uses_from q P = false /\ uses_from q n = false /\ k < d /\ q <= d /\
     lookup E d = Some (arr star (var k) P)) \/
   (* a list ⟪T₁ … Tₙ⟫ with the carrier k at one place and the other places over the parameters *)
   (exists s i, S = former (mm (Multimap.mm_list (sub_len s - 2))) d_nil s /\ 2 <= sub_len s /\
     nth_error (sub_list s) i = Some (var k) /\ forall j t, j <> i -> nth_error (sub_list s) j = Some t -> uses_from q t = false) \/
   (* X × K: the product former with the carrier k at one place and the other places over the parameters *)
   (exists s i, S = former (st (mk_st s_form false 2 2)) (d_ctx prod_sig [] d_nil) s /\
     nth_error (sub_list s) i = Some (var k) /\ forall j t, j <> i -> nth_error (sub_list s) j = Some t -> uses_from q t = false)).
(* A carrier, or an operation or cell whose source is at a carrier (an operation's source may be a list) *)
Definition from_carrier q (E : Ctx K) (A : Ty K) := A = star \/ exists (S T : Tm K) k, base A = Some (S, T) /\ at_carrier q E S k.
Lemma const_uses q (E : Ctx K) t : classify st eqK mm q E t = Some p_const -> uses_from q t = false.
Proof. exact (classify_const_uses st eqK mm q E t). Qed.
Lemma parts_fixed q (E : Ctx K) ts ps : all_parts st eqK mm q E ts = Some ps -> filter is_sort ps = [] -> forallb (fun p => negb (is_open p)) ps = true ->
  forall t, In t ts -> uses_from q t = false.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h f no u i; [destruct i|]. cbn [all_parts] in h.
  destruct (classify st eqK mm q E t) as [p|] eqn:c; [|discriminate]; destruct (all_parts st eqK mm q E ts) as [ps'|] eqn:a; [|destruct p; discriminate].
  destruct p as [k| |]; try discriminate; injection h as <-; cbn [filter is_sort forallb is_open negb andb] in f, no; try discriminate.
  destruct i as [<-|i]; [exact (const_uses _ _ _ c)|exact (IH _ eq_refl f no _ i)].
Qed.
Lemma parts_one q (E : Ctx K) ts ps : all_parts st eqK mm q E ts = Some ps -> length (filter is_sort ps) = 1 -> forallb (fun p => negb (is_open p)) ps = true ->
  exists k i, sort_at q E k = true /\ nth_error ts i = Some (var k) /\ forall j t, j <> i -> nth_error ts j = Some t -> uses_from q t = false.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h f no; cbn [all_parts] in h; [injection h as <-; discriminate f|].
  destruct (classify st eqK mm q E t) as [p|] eqn:c; [|discriminate]; destruct (all_parts st eqK mm q E ts) as [ps'|] eqn:a; [|destruct p; discriminate].
  destruct p as [k| |]; try discriminate; injection h as <-; cbn [filter is_sort length forallb is_open negb andb] in f, no; try discriminate.
  - destruct (classify_sort st eqK mm _ _ _ _ c) as [-> sk]. exists k, 0. split; [exact sk|split; [reflexivity|]].
    intros [|j] t' nj e; [lia|]. cbn [nth_error] in e. apply nth_error_In in e.
    destruct (filter is_sort ps') eqn:fe; [|discriminate f]. exact (parts_fixed _ _ _ _ a fe no _ e).
  - destruct (IH _ eq_refl f no) as (k & i & sk & ei & oth). exists k, (S i). split; [exact sk|split; [exact ei|]].
    intros [|j] t' nj e; cbn [nth_error] in e; [injection e as <-; exact (const_uses _ _ _ c)|]. apply (oth j); [lia|exact e].
Qed.
Lemma list_src q (E : Ctx K) S ps : list_parts st eqK mm q E S = Some ps -> list_ok false ps = true -> exists k, at_carrier q E S k.
Proof.
  unfold list_parts, list_args, list_ok. cbn [orb]. intros h o. apply andb_true_iff in o as [o no]. apply Nat.eqb_eq in o.
  destruct S as [|D A s|hd ix s]; try discriminate. destruct ix; try discriminate.
  destruct (Nat.leb 2 (sub_len s)) eqn:l; [|discriminate]. destruct (eqK hd _) eqn:e; [|discriminate]. cbn [andb] in h.
  apply eqK_sound in e as ->. apply Nat.leb_le in l.
  destruct (parts_one _ _ _ _ h o no) as (k & i & sk & ei & oth). exists k. split; [exact sk|right; right; left]. exists s, i. auto.
Qed.
Lemma one_true (f : Tm K -> bool) l : length (filter f l) = 1 ->
  exists i a, nth_error l i = Some a /\ f a = true /\ forall j b, j <> i -> nth_error l j = Some b -> f b = false.
Proof.
  induction l as [|a l IH]; [discriminate|]. cbn [filter]. destruct (f a) eqn:fa; cbn [length].
  - intros e. injection e as e. exists 0, a. split; [reflexivity|split; [exact fa|]]. intros [|j] b ji eb; [lia|]. cbn [nth_error] in eb.
    destruct (f b) eqn:fb; [|reflexivity]. exfalso. apply nth_error_In in eb. destruct (filter f l) eqn:fl; [|discriminate].
    assert (In b (filter f l)) by (apply filter_In; now split). rewrite fl in H. destruct H.
  - intros e. destruct (IH e) as (i & a' & e1 & f1 & h). exists (S i), a'. split; [exact e1|split; [exact f1|]].
    intros [|j] b ji eb; cbn [nth_error] in eb; [injection eb as <-; exact fa|]. apply (h j b); [lia|exact eb].
Qed.
Lemma ends_src q (E : Ctx K) S T : ends_ok st eqK mm false q E S T = true -> exists k, at_carrier q E S k.
Proof. unfold ends_ok. destruct (classify st eqK mm q E S) as [c|] eqn:e; [|discriminate].
  destruct (classify st eqK mm q E T) as [ct|]; [|destruct c; discriminate]. intros h.
  destruct c as [k| |].
  - destruct (classify_sort st eqK mm _ _ _ _ e) as [-> sk]. exists k. split; auto.
  - destruct ct; discriminate h.
  - assert (h' : prod_source st eqK q E S || ext_source st eqK q E S = true) by (destruct ct; exact h). clear h. apply orb_true_iff in h' as [h|h].
    2:{ unfold ext_source in h. destruct (ext_args st eqK S) as [[[[[N P] n] [k| |]] [d| |]]|] eqn:a; try discriminate.
      destruct (ext_args_sound st eqK eqK_sound _ _ _ _ _ _ a) as [dir ->]. rewrite !andb_true_iff, negb_true_iff, !orb_false_iff in h.
      destruct h as [[[[[[uN uP] un] sk] kd] qd] l]. apply Nat.ltb_lt in kd. apply Nat.leb_le in qd.
      exists k. split; [exact sk|right; left]. exists dir, N, P, n, d. repeat split; auto.
      destruct (lookup E d) as [[|[] [k'| |] P' [|g]|]|]; try discriminate. apply andb_true_iff in l as [ek eP].
      apply Nat.eqb_eq in ek as <-. apply (proj1 (proj2 (eqb_sound K eqK eqK_sound))) in eP as ->. reflexivity. }
    destruct (classify_open st eqK mm _ _ _ e) as [_ oh].
    destruct (open_head_elim st eqK mm eqK_sound _ _ _ oh) as (f & i & E' & s & -> & _ & _ & oa).
    cbn [prod_source] in h. rewrite !andb_true_iff in h. destruct h as [[[hs es] n1] fl]. apply eqK_sound in hs. rewrite hs.
    apply (proj1 (proj2 (proj2 (eqb_sound K eqK eqK_sound)))) in es as ->.
    apply Nat.eqb_eq in n1. destruct (one_true _ _ n1) as (i0 & a & ea & la & others). destruct a as [k| |]; try discriminate. cbn [carrier_leaf] in la.
    exists k. split; [exact la|right; right; right]. exists s, i0. split; [reflexivity|split; [exact ea|]].
    intros j t ji et. specialize (others j t ji et).
    rewrite forallb_forall in fl. specialize (fl t (nth_error_In _ _ et)). rewrite others in fl. cbn [orb] in fl. now apply negb_true_iff. Qed.
Lemma op_src q (E : Ctx K) S T : op_ends_ok st eqK mm false q E S T = true -> exists k, at_carrier q E S k.
Proof.
  unfold op_ends_ok. destruct (classify st eqK mm q E S) eqn:c; [apply ends_src|].
  destruct (list_parts st eqK mm q E S) as [ps|] eqn:lp; [|discriminate]. destruct (classify st eqK mm q E T); [|discriminate].
  rewrite andb_true_iff. intros [o _]. exact (list_src _ _ _ _ lp o).
Qed.
Lemma tower_base (A : Ty K) ds S T : tower A = Some (ds, S, T) -> base A = Some (S, T).
Proof.
  revert ds. induction A as [|B IH u v [|g]|B IH u v]; intros ds h; [discriminate| | |]; cbn [tower base] in *.
  - destruct B as [|B' u' v' gB|B' u' v']; [now injection h as _ -> ->| |]; destruct (tower _) as [[[ds' S'] T']|] eqn:t; try discriminate;
      injection h as _ <- <-; exact (IH ds' eq_refl).
  - (* a cell in another gap is no entry *) destruct B; discriminate h.
  - destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as _ <- <-. exact (IH ds' eq_refl).
Qed.
Lemma entry_source q (E : Ctx K) A : entry_ok st eqK mm false q E A = true -> from_carrier q E A.
Proof.
  unfold entry_ok, cshape_of. intros h. destruct A as [|B u v|B u v]; [now left| |]; right.
  all: destruct (tower _) as [[[ds S] T]|] eqn:t; [|discriminate h].
  all: assert (ok : exists k, at_carrier q E S k) by (destruct ds; [exact (op_src _ _ _ _ h)|destruct (upright _); [exact (op_src _ _ _ _ (proj2 (proj1 (andb_true_iff _ _) h)))|discriminate h]]).
  all: destruct ok as (k & ok'); eexists _, _, k; split; [exact (tower_base _ _ _ _ t)|exact ok'].
Qed.
Lemma sig_entries q (E : Ctx K) : signature st eqK mm false q E = true -> forall j A, q <= j -> lookup E j = Some A -> from_carrier q E A.
Proof. unfold signature. rewrite andb_true_iff, forallb_forall. intros [le h] j A qj l.
  assert (j < len E). { clear -l. induction E as [|E IH B]; [discriminate|]. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|]. specialize (IH l). lia. }
  specialize (h j ltac:(apply in_seq; lia)). rewrite l in h. now apply entry_source. Qed.
Lemma lookup_take n (E : Ctx K) j : j < n -> lookup (Brep.take n E) j = lookup E j.
Proof. induction E as [|E IH B]; [reflexivity|]. intros h. cbn [Brep.take]. destruct (Nat.leb_spec (len (extend E B)) n); [reflexivity|].
  rewrite IH by exact h. cbn in *. destruct (Nat.eqb_spec j (len E)); [lia|reflexivity]. Qed.
Lemma lookup_lt (E : Ctx K) j A : lookup E j = Some A -> j < len E.
Proof. induction E as [|E IH B]; [discriminate|]. cbn. destruct (Nat.eqb_spec j (len E)); [lia|]. intros l. specialize (IH l). lia. Qed.
Lemma len_app (G D : Ctx K) : len (app_ctx G D) = len G + len D.
Proof. induction D as [|D IH B]; cbn; lia. Qed.
Lemma lookup_app (G D : Ctx K) j : j < len G -> lookup (app_ctx G D) j = lookup G j.
Proof. induction D as [|D IH B]; [reflexivity|]. intros h. cbn [app_ctx lookup]. rewrite len_app.
  destruct (Nat.eqb_spec j (len G + len D)); [lia|]. now apply IH. Qed.
(* The rows of Core/Structures.v for a last structure: the index is a signature, with
   nothing after it, or with a type C, possibly over a frame, after it at (unit) and (unit-β). (nat) and (nat-β)
   have no last rows, and a base is only for a first signature. *)
Lemma sig_last q iy (E : Ctx K) : structure_sig st cell eqK mm false q iy = Some E -> iy = d_ctx E [] d_nil /\ signature st eqK mm false q E = true.
Proof. unfold structure_sig. intros T.
  repeat match type of T with match ?x with _ => _ end = _ => destruct x eqn:?; try discriminate T end; try discriminate.
  all: try (injection T as <-; auto). Qed.
Definition shown kd (rest : Data K) := rest = d_nil \/ ((kd = s_unit \/ kd = s_unit_beta) /\ exists C : Ty K, rest = d_ty C d_nil \/ exists G g, rest = d_ctx G [] (d_sub g (d_ty C d_nil))).
Lemma framed_shape q (E : Ctx K) rest C fr : unit_parts rest = (d_nil, C) -> framed q E C = Some fr ->
  exists C : Ty K, rest = d_ty C d_nil \/ exists G g, rest = d_ctx G [] (d_sub g (d_ty C d_nil)).
Proof. intros u f. assert (rest = C) as -> by (destruct rest; cbn in u; congruence).
  unfold framed in f. repeat match type of f with match ?x with _ => _ end = _ => destruct x; try discriminate f end; eauto. Qed.
Lemma st_last q i kd iy r : st_rows st cell eqK mm (mk_st kd false q i) iy = Some r ->
  exists E rest, iy = d_ctx E [] rest /\ signature st eqK mm false q E = true /\ shown kd rest.
Proof. unfold st_rows; cbn [s_kind s_first s_q s_i]. intros h.
  destruct kd.
  all: try (destruct (structure_sig st cell eqK mm false q iy) as [E|] eqn:T; [|discriminate h];
            destruct (sig_last _ _ _ T) as [-> s]; exists E, d_nil; repeat split; [exact s|now left]).
  all: try (destruct iy as [|G ls rest|A0 d0|a0 d0|s0 d0]; try discriminate h; destruct ls; try discriminate h;
            destruct (unit_parts rest) as [base C] eqn:u;
            destruct (structure_sig st cell eqK mm false q (d_ctx G [] base)) as [E|] eqn:T; [|discriminate h];
            destruct (sig_last _ _ _ T) as [[= <- ->] s];
            destruct (framed q G C) as [fr|] eqn:f; [|discriminate h];
            exists G, rest; repeat split; [exact s|right; split; [auto|exact (framed_shape _ _ _ _ _ u f)]]).
  all: destruct iy as [|G ls rest|A0 d0|a0 d0|s0 d0]; try discriminate h; destruct ls; try discriminate h;
       destruct (framed q G rest) as [[[[F g] prem] C]|]; [|discriminate h];
       cbv zeta in h; rewrite ?andb_false_r in h; discriminate h.
Qed.
(* Any row of a last structure: its index is a signature E followed by nothing or, at (unit)
   and (unit-β), by a type C, possibly over a frame, and every entry after q is a carrier or
   starts at a carrier. An index that displays data, d_ctx E₀ [] (d_ctx D [] rest), has no
   row: a last signature carries no data (`no_last_data`). *)
Theorem last_entries q i kd ix r : grpd_rows st cell eqK mm (mk_st kd false q i) ix = Some r ->
  exists E rest, ix = d_ctx E [] rest /\ shown kd rest /\ forall j A, q <= j -> lookup E j = Some A -> from_carrier q E A.
Proof.
  intros h.
  assert (plain : st_rows st cell eqK mm (mk_st kd false q i) ix = Some r ->
            exists E rest, ix = d_ctx E [] rest /\ shown kd rest /\ forall j A, q <= j -> lookup E j = Some A -> from_carrier q E A).
  { intros h'. destruct (st_last _ _ _ _ _ h') as (E & rest & -> & s & w). exists E, rest. split; [reflexivity|]. split; [exact w|]. now apply sig_entries. }
  unfold grpd_rows in h; cbv zeta in h; cbn [s_kind s_first s_q s_i] in h.
  destruct ix as [|G ls rest|A0 d0|a0 d0|s0 d0]; try (now apply plain).
  destruct ls as [|p ls]; [|now apply plain].
  destruct rest as [|D ls rest|A0 d0|a0 d0|s0 d0]; try (now apply plain).
  destruct ls as [|p ls]; [|now apply plain].
  destruct rest; try (now apply plain); rewrite no_last_data in h; discriminate h.
Qed.
(* So every operation of such a signature starts at a carrier, or at a carrier extended. The
   second context of an index can be a frame, whose entries are arbitrary. *)
Corollary last_operations q i kd ix r : grpd_rows st cell eqK mm (mk_st kd false q i) ix = Some r ->
  forall E rest, ix = d_ctx E [] rest ->
  forall j S T, q <= j -> lookup E j = Some (arr star S T) -> exists k, at_carrier q E S k.
Proof. intros h E rest' e0 j S T qj l.
  destruct (last_entries _ _ _ _ _ h) as (E' & rest & e1 & _ & H); rewrite e0 in e1.
  injection e1 as <- _. destruct (H _ _ qj l) as [?|(S' & T' & k & e & ok)]; [discriminate|injection e as <- <-; eauto]. Qed.
End LastEntries.

(* The same for the kernel's table *)
Section InKernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (q i : nat) (kd : st_kind).
Let last := @structure N (mk_st kd false q i).
Corollary kernel_last_entries ix r : kernel_rows eq_name last ix = Some r ->
  exists E rest, ix = d_ctx E [] rest /\ shown kd rest /\ forall j A, q <= j -> lookup E j = Some A -> from_carrier structure Kernel.multimap q E A.
Proof. exact (last_entries structure rule (same_head eq_name) (same_head_sound eq_name eq_sound) Kernel.multimap q i kd ix r). Qed.
Corollary kernel_last_operations ix r : kernel_rows eq_name last ix = Some r ->
  forall E rest, ix = d_ctx E [] rest ->
  forall j S T, q <= j -> lookup E j = Some (arr star S T) -> exists k, at_carrier structure Kernel.multimap q E S k.
Proof. exact (last_operations structure rule (same_head eq_name) (same_head_sound eq_name eq_sound) Kernel.multimap q i kd ix r). Qed.
End InKernel.
