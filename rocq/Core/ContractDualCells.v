(* The duality D on composites and units over the shape of a type, and on the
   data of an inverse. D turns p ; q into D q ; D p from dimension 1 on. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax DesArity Pasting PastingCheck Duality PasteDual GrayDual DualShapes.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.CellsNatural Core.DualCoh Core.Contract Core.ContractInduction Core.ContractInverse Core.ContractDual Core.ContractDualSide.
Import ListNotations.
Local Notation other := DualShapes.other.

Lemma sub_ext {K} (r s : Sub K) : sub_len r = sub_len s -> (forall i, i < sub_len r -> sub_lookup r i = sub_lookup s i) -> r = s.
Proof.
  revert s. induction r as [|r IH t]; intros [|s u]; cbn [sub_len]; try discriminate; [reflexivity|]. intros [= L] all. f_equal.
  - apply IH; [exact L|]. intros i lt. specialize (all i ltac:(lia)). cbn [sub_lookup] in all. rewrite <- L in all. destruct (Nat.eqb_spec i (sub_len r)); [lia|exact all].
  - specialize (all (sub_len r) ltac:(lia)). cbn [sub_lookup] in all. now rewrite <- L, !Nat.eqb_refl in all.
Qed.
Lemma even_twice m : Nat.even (m + m) = true. Proof. replace (m + m) with (2 * m) by lia. now rewrite Nat.even_mul. Qed.
Lemma other_even m : 0 < m -> other (m + m) = S (m + m).
Proof. intros pos. unfold DualShapes.other. rewrite even_twice. now destruct (Nat.ltb_spec (m + m) 2); [lia|]. Qed.
Lemma other_odd m : 0 < m -> other (S (m + m)) = m + m.
Proof. intros pos. unfold DualShapes.other. rewrite Nat.even_succ, <- Nat.negb_even, even_twice. now destruct (Nat.ltb_spec (S (m + m)) 2); [lia|]. Qed.
Lemma other_below m i : i < m + m -> other i < m + m.
Proof.
  intros lt. unfold DualShapes.other. destruct (Nat.ltb_spec i 2); [exact lt|]. destruct (Nat.even i) eqn:e; [|lia]. apply Nat.even_spec in e as [k ->]. lia.
Qed.

Ltac at_place j := decide_eqs; match goal with |- _ = nth ?k _ _ => replace k with j by lia end.

Section Cells.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Context (name_of : K -> option coh_name).
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)) (types_ : K -> Data K -> option (nat * Ty K)).
Hypothesis type_image : forall k ix n A, types_ k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
Local Notation dual := (dual cell T name_of terms types_).
Local Notation D_ty := (map_ty dual). Local Notation D_tm := (map_tm dual). Local Notation D_ctx := (map_ctx dual).
Local Notation D_sub := (map_sub dual). Local Notation D_data := (map_data dual).
Local Notation dim_D := (dim_D cell T name_of terms types_ type_image).

Lemma poles_len (A : Ty K) : all_arrows A = true -> len (poles A) = dim A + dim A. Proof. apply plain_sphere. Qed.
Lemma back_pos (A : Ty K) : back (dim A) = true -> 0 < dim A. Proof. destruct (dim A); [discriminate|lia]. Qed.
Lemma back_zero (A : Ty K) : back (dim A) = false -> dim A = 0. Proof. now destruct (dim A). Qed.
Lemma generic_back A r : all_arrows A = true -> (forall i, i < dim A + dim A -> sub_lookup r i = var (other i)) -> subst_ty (D_ty (generic A)) r = generic A.
Proof.
  induction A as [|B IH t u|B IH t u|]; cbn [all_arrows]; try discriminate; intros all at_; [reflexivity|]. destruct (sphere_arr B t u) as [_ [-> _]]. cbn [dim] in at_.
  rewrite step_arr, !D_var, generic_dim, (poles_len B all). specialize (IH all ltac:(intros i lt; apply at_; lia)).
  destruct (back (dim B)) eqn:e; cbn [subst_ty subst_tm]; rewrite IH, !at_ by lia.
  - apply back_pos in e. now rewrite other_even, other_odd.
  - apply back_zero in e. rewrite e. reflexivity.
Qed.
Lemma boundary_back A i : all_arrows A = true -> i < dim A + dim A -> sub_lookup (boundary (D_ty A)) i = sub_lookup (D_sub (boundary A)) (other i).
Proof.
  induction A as [|B IH t u|B IH t u|]; cbn [all_arrows dim]; try discriminate; intros all lt; [lia|]. destruct (sphere_arr B t u) as [_ [_ ->]]. rewrite !step_snoc, step_arr.
  pose proof (poles_len B all) as L. assert (LB : sub_len (D_sub (boundary B)) = dim B + dim B) by (now rewrite map_sub_len, boundary_len).
  assert (all' : all_arrows (D_ty B) = true) by (now apply (proper_dual cell T name_of terms types_ B)).
  assert (LB' : sub_len (boundary (D_ty B)) = dim B + dim B) by (now rewrite boundary_len, (poles_len _ all'), dim_D).
  assert (at_ : forall (r : Sub K) x y m, sub_len r = m -> sub_lookup (sub_extend (sub_extend r x) y) m = x /\ sub_lookup (sub_extend (sub_extend r x) y) (S m) = y).
  { intros r x y m <-. cbn [sub_lookup sub_len]. rewrite !Nat.eqb_refl. split; [|reflexivity]. destruct (Nat.eqb_spec (sub_len r) (S (sub_len r))); [lia|reflexivity]. }
  destruct (Nat.lt_ge_cases i (dim B + dim B)) as [low|high].
  - assert (low' := other_below _ _ low).
    rewrite !(sub_before _ _ (other i)) by (cbn [sub_len]; lia). rewrite <- (IH all low).
    destruct (back (dim B)); match goal with |- context [boundary (arr ?C ?x ?y)] => destruct (sphere_arr C x y) as [_ [_ ->]] end; now rewrite !sub_before by (cbn [sub_len]; lia).
  - destruct (at_ _ (D_tm t) (D_tm u) _ LB) as [r1 r2]. destruct (back (dim B)) eqn:e; match goal with |- context [boundary (arr ?C ?x ?y)] => destruct (sphere_arr C x y) as [_ [_ ->]]; destruct (at_ _ x y _ LB') as [q1 q2] end.
    + apply back_pos in e. assert (c : i = dim B + dim B \/ i = S (dim B + dim B)) by lia. destruct c as [-> | ->]; [now rewrite other_even, q1, r2|now rewrite other_odd, q2, r1].
    + apply back_zero in e. rewrite e in *. cbn [plus] in *. assert (c : i = 0 \/ i = 1) by lia. destruct c as [-> | ->]; [change (other 0) with 0|change (other 1) with 1]; congruence.
Qed.
Lemma coh_type D A s : deep_ty A = true -> D_tm (coh D A s) = coh (dual_ctx D) (subst_ty (D_ty A) (turned D)) (reorder (pcq (plain_ctx D)) (D_sub s)).
Proof.
  intros dA. change (D_tm (coh D A s)) with (coh_dual D A (D_sub s)). unfold coh_dual. unfold PasteDual.pct. rewrite up_subst, turned_up. change (D_ty A) with (map_ty (dual_map (dual_image cell T name_of terms) types_) A).
  now rewrite (proj1 (dual_deep (dual_image cell T name_of terms) types_) A dA).
Qed.

Lemma disk_up (A : Ty K) : all_arrows A = true -> extend (poles A) (generic A) = up_ctx (DesArity.disk (dim A)).
Proof. intros a. rewrite <- (proj1 (plain_sphere A a)). symmetry. apply up_plain. destruct (deep_sphere A a) as [b c]. cbn [deep_ctx]. now rewrite b, c. Qed.
Lemma same_sphere A B : all_arrows A = true -> all_arrows B = true -> dim A = dim B -> poles A = @poles K B /\ generic A = @generic K B.
Proof. intros a b e. pose proof (disk_up A a) as h. rewrite e, <- (disk_up B b) in h. now injection h. Qed.
Lemma dual_same A : all_arrows A = true -> all_arrows (D_ty A) = true /\ poles (D_ty A) = poles A /\ generic (D_ty A) = generic A.
Proof. intros a. pose proof (proj1 (proper_dual cell T name_of terms types_ A) a) as b. split; [exact b|]. apply same_sphere; auto. apply dim_D. Qed.
Lemma disk_pasting (A : Ty K) : all_arrows A = true -> inhabited (Pasting.pasting (plain_ctx (extend (poles A) (generic A)))).
Proof. intros a. rewrite (proj1 (plain_sphere A a)). constructor. apply DesArity.disk_pasting. Qed.
Theorem dual_unit A x : all_arrows A = true -> D_tm (unit_ A x) = unit_ (D_ty A) (D_tm x).
Proof.
  intros a. destruct (dual_same A a) as [a' [eP eG]]. pose proof (poles_len A a) as L. destruct (deep_sphere A a) as [dP dH]. destruct (plain_sphere A a) as [pd _].
  set (n := len (poles A)) in *. unfold unit_. fold n. rewrite coh_type by (cbn [deep_ty deep_tm]; now rewrite dH). rewrite eP, eG. fold n.
  assert (names_ : forall i, i <= dim A + dim A -> sub_lookup (turned (extend (poles A) (generic A))) i = var (if Nat.ltb i (dim A + dim A) then other i else i)).
  { intros i le. rewrite (turned_names _ (disk_pasting A a)), pd, DualShapes.dual_disk. now rewrite DualShapes.disk_entries. }
  f_equal.
  - unfold dual_ctx. rewrite pd, DualShapes.dual_disk, <- pd. apply up_plain. cbn [deep_ctx]. now rewrite dP, dH.
  - rewrite step_arr, !D_var, generic_dim. assert (top_ : sub_lookup (turned (extend (poles A) (generic A))) n = var n) by (rewrite names_, L, Nat.ltb_irrefl by lia; reflexivity).
    destruct (back (dim A)); cbn [subst_ty subst_tm]; rewrite top_, generic_back; auto; intros i lt; rewrite names_ by lia; now rewrite (proj2 (Nat.ltb_lt _ _) lt).
  - rewrite pd, step_snoc. assert (lb : sub_len (D_sub (boundary A)) = n) by (rewrite map_sub_len; apply boundary_len). assert (lb' : sub_len (boundary (D_ty A)) = n) by (rewrite boundary_len; now rewrite eP).
    apply sub_ext; [rewrite reorder_len; cbn [sub_len]; congruence|]. rewrite reorder_len. cbn [sub_len]. rewrite lb. intros i lt.
    rewrite reorder_at; cbn [sub_len]; rewrite ?lb; [|lia|rewrite DualShapes.disk_entries by lia; destruct (Nat.ltb_spec i (dim A + dim A)) as [h|h]; [pose proof (other_below _ _ h); lia|lia]].
    rewrite DualShapes.disk_entries by lia. destruct (Nat.ltb_spec i (dim A + dim A)) as [h|h].
    + pose proof (other_below _ _ h). rewrite !sub_before by lia. symmetry. now apply boundary_back.
    + assert (i = n) by lia. subst i. now rewrite !sub_last.
Qed.

Lemma plain_then (A : Ty K) : all_arrows A = true -> plain_ctx (then_ctx A) = DesArity.composition_context (dim A).
Proof.
  intros all. destruct (plain_sphere A all) as [e [f l]]. unfold then_ctx. rewrite l. cbn [plain_ctx] in *.
  unfold DesArity.composition_context. cbn [DesArity.disk DesArity.disk_ty plain_ty plain_tm]. rewrite e, f. now replace (dim A + dim A + 3) with (3 + (dim A + dim A)) by lia.
Qed.
Lemma deep_then (A : Ty K) : all_arrows A = true -> deep_ctx (then_ctx A) = true.
Proof. intros a. destruct (deep_sphere A a) as [b c]. unfold then_ctx. cbn [deep_ctx deep_ty deep_tm]. now rewrite b, c. Qed.
Lemma then_pasting (A : Ty K) : all_arrows A = true -> inhabited (Pasting.pasting (plain_ctx (then_ctx A))).
Proof. intros a. rewrite (plain_then A a). constructor. apply DesArity.composition_pasting. Qed.
(* The entries of the arity of a composite, in the order of its dual *)
Definition swap (m i : nat) : nat := if Nat.ltb i (m + m) then other i else if back m then nth (i - (m + m)) [m + m + 3; m + m + 1; m + m + 4; m + m; m + m + 2] 0 else i.
Lemma swap_entries m i : i < m + m + 5 -> pcq (DesArity.composition_context (K := Empty_set) m) i = swap m i.
Proof.
  intros lt. unfold swap. destruct (Nat.ltb_spec i (m + m)) as [low|high]; [now apply DualShapes.composition_low|]. destruct m as [|m]; [now apply DualShapes.composition_objects|].
  cbn [back Nat.eqb negb]. replace i with (S m + S m + (i - (S m + S m))) at 1 by lia. apply DualShapes.composition_high; lia.
Qed.
Theorem dual_then A x y z p q : all_arrows A = true -> D_tm (then_ A x y z p q) = if back (dim A) then then_ (D_ty A) (D_tm z) (D_tm y) (D_tm x) (D_tm q) (D_tm p) else then_ (D_ty A) (D_tm x) (D_tm y) (D_tm z) (D_tm p) (D_tm q).
Proof.
  intros a. destruct (dual_same A a) as [a' [eP eG]]. pose proof (poles_len A a) as L. destruct (deep_sphere A a) as [dP dH]. pose proof (plain_then A a) as pd.
  assert (cx : then_ctx (D_ty A) = then_ctx A) by (unfold then_ctx; now rewrite eP, eG).
  set (n := len (poles A)) in *. unfold then_ at 1. fold n. rewrite coh_type by (cbn [deep_ty deep_tm]; now rewrite dH).
  assert (names_ : forall i, i < n + 5 -> sub_lookup (turned (then_ctx A)) i = var (swap (dim A) i)).
  { intros i le. rewrite (turned_names _ (then_pasting A a)), pd, DualShapes.dual_composition. now rewrite swap_entries by lia. }
  assert (ctx_ : dual_ctx (then_ctx A) = then_ctx A) by (unfold dual_ctx; rewrite pd, DualShapes.dual_composition, <- pd; now apply up_plain, deep_then).
  assert (type_ : subst_ty (D_ty (arr (generic A) (var n) (var (n + 3)))) (turned (then_ctx A)) = arr (generic A) (var n) (var (n + 3))).
  { assert (low : subst_ty (D_ty (generic A)) (turned (then_ctx A)) = generic A).
    { apply generic_back; [exact a|]. intros i lt. rewrite names_ by lia. unfold swap. now rewrite (proj2 (Nat.ltb_lt _ _) lt). }
    rewrite step_arr, !D_var, generic_dim. destruct (back (dim A)) eqn:e; cbn [subst_ty subst_tm]; rewrite low, !names_ by lia; unfold swap; rewrite e, L.
    - rewrite !(proj2 (Nat.ltb_ge _ _)) by lia. replace (dim A + dim A + 3 - (dim A + dim A)) with 3 by lia. replace (dim A + dim A - (dim A + dim A)) with 0 by lia. reflexivity.
    - now rewrite !(proj2 (Nat.ltb_ge _ _)) by lia. }
  assert (lb : sub_len (D_sub (boundary A)) = n) by (rewrite map_sub_len; apply boundary_len). assert (lb' : sub_len (boundary (D_ty A)) = n) by (rewrite boundary_len; now rewrite eP).
  assert (five : forall (r : Sub K) a1 a2 a3 a4 a5 i, sub_len r = n -> i < n + 5 -> sub_lookup (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend r a1) a2) a3) a4) a5) i =
    if Nat.ltb i n then sub_lookup r i else nth (i - n) [a1; a2; a3; a4; a5] (var 0)).
  { intros r a1 a2 a3 a4 a5 i lr lt. cbn [sub_lookup sub_len]. rewrite lr. destruct (Nat.ltb_spec i n) as [low|high].
    - decide_eqs. reflexivity.
    - assert (c : i = n \/ i = n + 1 \/ i = n + 2 \/ i = n + 3 \/ i = n + 4) by lia.
      destruct c as [-> |[-> |[-> |[-> | ->]]]]; [at_place 0|at_place 1|at_place 2|at_place 3|at_place 4]; reflexivity. }
  assert (range : forall i, i < n + 5 -> swap (dim A) i < n + 5).
  { intros i lt. unfold swap. destruct (Nat.ltb_spec i (dim A + dim A)) as [h|h]; [pose proof (other_below _ _ h); lia|]. destruct (back (dim A)); [|exact lt].
    assert (c : i - (dim A + dim A) < 5) by lia. destruct (i - (dim A + dim A)) as [|[|[|[|[|]]]]]; cbn [nth]; lia. }
  assert (moved : reorder (pcq (plain_ctx (then_ctx A))) (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (D_sub (boundary A)) (D_tm x)) (D_tm y)) (D_tm p)) (D_tm z)) (D_tm q)) =
    if back (dim A) then sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary (D_ty A)) (D_tm z)) (D_tm y)) (D_tm q)) (D_tm x)) (D_tm p)
    else sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary (D_ty A)) (D_tm x)) (D_tm y)) (D_tm p)) (D_tm z)) (D_tm q)).
  { rewrite pd. apply sub_ext; [rewrite reorder_len; destruct (back (dim A)); cbn [sub_len]; congruence|]. rewrite reorder_len. cbn [sub_len]. rewrite lb. intros i lt.
    pose proof (range i ltac:(lia)) as r. rewrite reorder_at; cbn [sub_len]; rewrite ?lb, ?swap_entries by lia; try lia. rewrite five by (assumption || lia).
    transitivity (if Nat.ltb i n then sub_lookup (boundary (D_ty A)) i else nth (i - n) (if back (dim A) then [D_tm z; D_tm y; D_tm q; D_tm x; D_tm p] else [D_tm x; D_tm y; D_tm p; D_tm z; D_tm q]) (var 0)).
    - unfold swap. rewrite <- L. destruct (Nat.ltb_spec i n) as [h|h].
      + pose proof (other_below (dim A) i ltac:(lia)). rewrite (proj2 (Nat.ltb_lt _ _)) by lia. symmetry. apply boundary_back; [exact a|lia].
      + destruct (back (dim A)); [|now rewrite (proj2 (Nat.ltb_ge _ _) h)]. assert (c : i - n < 5) by lia.
        destruct (i - n) as [|[|[|[|[|]]]]]; cbn [nth]; [..|lia]; rewrite (proj2 (Nat.ltb_ge _ _)) by lia;
          [replace (n + 3 - n) with 3 by lia|replace (n + 1 - n) with 1 by lia|replace (n + 4 - n) with 4 by lia|replace (n - n) with 0 by lia|replace (n + 2 - n) with 2 by lia]; reflexivity.
    - destruct (back (dim A)); now rewrite five by (assumption || lia). }
  rewrite !step_snoc, moved, ctx_, type_. unfold then_. rewrite cx, eP, eG. fold n. now destruct (back (dim A)).
Qed.
End Cells.
