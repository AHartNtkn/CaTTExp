(* Cells in a middle gap, in the kernel (S127 (i), Cells.v, sphere_at).

   A cell c : f →_g h between maps f, h : L(X₁, …, X_m) → Y in a gap that has inputs
   on both sides gets a generic type that keeps the list former, over the m + 1
   objects X₁, …, X_m, Y (Cells.v, sphere_at with mid = true). It is typed when each
   former with two inputs or more takes m objects and has its own number of inputs
   (CellsTyped.v, wide_lists): the kernel's list formers do ([kernel_wide]). Then
   every typed type has a typed generic type, whatever its gaps
   ([kernel_sphere_ok]); the theorems at low gaps (CellsTyped.v, sphere_ok) are the
   special case where no source is read as a list. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Multimap Core.Kernel.
Import ListNotations.

Lemma stars_fold {K : Type} n : @Multimap.stars K n = fold_left extend (repeat star n) empty.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite fold_stars_S. cbn [Multimap.stars]. now rewrite IH. Qed.

Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b).
Local Notation K := (head N). Local Notation T := (kernel eq_name eq_sound).

Theorem kernel_wide : wide_lists T.
Proof.
  split.
  - intros k ix r l found w. cbn [width kernel mm_width] in w.
    destruct ix; [|destruct k; lia..]. destruct k as [c|m|b|d|b|p|b|f|i0|n0]; cbn [as_multimap] in w; try lia.
    destruct m as [n| |]; try lia.
    cbn [term_rows kernel kernel_rows mm_rows] in found. injection found as <-. cbn [arity].
    change (@Multimap.stars K (S (S n)) = fold_left extend (repeat star (len (@Multimap.stars K (S (S n))))) empty). now rewrite Multimap.stars_len, stars_fold.
  - intros k ix l _. apply le_n.
Qed.
Theorem kernel_sphere_ok G A : ok_ty K T G A ->
  (ok_ctx K T (poles A) * ok_ty K T (poles A) (generic A) * ok_sub K T G (boundary A) (poles A) * (subst_ty (generic A) (boundary A) = A))%type.
Proof. apply sphere_ok_wide, kernel_wide. Qed.
End Kernel.

(* X₀, X₁, Y : ⋆, f, h : L(X₀, X₁) → Y and c : f →₂ h, in the gap between the two inputs *)
Module Example.
Abbreviation K := (head nat).
Abbreviation T := (kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))).
Definition two (a b : Tm K) : Sub K := sub_extend (sub_extend sub_empty a) b.
Definition Lst (a b : Tm K) : Tm K := former (multimap (mm_list 0)) d_nil (two a b).
Definition map_ty : Ty K := arr star (Lst (var 0) (var 1)) (var 2).
Definition G : Ctx K := extend (extend (extend (extend (extend empty star) star) star) map_ty) map_ty.
Definition A : Ty K := arrg map_ty (var 3) (var 4) 2.
Lemma A_ok : ok_ty K T G A.
Proof.
  assert (h : checks K T 10 (extend G A) (var 5) A = true) by (vm_compute; reflexivity).
  destruct (checks_sound K T 10 _ _ _ h) as [w _]. inversion w. assumption.
Qed.
(* The generic type keeps the list former at the variables X₀, X₁ *)
Lemma A_generic : generic A = arrg (arr star (Lst (var 0) (var 1)) (var 2)) (var 3) (var 4) 2 /\ poles A = G /\ boundary A = ids 5.
Proof. vm_compute. repeat split. Qed.
Lemma A_parts : (ok_ctx K T (poles A) * ok_ty K T (poles A) (generic A) * ok_sub K T G (boundary A) (poles A))%type.
Proof. destruct (kernel_sphere_ok Nat.eqb _ G A A_ok) as [[[a b] c] _]. exact (a, b, c). Qed.
(* The reading of every gap as the first or the last replaces the source by a
   variable X, and X → Y has no gap 2: that generic type has no derivation *)
Definition old_generic : Ty K := arrg (arr star (var 0) (var 1)) (var 2) (var 3) 2.
Definition old_poles : Ctx K := extend (extend (extend (extend empty star) star) (arr star (var 0) (var 1))) (arr star (var 0) (var 1)).
Lemma old_untyped : ok_ty K T old_poles old_generic -> False.
Proof. intros d. inversion d. match goal with h : gap_ok _ _ _ = true |- _ => vm_compute in h; discriminate h end. Qed.
End Example.
