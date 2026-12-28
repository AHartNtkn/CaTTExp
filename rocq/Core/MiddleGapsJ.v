(* refl and J at gap 2 of a binary map, in the kernel, under the middle-gap reading
   (Core/MiddleGaps.v): X₀, X₁, Y : ⋆, f, h : L(X₀, X₁) → Y, p, q : f →₂ h and
   e : p ≡ q. These are checks by computation at one context. The theorems for
   every dimension (refl_good at a middle gap) are open (S127 (i)). *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.Kernel Core.InductionEvery Core.ContractInduction.
Import ListNotations.
Abbreviation K := (head nat).
Abbreviation T := (kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))).
Definition cx (As : list (Ty K)) : Ctx K := fold_left (@extend K) As empty.
Definition H : Ty K := mm_hom (@multimap nat) [0; 1] 2.
Definition B g : Ty K := arrg H (var 3) (var 4) g.
Definition P g := cx (repeat star 3 ++ [H; H; B g]).
Definition G g := cx (repeat star 3 ++ [H; H; B g; B g; eqv (B g) (var 5) (var 6)]).
Definition ck G t A := checks K T 30 G t A.
Lemma refl_gaps : map (fun g => ck (P g) (refl_ (@rule nat) (B g) (var 5)) (eqv (B g) (var 5) (var 5))) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* J with the constant motive B, and with the motive p ≡ q *)
Lemma J_const : map (fun g => ck (G g) (J (@rule nat) (P g) (B g) (var 5) (B g) (ids 6) (var 5) (var 6) (var 7)) (B g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
Lemma J_path : map (fun g => ck (G g) (J (@rule nat) (P g) (B g) (var 5) (eqv (B g) (var 5) (var 6)) (ids 6) (refl_ (@rule nat) (B g) (var 5)) (var 6) (var 7))
  (eqv (B g) (var 5) (var 6))) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.

(* |c| and composites in a gap g. The named terms of Cells.v and Contract.v put
   their cells in the last gap (then_, unit_, arrow_of). Their forms at gap g, with
   the sphere read at g (Cells.v, sphere_at), are accepted at gaps 0, 1 and 2. *)
Definition midg (g : nat) := match g with S (S _) => true | _ => false end.
Definition arrow_at (g : nat) (B : Ty K) (a b c : Tm K) : Tm K := let '(P, G0, s) := sphere_at (midg g) B in let n := len P in
  coh_ (@rule nat) (extend (extend (extend P G0) G0) (eqv G0 (var n) (var (S n)))) (arrg G0 (var n) (var (S n)) g) (sub_extend (sub_extend (sub_extend s a) b) c).
Definition then_at (g : nat) (A : Ty K) (x y z p q : Tm K) : Tm K := let '(P, G0, s) := sphere_at (midg g) A in let n := len P in
  coh_ (@rule nat) (extend (extend (extend (extend (extend P G0) G0) (arrg G0 (var n) (var (S n)) g)) G0) (arrg G0 (var (S n)) (var (n + 3)) g))
    (arrg G0 (var n) (var (n + 3)) g) (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend s x) y) p) z) q).
Definition unit_at (g : nat) (A : Ty K) (x : Tm K) : Tm K := let '(P, G0, s) := sphere_at (midg g) A in let n := len P in
  coh_ (@rule nat) (extend P G0) (arrg G0 (var n) (var n) g) (sub_extend s x).
(* |e| : p → q in gap g, for e : p ≡ q *)
Lemma arrow_gaps : map (fun g => ck (G g) (arrow_at g (B g) (var 5) (var 6) (var 7)) (arrg (B g) (var 5) (var 6) g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* f, h, k : L(X₀, X₁) → Y and a : f →_g h, b : h →_g k: the composite and the unit of f *)
Definition G3 g := cx (repeat star 3 ++ [H; H; H; arrg H (var 3) (var 4) g; arrg H (var 4) (var 5) g]).
Lemma then_gaps : map (fun g => ck (G3 g) (then_at g H (var 3) (var 4) (var 5) (var 6) (var 7)) (arrg H (var 3) (var 5) g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
Lemma unit_gaps : map (fun g => ck (G3 g) (unit_at g H (var 3)) (arrg H (var 3) (var 3) g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* With the sphere read as at the last gap, the composite at gap 2 is refused: its
   context would hold X → Y →₂ …, and X → Y has no gap 2 *)
Lemma then_last_reading : ck (G3 2) (let n := len (poles H) in coh_ (@rule nat) (extend (extend (extend (extend (extend (poles H) (generic H)) (generic H))
  (arrg (generic H) (var n) (var (S n)) 2)) (generic H)) (arrg (generic H) (var (S n)) (var (n + 3)) 2)) (arrg (generic H) (var n) (var (n + 3)) 2)
  (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary H) (var 3)) (var 4)) (var 6)) (var 5)) (var 7))) (arrg H (var 3) (var 5) 2) = false.
Proof. vm_compute. reflexivity. Qed.
(* Composites of cells over a cell in gap 2 *)
Definition G4 g := cx (repeat star 3 ++ [H; H; B g; B g; B g; arrg (B g) (var 5) (var 6) g; arrg (B g) (var 6) (var 7) g]).
Lemma then_above : map (fun g => ck (G4 g) (then_at g (B g) (var 5) (var 6) (var 7) (var 8) (var 9)) (arrg (B g) (var 5) (var 7) g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* |e| between maps, for e : f ≡ h, and the unit above a cell in gap g *)
Definition G5 := cx (repeat star 3 ++ [H; H; eqv H (var 3) (var 4)]).
Lemma arrow_maps : map (fun g => ck G5 (arrow_at g H (var 3) (var 4) (var 5)) (arrg H (var 3) (var 4) g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
Lemma unit_above : map (fun g => ck (G g) (unit_at g (B g) (var 5)) (arrg (B g) (var 5) (var 5) g)) [0; 1; 2] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.

(* refl at towers of cells in a middle gap g of a map with n inputs, k cells high
   (a cell of dimension k + 1): T₀ = (X₁, …, X_n ▸ Y), T_{j+1} the cells in gap g
   between the last two cells of type T_j *)
Fixpoint tw (n g k : nat) : list (Ty K) * Ty K := match k with
  | 0 => ([], mm_hom (@multimap nat) (seq 0 n) n)
  | S k => let '(l, A) := tw n g k in let b := S n + length l in (l ++ [A; A], arrg A (var b) (var (S b)) g) end.
Definition tower_at n g k := let '(l, A) := tw n g k in (cx (repeat star (S n) ++ l ++ [A]), A).
Definition refl_tower n g k := let '(D, A) := tower_at n g k in ck D (refl_ (@rule nat) A (var (len D - 1))) (eqv A (var (len D - 1)) (var (len D - 1))).
Lemma refl_towers : map (fun '(n, g, k) => refl_tower n g k)
  [(2, 2, 1); (2, 2, 2); (2, 2, 3); (3, 2, 1); (3, 3, 1); (3, 2, 2); (3, 3, 2); (3, 3, 3); (4, 4, 2); (4, 4, 3)] = repeat true 10.
Proof. vm_compute. reflexivity. Qed.
(* In high dimension: before 2026-12-28 the planar reading had a fixed fuel of 60
   (PlanarTree.v, [wsize_ty]), and refl was refused here from k = 59 on *)
Lemma refl_high : refl_tower 2 2 60 = true. Proof. vm_compute. reflexivity. Qed.
