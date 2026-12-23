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
