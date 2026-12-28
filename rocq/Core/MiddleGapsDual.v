(* The premise of the kernel's duality at the second form (KernelDual.v,
   kernel_via_image) asks low gaps only at the cells that the contraction takes
   (ContractDualImages.v, via_low), not at every cell of Δ. An example from the
   review of PR 4001: Δ = X₀, X₁, Y, f, h : L(X₀, X₁) → Y, c : f →₂ h, x, y, p : x ≡ y,
   and (coh′) along p at x ≡ y with the point as pattern. c is in a middle gap, so Δ is
   not low (low_ctx), but p, the one cell contracted, is. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractStrict Core.ContractDual Core.Multimap Core.Maps Core.Kernel Core.ContractDualImages Core.ContractDualRow Core.KernelDual.
Import ListNotations.
Abbreviation K := (head nat).
Definition T : table K := kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b)).
Definition two (a b : Tm K) := sub_extend (sub_extend sub_empty a) b.
Definition Lst a b : Tm K := former (multimap (mm_list 0)) d_nil (two a b).
Definition cx (As : list (Ty K)) : Ctx K := fold_left (@extend K) As empty.
Definition mt : Ty K := arr star (Lst (var 0) (var 1)) (var 2).
Definition mid := [star; star; star; mt; mt; arrg mt (var 3) (var 4) 2].
Definition D := cx (mid ++ [star; star; eqv star (var 6) (var 7)]).
Definition Pt := cx [star]. Definition B0 : Ty K := eqv star (var 0) (var 0).
Definition G0 := cx (mid ++ [star]).
Definition ix : Data K := via_ix D [8] (eqv star (var 6) (var 7)) G0 Pt B0 (coh_ rule Pt B0 (ids 1)) (sub_extend sub_empty (var 6)).
(* the rows of both directions are found, with typed premises, and the pattern passes the strict test *)
Example rows_found : map (fun co => match term_rows K T (rule (via_name co)) ix with Some r => check_premises K T 20 (given r) | None => false end) [false; true] = [true; true].
Proof. vm_compute. reflexivity. Qed.
Example strict_pattern : wm_tm rule (same_name K T) true (via_pattern ix) = true.
Proof. vm_compute. reflexivity. Qed.
Example term_typed : checks K T 20 D (former (rule (via_name false)) ix (ids 9)) (eqv star (var 6) (var 7)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Δ is not low, and the premise holds *)
Example not_low : low_ctx D = false.
Proof. vm_compute. reflexivity. Qed.
Lemma low_here : via_low ix.
Proof.
  intros c B a b h e. cbn [marked existsb] in h. rewrite orb_false_r in h. apply Nat.eqb_eq in h. subst c.
  vm_compute in e. injection e as <- _ _. reflexivity.
Qed.
(* So kernel_via_image applies here, in both directions: every premise is discharged,
   the premises under D included (from the review of PR 4096) *)
Definition terms : K -> Data K -> Data K -> option (nat * Tm K) := fun k _ ix => match k with multimap (mm_list n) => Some (S (S n), former k ix (ids (S (S n)))) | _ => None end.
Lemma solid : forall k a b n t, terms k a b = Some (n, t) -> is_var t = false.
Proof. intros k a b n t. unfold terms. destruct k as [|m| | | | | | | |]; try discriminate. destruct m; try discriminate. now intros [= _ <-]. Qed.
Definition du := ContractDual.dual rule T kernel_name_of terms.
Definition rw co := match coh_rows rule (same_name K T) (via_name co) ix with Some r => r | None => {| premises := []; arity := empty; result := star |} end.
Lemma found_ co : coh_rows rule (same_name K T) (via_name co) ix = Some (rw co).
Proof.
  unfold rw. assert (e : match coh_rows rule (same_name K T) (via_name co) ix with Some _ => true | None => false end = true) by (destruct co; vm_compute; reflexivity).
  destruct (coh_rows _ _ _ _); [reflexivity|discriminate].
Qed.
Lemma pa co : check_premises K T 20 (given (rw co)) = true. Proof. destruct co; vm_compute; reflexivity. Qed.
Lemma pb co : check_premises K T 20 (map (map_premise du) (given (rw co))) = true. Proof. destruct co; vm_compute; reflexivity. Qed.
Definition at_example co := kernel_via_image Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b)) Nat.eqb_refl terms solid co ix (rw co) low_here (found_ co) strict_pattern
  (check_premises_sound K T 20 _ (pa co)) (check_premises_sound K T 20 _ (pb co)).
