(* The premise of the kernel's duality at contraction (KernelDual.v, kernel_con_image)
   asks low gaps only at the cell that is contracted (ContractDualImages.v, con_low), not at
   every cell of Δ. An example after one from the review of PR 4001: Δ = X₀, X₁, Y,
   f, h : L(X₀, X₁) → Y, c : f →₂ h, x, y, p : x ≡ y, and (con) along p at x ≡ y. c is in a
   middle gap, so Δ is not low (low_ctx), but p, the one cell contracted, is. *)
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
Definition ix : Data K := con_ix K D (eqv star (var 6) (var 7)).
(* the rows of both directions are found, with typed premises *)
Example rows_found : map (fun co => match term_rows K T (rule (con_name co)) ix with Some r => check_premises K T 20 (given r) | None => false end) [false; true] = [true; true].
Proof. vm_compute. reflexivity. Qed.
(* Δ is not low, and the premise holds *)
Example not_low : low_ctx D = false.
Proof. vm_compute. reflexivity. Qed.
Lemma low_here : con_low ix.
Proof. vm_compute. reflexivity. Qed.
(* So kernel_con_image applies here, in both directions: every premise is discharged,
   the premises under D and refl at the value included (from the review of PR 4096) *)
Definition terms : K -> Data K -> Data K -> option (nat * Tm K) := fun k _ ix => match k with multimap (mm_list n) => Some (S (S n), former k ix (ids (S (S n)))) | _ => None end.
Lemma solid : forall k a b n t, terms k a b = Some (n, t) -> is_var t = false.
Proof. intros k a b n t. unfold terms. destruct k as [|m| | | | | | | |]; try discriminate. destruct m; try discriminate. now intros [= _ <-]. Qed.
Definition du := ContractDual.dual rule T kernel_name_of terms.
Definition rw co := match coh_rows rule (same_name K T) (con_name co) ix with Some r => r | None => {| premises := []; arity := empty; result := star |} end.
Lemma found_ co : coh_rows rule (same_name K T) (con_name co) ix = Some (rw co).
Proof.
  unfold rw. assert (e : match coh_rows rule (same_name K T) (con_name co) ix with Some _ => true | None => false end = true) by (destruct co; vm_compute; reflexivity).
  destruct (coh_rows _ _ _ _); [reflexivity|discriminate].
Qed.
Lemma pa co : check_premises K T 20 (given (rw co)) = true. Proof. destruct co; vm_compute; reflexivity. Qed.
Lemma pb co : check_premises K T 20 (map (map_premise du) (given (rw co))) = true. Proof. destruct co; vm_compute; reflexivity. Qed.
Definition ends co := match map_ty du (result (rw co)) with eqv A _ a => Some (A, a) | _ => None end.
Lemma refl_checked : match ends true with Some (A, a) => checks K T 20 (map_ctx du (arity (rw true))) (refl_ rule A a) (eqv A a a) | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Lemma refl_here co : co = true -> forall A p a, map_ty du (result (rw co)) = eqv A p a -> ok_tm K T (map_ctx du (arity (rw co))) a A -> ok_tm K T (map_ctx du (arity (rw co))) (refl_ rule A a) (eqv A a a).
Proof.
  intros -> A p a e _. pose proof refl_checked as ok. unfold ends in ok. rewrite e in ok. exact (snd (checks_sound _ _ _ _ _ _ ok)).
Qed.
Definition at_example co := kernel_con_image Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b)) Nat.eqb_refl terms solid co ix (rw co) low_here (found_ co)
  (check_premises_sound K T 20 _ (pa co)) (check_premises_sound K T 20 _ (pb co)) (refl_here co).
