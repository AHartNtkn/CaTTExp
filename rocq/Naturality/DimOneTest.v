From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import TypingWith CheckWith GraySupport CattSide Pure Naturality.Glue Naturality.Cylinder Naturality.DimOne.
Import ListNotations.
Definition K := Empty_set.
Definition eqk := fun (_ _ : K) => false.
Fixpoint all_sels (n : nat) : list Sel :=
  match n with 0 => [[]] | S m => flat_map (fun Y => [Y ++ [false]; Y ++ [true]]) (all_sels m) end.
(* up-closed on a chain: a selected vertex has its edges selected *)
Definition upc (m : nat) (Y : Sel) : bool :=
  forallb (fun i => (negb (sel_at Y (vtx i)) || (Nat.eqb i 0 || sel_at Y (2 * i))) &&
                    (negb (sel_at Y (vtx i)) || (Nat.eqb i m || sel_at Y (2 * S i))))
          (seq 0 (S m)) && existsb (fun b => b) Y.
Definition sels m := filter (upc m) (all_sels (2 * m + 1)).
Definition check side (m : nat) (Y : Sel) : bool :=
  let Q := chain (K:=K) m in let B := arr star (var 0) (var (vtx m)) in
  let D := cyl_ctx k1 Q Y in
  match infer pure side D (k1 Q B Y) with
  | Some T => eqb_ty K eqk T (cyl_ty k1 (gen Y) (coh_id Q B) B)
  | None => false
  end.
Definition report side m := (length (sels m), length (filter (check side m) (sels m))).
(* K₁ on every chain of length ≤ 3 (CaTT) and ≤ 2 (Gray), every up-closed nonempty selection:
   accepted by the checker, with type exactly cyl_ty. *)
Example k1_catt : (report catt_side 0, report catt_side 1, report catt_side 2, report catt_side 3)
  = ((1, 1), (4, 4), (12, 12), (33, 33)).
Proof. vm_compute. reflexivity. Qed.
Example k1_gray : (report gray_side 0, report gray_side 1, report gray_side 2) = ((1, 1), (4, 4), (12, 12)).
Proof. vm_compute. reflexivity. Qed.
(* Control: the reversed type never matches. *)
Definition rev side (m : nat) (Y : Sel) : bool :=
  let Q := chain (K:=K) m in let B := arr star (var 0) (var (vtx m)) in
  let D := cyl_ctx k1 Q Y in
  match infer pure side D (k1 Q B Y), cyl_ty k1 (gen Y) (coh_id Q B) B with
  | Some T, arr A a b => eqb_ty K eqk T (arr A b a)
  | _, _ => false
  end.
Example k1_not_reversed : length (filter (rev catt_side 2) (sels 2)) = 0.
Proof. vm_compute. reflexivity. Qed.
(* Cylinders of terms of dimension 1 in a chain context Γ = chain 3, along gen Y. An untouched
   term has no cylinder (it is omitted from the ends), so it counts as passing. *)
Definition e i : Tm K := var (2 * i).
Definition ety i : Ty K := arr star (var (vtx (i - 1))) (var (vtx i)).
Definition c12 := comp 0 (e 1) (ety 1) (e 2) (ety 2).
Definition c12t := comp_type 0 (e 1) (ety 1) (e 2) (ety 2).
Definition c123 := comp 0 c12 c12t (e 3) (ety 3).
Definition c123t := comp_type 0 c12 c12t (e 3) (ety 3).
Definition c23 := comp 0 (e 2) (ety 2) (e 3) (ety 3).
Definition c1_23 := comp 0 (e 1) (ety 1) c23 (comp_type 0 (e 2) (ety 2) (e 3) (ety 3)).
Definition terms : list (Tm K * Ty K) :=
  [(c12, c12t); (c123, c123t); (c1_23, comp_type 0 (e 1) (ety 1) c23 (comp_type 0 (e 2) (ety 2) (e 3) (ety 3)));
   (idc (var 1), arr star (var 1) (var 1)); (e 2, ety 2)].
Definition cyl_ok side (Y : Sel) (tA : Tm K * Ty K) : bool :=
  let G := chain (K:=K) 3 in
  let D := cyl_ctx k1 G Y in
  let (t, A) := tA in
  match infer pure catt_side G t with
  | Some A' => eqb_ty K eqk A A' && (negb (touched (gen Y) t) ||
      match infer pure side D (cyl k1 (gen Y) t) with
      | Some T => eqb_ty K eqk T (cyl_ty k1 (gen Y) t A)
      | None => false
      end)
  | None => false
  end.
(* t↑ : a_t → b_t for composites (both bracketings), an identity and a variable. *)
Example cyl_terms_catt : (length (sels 3), map (fun tA => length (filter (fun Y => cyl_ok catt_side Y tA) (sels 3))) terms)
  = (33, [33; 33; 33; 33; 33]).
Proof. vm_compute. reflexivity. Qed.
Example cyl_terms_gray : map (fun tA => length (filter (fun Y => cyl_ok gray_side Y tA) (sels 3))) terms = [33; 33; 33; 33; 33].
Proof. vm_compute. reflexivity. Qed.
