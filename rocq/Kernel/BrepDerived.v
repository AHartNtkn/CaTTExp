From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax DesArity DesHeads Kernel.Brep.
Import ListNotations.

(* Derived terms over BREP: nothing here is trusted. The kernel checks each
   term where it is used.

   The generic model's constructor at a 2-cell entry r : u ⇒ v between two
   operation entries u, v : S → X_k, with S free of the sorts, is Λ on cells, from the generic u to the
   generic v, of the body β_u ; r ; β_v⁻¹ over the generic model. This is the
   boundary correction of spec 09 §9.3 (INIT, "boundary corrections for
   cells") in the case where the boundaries are entries and the source is
   sort-free. For a sort source, β_u ends at leg ; u and r would need
   whiskering by the leg; that case returns None. It is inv when r is
   (the mark is read by the kernel, through (LAM-inv)). *)
Section Derived.
Context {K : Type} (des : des_name -> K) (brep : brep_name -> K).

Definition op_ix (P : Ctx K) ns (E : Ctx K) ms (v : Sub K) : Data K := d_ctx P ns (d_ctx E ms (d_sub v d_nil)).

Definition cell_ctor (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms (d : nat) : option (Tm K) :=
  let p := len P in
  let ix := op_ix P ns E ms v in
  match lookup E d with
  | Some (arr (arr star src (var k)) (var a) (var b)) =>
      match op_parts brep P q v E ms a, op_parts brep P q v E ms b with
      | Some (W, _, ka), Some (_, _, kb) =>
          if negb (sort_var q E src) && Nat.eqb ka k && Nat.eqb kb k && Nat.leb q a && Nat.leb q b then
            let n := len (instantiate P q v E) in
            let X := var (p + (k - q)) in
            let U := forall_at brep E ms q k v in
            let leg := leg_at brep E ms q k (model P q v E) in
            let gen x := former (brep (mk_brep b_op p q x)) ix (id_sub_n K p) in
            let beta x := former (brep (mk_brep b_op_beta p q x)) ix (id_sub_n K n) in
            let fa := comp W U (gen a) X leg in
            let fb := comp W U (gen b) X leg in
            let bd := subs [W; X] in
            let inv_b := apply_des des {| des_operation := left_inverse; des_dimension := 1 |}
                           (subs [W; X; fb; var (p + (b - q)); beta b]) in
            let body := composition 1 bd fa (var (p + (b - q)))
                          (composition 1 bd fa (var (p + (a - q))) (beta a) (var (p + (b - q))) (var (p + (d - q))))
                          fb inv_b in
            Some (former (brep (mk_brep b_lam_cell p q k))
                    (d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm (gen a) (d_tm (gen b) (d_tm body d_nil)))))))
                    (id_sub_n K p))
          else None
      | _, _ => None
      end
  | _ => None
  end.
End Derived.
