From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax DesArity DesHeads Kernel.Brep.
Import ListNotations.

(* Derived terms over BREP: nothing here is trusted. The kernel checks each
   term where it is used.

   The generic model's constructor at a 2-cell entry r : u ⇒ v between two
   operation entries u, v : S → X_k, with S a sort or free of the sorts (as
   positivity requires), is Λ on cells, from the generic u to the
   generic v, of the body β_u ; r ; β_v⁻¹ over the generic model. This is the
   boundary correction of spec 09 §9.3 (INIT, "boundary corrections for
   cells") in the case where the boundaries are entries. At a sort source
   X_j, β_u ends at leg_j ; u, so r is whiskered by leg_j. It is inv when r is
   (the mark is read by the kernel, through (LAM-inv)). *)
Section Derived.
Context {K : Type} (des : des_name -> K) (brep : brep_name -> K).

Definition op_ix (P : Ctx K) ns (E : Ctx K) ms (v : Sub K) : Data K := d_ctx P ns (d_ctx E ms (d_sub v d_nil)).

(* Left whiskering h ◃ α : h ; f ⇒ h ; g, a coherence *)
Definition lwhisker_ctx : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend empty star) star)
    (obs 0 1)) star) (obs 1 3)) (obs 1 3)) (arr (obs 1 3) (var 4) (var 5)).
Definition lwhisker a b h c f g al : Tm K :=
  coh lwhisker_ctx (arr (obs 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4))
                                  (comp (var 0) (var 1) (var 2) (var 3) (var 5)))
    (subs [a; b; h; c; f; g; al]).

Definition cell_ctor (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms (d : nat) : option (Tm K) :=
  let p := len P in
  let ix := op_ix P ns E ms v in
  match lookup E d with
  | Some (arr (arr star src (var k)) (var a) (var b)) =>
      match op_parts brep P q v E ms a, op_parts brep P q v E ms b with
      | Some (W, ca, ka), Some (_, cb, kb) =>
          if Nat.eqb ka k && Nat.eqb kb k && Nat.leb q a && Nat.leb q b then
            let n := len (instantiate P q v E) in
            let X := var (p + (k - q)) in
            let U := forall_at brep E ms q k v in
            let leg := leg_at brep E ms q k (model P q v E) in
            let gen x := former (brep (mk_brep b_op p q x)) ix (id_sub_n K p) in
            let beta x := former (brep (mk_brep b_op_beta p q x)) ix (id_sub_n K n) in
            let fa := comp W U (gen a) X leg in
            let fb := comp W U (gen b) X leg in
            let bd := subs [W; X] in
            (* r carried to the ends of β: whiskered by the leg at a sort source *)
            let r := match src with
                     | var j => if sort_at q E j then
                                  lwhisker W (var (p + (j - q))) (leg_at brep E ms q j (model P q v E)) X
                                    (var (p + (a - q))) (var (p + (b - q))) (var (p + (d - q)))
                                else var (p + (d - q))
                     | _ => var (p + (d - q))
                     end in
            let inv_b := apply_des des {| des_operation := left_inverse; des_dimension := 1 |}
                           (subs [W; X; fb; cb; beta b]) in
            let body := composition 1 bd fa cb (composition 1 bd fa ca (beta a) cb r) fb inv_b in
            Some (former (brep (mk_brep b_lam_cell p q k))
                    (d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm (gen a) (d_tm (gen b) (d_tm body d_nil)))))))
                    (id_sub_n K p))
          else None
      | _, _ => None
      end
  | _ => None
  end.
End Derived.
