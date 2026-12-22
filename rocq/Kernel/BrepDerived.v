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
   (the mark is read by the kernel, through (LAM-inv)). The constructor at a
   3-cell entry between two such 2-cell entries is `cell_ctor3` below. *)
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

(* The cell r at a 2-cell entry d : a ⇒ b, carried to the ends of β: whiskered
   by the leg at a sort source *)
Definition carried (P : Ctx K) q (v : Sub K) (E : Ctx K) ms (src W X : Tm K) a b (r : Tm K) : Tm K :=
  let p := len P in
  match src with
  | var j => if sort_at q E j then
               lwhisker W (var (p + (j - q))) (leg_at brep E ms q j (model P q v E)) X
                 (var (p + (a - q))) (var (p + (b - q))) r
             else r
  | _ => r
  end.

(* The parts of the constructor at a 2-cell entry d : a ⇒ b: the object W, the
   sort k, a, b, the source of a and b, and the body β_a ; r ; β_b⁻¹ *)
Definition cell_data (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms (d : nat) : option (Tm K * nat * nat * nat * Tm K * Tm K) :=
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
            let r := carried P q v E ms src W X a b (var (p + (d - q))) in
            let inv_b := apply_des des {| des_operation := left_inverse; des_dimension := 1 |}
                           (subs [W; X; fb; cb; beta b]) in
            let body := composition 1 bd fa cb (composition 1 bd fa ca (beta a) cb r) fb inv_b in
            Some (W, k, a, b, src, body)
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition cell_index (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms W a b body : Data K :=
  let p := len P in
  let ix := op_ix P ns E ms v in
  let gen x := former (brep (mk_brep b_op p q x)) ix (id_sub_n K p) in
  d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm (gen a) (d_tm (gen b) (d_tm body d_nil)))))).

Definition cell_ctor (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms (d : nat) : option (Tm K) :=
  match cell_data P ns q v E ms d with
  | Some (W, k, a, b, _, body) =>
      Some (former (brep (mk_brep b_lam_cell (len P) q k)) (cell_index P ns q v E ms W a b body) (id_sub_n K (len P)))
  | None => None
  end.

(* A 3-cell ε : ρ ⇛ ρ' inside α ; ρ ; γ, a coherence *)
Definition conj_ctx : Ctx K :=
  fold_left (@extend K) [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); obs 0 1;
       arr (obs 0 1) (var 3) (var 5); arr (obs 0 1) (var 3) (var 5);
       arr (arr (obs 0 1) (var 3) (var 5)) (var 6) (var 7); obs 0 1; arr (obs 0 1) (var 5) (var 9)] empty.
Definition conj_side (r : nat) : Tm K :=
  composition 1 (subs [var 0; var 1]) (var 2) (var 5)
    (composition 1 (subs [var 0; var 1]) (var 2) (var 3) (var 4) (var 5) (var r)) (var 9) (var 10).
Definition conj_cell x y f g al h r r' e k ga : Tm K :=
  coh conj_ctx (arr (arr (obs 0 1) (var 2) (var 9)) (conj_side 6) (conj_side 7))
    (subs [x; y; f; g; al; h; r; r'; e; k; ga]).
(* A 3-cell h ◃ ε : h ◃ α ⇛ h ◃ α', a coherence *)
Definition lwhisker2_ctx : Ctx K :=
  extend (extend lwhisker_ctx (arr (obs 1 3) (var 4) (var 5))) (arr (arr (obs 1 3) (var 4) (var 5)) (var 6) (var 7)).
Definition lwhisker2 a b h c f g al al' e : Tm K :=
  coh lwhisker2_ctx
    (arr (arr (obs 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)))
      (lwhisker (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
      (lwhisker (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 7)))
    (subs [a; b; h; c; f; g; al; al'; e]).

(* The constructor at a 3-cell entry e : d ⇛ d' between 2-cell entries
   d, d' : a ⇒ b: Λ on cells at level 2 (b_lam_hi), from Λd to Λd', of the body
   β_d ; (β_a ; e ; β_b⁻¹) ; β_d'⁻¹, where β_d : Λd ▹ π ⇛ body_d is the β of
   Λ on cells. It is inv when e is (through (LAM-inv)). Given a well-formed E,
   this is a function of the stated shape; it does not check that d and d'
   have the same source as e or the same W (both follow from e's type), and
   on an ill-formed E its output is rejected by the kernel. *)
Definition cell_ctor3 (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms (e : nat) : option (Tm K) :=
  let p := len P in
  let n := len (instantiate P q v E) in
  match lookup E e with
  | Some (arr (arr (arr star src (var k)) (var a) (var b)) (var d) (var d')) =>
      match cell_data P ns q v E ms d, cell_data P ns q v E ms d', op_parts brep P q v E ms a,
            op_parts brep P q v E ms b with
      | Some (W, k1, a1, b1, _, bod), Some (_, k2, a2, b2, _, bod'), Some (_, ca, _), Some (_, cb, _) =>
          if Nat.eqb k1 k && Nat.eqb k2 k && Nat.eqb a1 a && Nat.eqb a2 a && Nat.eqb b1 b && Nat.eqb b2 b
             && Nat.leb q d && Nat.leb q d' && Nat.leb q e then
            let ix := op_ix P ns E ms v in
            let X := var (p + (k - q)) in
            let U := forall_at brep E ms q k v in
            let leg := leg_at brep E ms q k (model P q v E) in
            let gen x := former (brep (mk_brep b_op p q x)) ix (id_sub_n K p) in
            let beta x := former (brep (mk_brep b_op_beta p q x)) ix (id_sub_n K n) in
            let fa := comp W U (gen a) X leg in
            let fb := comp W U (gen b) X leg in
            let ixd := cell_index P ns q v E ms W a b bod in
            let ixd' := cell_index P ns q v E ms W a b bod' in
            let lam_d := former (brep (mk_brep b_lam_cell p q k)) ixd (id_sub_n K p) in
            let lam_d' := former (brep (mk_brep b_lam_cell p q k)) ixd' (id_sub_n K p) in
            let beta_d := former (brep (mk_brep b_beta_cell p q k)) ixd (id_sub_n K n) in
            let beta_d' := former (brep (mk_brep b_beta_cell p q k)) ixd' (id_sub_n K n) in
            let la := whisker W U (gen a) (gen b) lam_d X leg in
            let la' := whisker W U (gen a) (gen b) lam_d' X leg in
            let inv_b := apply_des des {| des_operation := left_inverse; des_dimension := 1 |}
                           (subs [W; X; fb; cb; beta b]) in
            let r x := carried P q v E ms src W X a b (var (p + (x - q))) in
            let ev := match src with
                      | var j => if sort_at q E j then
                                   lwhisker2 W (var (p + (j - q))) (leg_at brep E ms q j (model P q v E)) X
                                     (var (p + (a - q))) (var (p + (b - q))) (var (p + (d - q))) (var (p + (d' - q)))
                                     (var (p + (e - q)))
                                 else var (p + (e - q))
                      | _ => var (p + (e - q))
                      end in
            let mid := conj_cell W X fa ca (beta a) cb (r d) (r d') ev fb inv_b in
            let bd3 := subs [W; X; fa; fb] in
            let inv_d' := apply_des des {| des_operation := left_inverse; des_dimension := 2 |}
                            (subs [W; X; fa; fb; la'; bod'; beta_d']) in
            let body := composition 2 bd3 la bod' (composition 2 bd3 la bod beta_d bod' mid) la' inv_d' in
            Some (former (brep (mk_brep b_lam_hi p q k))
                    (d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_sub (subs [gen a; gen b; lam_d; lam_d'])
                       (d_tm body d_nil))))))
                    (id_sub_n K p))
          else None
      | _, _, _, _ => None
      end
  | _ => None
  end.
End Derived.
