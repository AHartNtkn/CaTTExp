(* Cells of cones, and (lift) at them (notes/cells-of-structures.md §5.1–5.2,
   checked on disk pairs in notes/reviews/cells-of-structures-ch8-uses-2026-12-23.md §4).

   A cone is a last signature (Core/Structures.v) with one carrier W, operations
   e : W → T with T over the parameters, and cells r : u → v between two
   operation entries. A k-cell of cones from c to c′ has, at each entry, a
   component with the type of the interchange cell of κ with the entry, where
   κ is the lift of the lower part. With the components of the lower entries
   in the faces in place of those interchange cells (the side faces of the
   review's §4, which agree with them by the cells of (lift) at the lower
   part), the types are:

     k = 1   at e        k_e : c_e ⇒ c′_e
             at r : u → v  k_r : c_r ; k_v  ⇛  k_u ; c′_r                     (D¹ ⊗ D¹)
     k = 2   at e        K_e : k_e ⇛ k′_e
             at r        K_r : (c_r ◃ K_v) ; k′_r  ⇛  k_r ; (K_u ▹ c′_r)     (D² ⊗ D¹)

   ; is the composite in the hom (Cells.v `then_`), and ◃, ▹ whisker a cell of
   the hom by one of the next dimension, both single coherences. The rows:

     (lift₁)  c, c′ cones on W, k a 1-cell of cones      ⟹  [k] : [c] ⇒ [c′]
     (lift₂)  k, k′ 1-cells of cones c → c′, K : k ⇛ k′  ⟹  [K] : [k] ⇛ [k′]

   where [c] is Structures.v's lift at the carrier.

   These are not kernel rules, and Core/Kernel.v does not have them. Since
   2026-12-23 the sheet has (tensor) in their place: the tensor of the shapes of
   two pasting contexts is free on the pairs of their cells
   (notes/arrows-into-limits-as-shapes.md). An arrow between maps into a limit is
   then a map with one more input, and (lift₁), (lift₂) and (β₁) are to be terms
   built from (lift), (unit) and (tensor). Until then this file says what types
   those terms must have, in a table of its own (ConeCellsExamples.v). Every
   row's result is checked as a type.

     (β₁)     at an operation e : W → T, k_e moved along the cells of the two lifts
              at e is ≡ [k] ▹ π_e   (υ ∘ [k] ≡ k, at e)

   Not yet here: υ ∘ [k] ≡ k at cell entries and at k = 2, and (unit) at cells; cells of type ≡
   as entries; ends that are terms over Γ; entries of dimension 3 (the pair
   (1, 2), which needs Structures.v's fragment to take cells between cells);
   k ≥ 3. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Structures.
Import ListNotations.

(* cc_at = 0: the lift at a k-cell; cc_at = j: its cell at the operation entry j *)
Record cc_name := mk_cc { cc_k : nat; cc_q : nat; cc_at : nat }.
Definition cc_eqb a b := Nat.eqb (cc_k a) (cc_k b) && (Nat.eqb (cc_q a) (cc_q b) && Nat.eqb (cc_at a) (cc_at b)).
Lemma cc_eqb_sound a b : cc_eqb a b = true -> a = b.
Proof. destruct a, b; unfold cc_eqb; cbn. rewrite !andb_true_iff, !Nat.eqb_eq. now intros [-> [-> ->]]. Qed.

Section ConeCells.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (cc : cc_name -> K).

(* The carrier is the entry q, right after the parameters *)
Definition op_of q (E : Ctx K) j : bool := match lookup E j with
  | Some (arr star (var w) T) => Nat.eqb w q && negb (uses_from q T)
  | _ => false end.
Definition cone_entry q (E : Ctx K) j : bool := match lookup E j with
  | Some (arr star _ _) => op_of q E j
  | Some (arr (arr star (var w) T) (var u) (var v)) =>
      Nat.eqb w q && negb (uses_from q T) && Nat.ltb q u && Nat.ltb q v && op_of q E u && op_of q E v
  | _ => false end.
Definition cone q (E : Ctx K) : bool :=
  signature false q E && Nat.ltb q (len E) &&
  match lookup E q with Some star => true | _ => false end &&
  forallb (cone_entry q E) (seq (S q) (len E - S q)).

(* Positions: E has n entries, m := n − q − 1 after the carrier. Block b ≥ 1 holds
   one entry for each j in q+1 … n−1, at n + (b−1)·m + (j − q − 1). *)
Definition blk q (E : Ctx K) (b j : nat) : nat := let n := len E in n + (b - 1) * (n - S q) + (j - S q).
Definition at_blk q E b (t : Tm K) : Tm K := match t with var j => if Nat.ltb q j then var (blk q E b j) else t | _ => t end.

(* The hom of entry j's maps W → T, and the shape of j *)
Definition hom_of (E : Ctx K) j : option (Ty K) := match lookup E j with
  | Some (arr star w T) => Some (arr star w T)
  | Some (arr (arr star w T) _ _) => Some (arr star w T)
  | _ => None end.
Definition ends_of (E : Ctx K) j : option (Tm K * Tm K) := match lookup E j with
  | Some (arr (arr star _ _) u v) => Some (u, v) | _ => None end.

(* x y : ⋆, u v : x → y, r : u ⇒ v, v′ : x → y, k k′ : v ⇒ v′, K : k ⇛ k′  ⊢  r ; k ⇛ r ; k′ *)
Definition obs (x y : nat) : Ty K := arr star (var x) (var y).
Definition whL (B : Ty K) u v r v' k k' KK : Tm K :=
  let G := cx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); obs 0 1;
               arr (obs 0 1) (var 3) (var 5); arr (obs 0 1) (var 3) (var 5); arr (arr (obs 0 1) (var 3) (var 5)) (var 6) (var 7)] in
  let S := arr (obs 0 1) (var 2) (var 5) in
  match B with arr star x y =>
    coh_ cell G (arr S (then_ (obs 0 1) (var 2) (var 3) (var 5) (var 4) (var 6)) (then_ (obs 0 1) (var 2) (var 3) (var 5) (var 4) (var 7)))
      (sb [x; y; u; v; r; v'; k; k'; KK])
  | _ => var 0 end.
(* x y : ⋆, u u′ : x → y, k k′ : u ⇒ u′, K : k ⇛ k′, v′ : x → y, r : u′ ⇒ v′  ⊢  k ; r ⇛ k′ ; r *)
Definition whR (B : Ty K) u u' k k' KK v' r : Tm K :=
  let G := cx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); arr (obs 0 1) (var 2) (var 3);
               arr (arr (obs 0 1) (var 2) (var 3)) (var 4) (var 5); obs 0 1; arr (obs 0 1) (var 3) (var 7)] in
  let S := arr (obs 0 1) (var 2) (var 7) in
  match B with arr star x y =>
    coh_ cell G (arr S (then_ (obs 0 1) (var 2) (var 3) (var 7) (var 4) (var 8)) (then_ (obs 0 1) (var 2) (var 3) (var 7) (var 5) (var 8)))
      (sb [x; y; u; u'; k; k'; KK; v'; r])
  | _ => var 0 end.

(* The entry types of block 1 (c′), of a 1-cell (k, in block kb, between c and c′),
   and of a 2-cell (block 4, between the 1-cells in blocks 2 and 3) *)
Definition primed_ty q E j : Ty K := match lookup E j with
  | Some (arr B u v) => arr B (at_blk q E 1 u) (at_blk q E 1 v)
  | Some A => A
  | None => star end.
Definition one_ty q E kb j : Ty K :=
  let c := var j in let c' := var (blk q E 1 j) in
  match hom_of E j, ends_of E j with
  | Some B, None => arr B c c'
  | Some B, Some (u, v) =>
      let u' := at_blk q E 1 u in let v' := at_blk q E 1 v in
      arr (arr B u v') (then_ B u v v' c (at_blk q E kb v)) (then_ B u u' v' (at_blk q E kb u) c')
  | _, _ => star end.
Definition two_ty q E j : Ty K :=
  let c := var j in let c' := var (blk q E 1 j) in
  let k := var (blk q E 2 j) in let k' := var (blk q E 3 j) in
  match hom_of E j, ends_of E j with
  | Some B, None => arr (arr B c c') k k'
  | Some B, Some (u, v) =>
      let u' := at_blk q E 1 u in let v' := at_blk q E 1 v in
      let S := arr B u v' in
      let ku := at_blk q E 2 u in let ku' := at_blk q E 3 u in
      let kv := at_blk q E 2 v in let kv' := at_blk q E 3 v in
      let Ku := at_blk q E 4 u in let Kv := at_blk q E 4 v in
      let rk := then_ B u v v' c kv in let rk' := then_ B u v v' c kv' in
      let kr' := then_ B u u' v' ku' c' in
      arr (arr S rk kr')
        (then_ S rk rk' kr' (whL B u v c v' kv kv' Kv) k')
        (then_ S rk (then_ B u u' v' ku c') kr' k (whR B u u' ku ku' Ku v' c'))
  | _, _ => star end.

Definition entries_after q (E : Ctx K) := seq (S q) (len E - S q).
Definition add (G : Ctx K) (f : nat -> Ty K) (js : list nat) : Ctx K := fold_left (fun G j => extend G (f j)) js G.
Definition ctx1 q E : Ctx K := let js := entries_after q E in add (add E (primed_ty q E) js) (one_ty q E 2) js.
Definition ctx2 q E : Ctx K :=
  let js := entries_after q E in add (add (add (add E (primed_ty q E) js) (one_ty q E 2) js) (one_ty q E 3) js) (two_ty q E) js.

(* The lift of the cone in E's own entries, and of the cone in block 1 *)
Definition U_of q E : Tm K := at_head st s_form false q q (sig_ix E) (ids q).
Definition lift_at q E (s : Sub K) : Tm K := at_head st s_lift false q q (sig_ix E) s.
Definition block_sub q E b : Sub K := fold_left (fun s j => sub_extend s (var (blk q E b j))) (entries_after q E) (ids (S q)).
(* σ, σ′, k in blocks 0, 1, kb, as the arguments of a (lift₁) over E's blocks *)
Definition cc1_sub q E kb : Sub K :=
  let js := entries_after q E in
  fold_left (fun s j => sub_extend s (var (blk q E kb j))) js
    (fold_left (fun s j => sub_extend s (var (blk q E 1 j))) js (ids (len E))).
Definition cc_ix (E : Ctx K) : Data K := d_ctx E [] d_nil.

Definition cc_rows (b : cc_name) (ix : Data K) : option (row K) :=
  let q := cc_q b in
  match ix with
  | d_ctx E [] d_nil =>
      if cone q E then
        let W := var q in let U := U_of q E in
        let l := lift_at q E (ids (len E)) in let l' := lift_at q E (block_sub q E 1) in
        match cc_k b, cc_at b with
        | 1, 0 => Some {| premises := [is_ctx (ctx1 q E)]; arity := ctx1 q E; result := arr (arr star W U) l l' |}
        | 1, j =>
            (* υ ∘ [k] ≡ k at an operation e = j : W → T: k_e, moved along the cells of the
               two lifts at e, is [k] ▹ π_e *)
            match lookup E j with
            | Some (arr star _ Tg) =>
                if op_of q E j && Nat.ltb q j then
                  let G := ctx1 q E in
                  let pe := at_head st s_gen false q j (sig_ix E) (ids q) in
                  let lc s := at_head st s_lift_cell false q j (sig_ix E) s in
                  let lk := former (cc (mk_cc 1 q 0)) (cc_ix E) (ids (len G)) in
                  let a := comp W U l Tg pe in let a' := comp W U l' Tg pe in
                  Some {| premises := [is_ctx G]; arity := G;
                          result := eqv (arr (arr star W Tg) a a')
                            (mv cell true W Tg (var j) a (lc (ids (len E))) (var (blk q E 1 j)) a' (lc (block_sub q E 1)) (var (blk q E 2 j)))
                            (whiskR cell true W U l l' lk Tg pe) |}
                else None
            | _ => None end
        | 2, 0 =>
            let h := former (cc (mk_cc 1 q 0)) (cc_ix E) (cc1_sub q E 2) in
            let h' := former (cc (mk_cc 1 q 0)) (cc_ix E) (cc1_sub q E 3) in
            Some {| premises := [is_ctx (ctx2 q E)]; arity := ctx2 q E; result := arr (arr (arr star W U) l l') h h' |}
        | _, _ => None end
      else None
  | _ => None end.
End ConeCells.
