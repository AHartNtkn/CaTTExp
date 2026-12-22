From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax DesArity DesHeads Suspension Kernel.Brep.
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
   cell entry of any level between entries is `cell_ctor_any` below. At a
   2-cell into a based sort, `cell_ctor` types too (BrepExamples
   `c_ctor_typed`, `c_ctor_inv`; it does not use r°); at r° itself and at
   cells into a fixed object, no constructor is derived yet. *)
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
(* The constructor at a cell entry of any level ≥ 1 between entries, by one
   recursion. For an entry x of level m with faces s x, t x (level 0: the
   operation entries), Λ x is Λ on cells at level m (b_lam_cell at m = 1,
   b_lam_hi above) from the Λ of its faces, of the body
     body x = β (s x) ; G x ; β (t x)⁻¹,
   where β y : Λ y ▹ π ⇛ body y is the β of Λ (b_op_beta at level 0, where
   body is the operation in the generic model), and G x : body (s x) ⇛ body (t x)
   is x itself at m = 1 (whiskered by the leg at a sort source), and above the
   conjugation coherence on conj_ctx
   (ε : ρ ⇛ ρ' inside α ; – ; γ), suspended m - 2 times, at the cells
   G (s x), G (t x) and a cell between them. That cell, and those needed for it,
   are the functoriality of the coherence in its middle variable (fun_at):
   D m j x is the j-fold functoriality of G at level m, at an entry x of level
   m + j. Nothing here is trusted: the kernel checks each term. Given a
   well-formed E (a tower of entries between entries), the result has the
   stated shape; on anything else it may be a junk term, which the kernel
   rejects, rather than None. Fuel: data needs 2m + 2 at level m
   (F_data(m) = 1 + max(F_data(m-1), F_D(m)), F_D(m) = 1 + max(F_data(m-1), F_D(m-1)),
   F_D(1) = 1); 4m + 4 is used. *)

(* Functoriality of a coherence (D, A) in its locally maximal variable i:
   insert i' and i ⇛ i' after i; the new type is coh(i) ⇛ coh(i'). *)
Fixpoint ctx_list (G : Ctx K) : list (Ty K) :=
  match G with empty => [] | extend G A => ctx_list G ++ [A] end.
Definition ins_sub i m (moved : bool) : Sub K :=
  subs (map (fun j => if Nat.ltb j i then var j else if Nat.eqb j i then (if moved then var (S i) else var i)
                      else var (j + 2)) (seq 0 m)).
Definition fun_at (DA : Ctx K * Ty K) i : Ctx K * Ty K :=
  let (D, A) := DA in
  let tys := ctx_list D in
  let m := len D in
  let T := nth i tys star in
  let s0 := ins_sub i m false in
  let s1 := ins_sub i m true in
  (fold_left (@extend K) (firstn (S i) tys ++ [T; arr T (var i) (var (S i))] ++
                          map (fun B => subst_ty B s0) (skipn (S i) tys)) empty,
   arr (subst_ty A s0) (coh D A s0) (coh D A s1)).
Fixpoint fun_iter (DA : Ctx K * Ty K) i j : Ctx K * Ty K :=
  match j with 0 => DA | S j' => fun_iter (fun_at DA i) (i + 2) j' end.
Fixpoint susp_iter (DA : Ctx K * Ty K) k : Ctx K * Ty K :=
  match k with 0 => DA | S k' => let (D, A) := susp_iter DA k' in (suspend_ctx D, suspend_ty A) end.
Definition conj_ty : Ty K := arr (arr (obs 0 1) (var 2) (var 9)) (conj_side 6) (conj_side 7).
Definition lwhisker_ty : Ty K :=
  arr (obs 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)).
(* Q k j: conj suspended k times, j-fold functorial in ε; Lw j: the same for h ◃ α *)
Definition Q k j := fun_iter (susp_iter (conj_ctx, conj_ty) k) (k + k + 8) j.
Definition Lw j := fun_iter (lwhisker_ctx, lwhisker_ty) 6 j.
Definition coh_at (DA : Ctx K * Ty K) (args : Sub K) : Tm K := coh (fst DA) (snd DA) args.

Section Any.
Context (P : Ctx K) (ns : marks) (q : nat) (v : Sub K) (E : Ctx K) (ms : marks) (W : Tm K) (k : nat)
  (wsort : option nat).
Let p := len P.
Let n := len (instantiate P q v E).
Let ix := op_ix P ns E ms v.
Let X : Tm K := var (p + (k - q)).
Let U := forall_at brep E ms q k v.
Let leg := leg_at brep E ms q k (model P q v E).
Let gen x := former (brep (mk_brep b_op p q x)) ix (id_sub_n K p).
Let beta0 x := former (brep (mk_brep b_op_beta p q x)) ix (id_sub_n K n).
Let ca x : Tm K := match op_parts brep P q v E ms x with Some (_, c, _) => c | None => var 0 end.
Let ent x : Tm K := var (p + (x - q)).

Definition src_of x := match lookup E x with Some (arr _ (var s) _) => s | _ => 0 end.
Definition tgt_of x := match lookup E x with Some (arr _ _ (var t)) => t | _ => 0 end.
Fixpoint ty_level (A : Ty K) : nat := match A with arr star _ _ | star => 0 | arr B _ _ => S (ty_level B) end.
Definition level x := match lookup E x with Some A => ty_level A | None => 0 end.
Fixpoint iter_s j x := match j with 0 => x | S j' => src_of (iter_s j' x) end.

(* The ε-chain of a j-fold functoriality at x: pairs of (i+1)-fold cells at the
   faces, then the (j+1)-fold cell at x *)
Definition chain (f : nat -> nat -> Tm K) j x : list (Tm K) :=
  flat_map (fun i => [f (S i) (iter_s (j - i) x); f (S i) (tgt_of (iter_s (j - i - 1) x))]) (seq 0 j)
  ++ [f (S j) x].

Definition core j x : Tm K :=
  match wsort with
  | Some s => coh_at (Lw j) (sub_app (subs [W; var (p + (s - q)); leg_at brep E ms q s (model P q v E); X;
                ent (iter_s (S j) x); ent (tgt_of (iter_s j x))]) (subs (chain (fun _ y => ent y) j x)))
  | None => ent x
  end.

Definition junk : Tm K * Tm K * Tm K * Tm K * Sub K * Sub K := (var 0, var 0, var 0, var 0, sub_empty, sub_empty).

(* data x = (Λ x, Λ x ▹ π, body x, β x, the boundary of Λ x, the boundary of body x) *)
Fixpoint data (f : nat) (x : nat) {struct f} : Tm K * Tm K * Tm K * Tm K * Sub K * Sub K :=
  match f with
  | 0 => junk
  | S f' =>
      match level x with
      | 0 => (gen x, comp W U (gen x) X leg, ca x, beta0 x, sub_empty, sub_empty)
      | S m' as m =>
          let '(lam_s, las, bods, bs, bnds_s, bd_s) := data f' (src_of x) in
          let '(lam_t, lat, bodt, bt, _, _) := data f' (tgt_of x) in
          let bd := match m' with
                    | 0 => subs [W; X]
                    | _ => let '(_, lass, _, _, _, _) := data f' (src_of (src_of x)) in
                           let '(_, lats, _, _, _, _) := data f' (tgt_of (src_of x)) in
                           sub_app bd_s (subs [lass; lats])
                    end in
          let G := Dfun f' m 0 x in
          let invt := apply_des des {| des_operation := left_inverse; des_dimension := m |}
                        (sub_app bd (subs [lat; bodt; bt])) in
          let body := composition m bd las bodt (composition m bd las bods bs bodt G) lat invt in
          let bnds := sub_app bnds_s (subs [lam_s; lam_t]) in
          let ixx := match m' with
                     | 0 => cell_index P ns q v E ms W (src_of x) (tgt_of x) body
                     | _ => d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_sub bnds (d_tm body d_nil)))))
                     end in
          let lam := former (brep (mk_brep (match m' with 0 => b_lam_cell | _ => b_lam_hi end) p q k)) ixx (id_sub_n K p) in
          let bet := former (brep (mk_brep (match m' with 0 => b_beta_cell | _ => b_beta_hi end) p q k)) ixx (id_sub_n K n) in
          (lam, whisk (S m) W U bnds lam X leg, body, bet, bnds, bd)
      end
  end
(* Dfun m j x: the j-fold functoriality of G at level m, at x of level m + j *)
with Dfun (f : nat) (m j x : nat) {struct f} : Tm K :=
  match f with
  | 0 => var 0
  | S f' =>
      match m with
      | 0 => var 0
      | 1 => core j x
      | S (S mm as m1) =>
          let y1 := iter_s (S j) x in
          let y1' := tgt_of (iter_s j x) in
          let '(_, la0, bod0, b0, _, _) := data f' (src_of y1) in
          let '(_, la0', bod0', b0', _, _) := data f' (tgt_of y1) in
          let '(_, _, _, _, _, bd1) := data f' y1 in
          let ga := apply_des des {| des_operation := left_inverse; des_dimension := S mm |}
                      (sub_app bd1 (subs [la0'; bod0'; b0'])) in
          coh_at (Q mm j)
            (sub_app (sub_app bd1 (subs [la0; bod0; b0; bod0'; Dfun f' (S mm) 0 y1; Dfun f' (S mm) 0 y1']))
                     (subs (chain (fun i y => Dfun f' (S mm) i y) j x ++ [la0'; ga])))
      end
  end.
End Any.

Definition cell_ctor_any (P : Ctx K) ns q (v : Sub K) (E : Ctx K) ms (x : nat) : option (Tm K) :=
  let m := level E x in
  let a := iter_s E m x in
  let b := tgt_of E (iter_s E (m - 1) x) in
  match lookup E a, op_parts brep P q v E ms a, op_parts brep P q v E ms b with
  | Some (arr star src (var k)), Some (W, _, ka), Some (_, _, kb) =>
      if Nat.ltb 0 m && Nat.eqb ka k && Nat.eqb kb k && Nat.leb q a && Nat.leb q b && Nat.leb q x then
        let wsort := match src with var j => if sort_at q E j then Some j else None | _ => None end in
        let '(lam, _, _, _, _, _) := data P ns q v E ms W k wsort (4 * m + 4) x in
        Some lam
      else None
  | _, _, _ => None
  end.

End Derived.
