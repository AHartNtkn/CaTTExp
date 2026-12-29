(* Cones all of whose sources are the apex: the cells of a lift, in the form in which they are used. Only terms are defined here. *)
From CaTTExp.Kernel Require Export Morphisms.
Definition no_self (E X p : tm) : tm * tm := (var 0, var 0).              (* these cones have no carrier over ⋆ *)

(* A composite of cells of type ≡ between points x₀, …, xₙ of one type of cells: cs lists (i, j, c) with c : xᵢ ≡ xⱼ. It is one
   coherence, since its context contracts to a point *)
Definition glue (H : hom) (xs : list tm) (cs : list (nat * nat * tm)) (i j : nat) : tm :=
  let G := generic 0 H in let o := shape_size H in
  gencoh (generic_ctx 0 H ++ repeat (ty_of G) (length xs) ++ map (fun c => eq_ G (var (o + fst (fst c))) (var (o + snd (fst c)))) cs)
         (eq_ G (var (o + i)) (var (o + j))) (shape_args H ++ xs ++ map snd cs).
(* 1 ; f ≡ f, for f : X → Z *)
Definition unit_l (X Z f : tm) : tm := let v := var in
  gencoh [star; star; maps [v 0] (v 1)] (eqT (maps [v 0] (v 1)) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 2)) (v 2)) [X; Z; f].

(* ** Cones all of whose sources are the apex: 1_σ, and the cells t ; υ_e ≡ σ_e at an operation e for the lift t := [σ].
   The cell of (lift) at e is (1 ; σ_e)⟨t⟩ ≡ t ; υ_e, and (1 ; σ_e)⟨t⟩ ≡ σ_e is (nat) at this type, whose target is over Γ. *)
Definition atom_of (A : ty) (r : list (option nat)) : atom := Atom A (map (fun p => of_ty (fst p) (snd p)) (combine (inputs (view A)) r)).
Fixpoint cone_ones (es : list entry) (σ : list tm) : list tm := match es, σ with
  | field A r :: es, x :: σ => let ones := cone_ones es σ in one_at no_self Last es (atom_of A r) σ ones x :: ones
  | _ :: _, X :: _ => [id_ob X] | _, _ => [] end.
(* (1 ; σ_e)⟨h⟩ for a morphism h from σ, at the entry after the first n. The list e has the components of h at those entries, and
   then the structure in which h ends *)
Record cone_part := Part { carried_ : list tm -> tm; drop_ : list tm -> tm; drop_val : tm; drop_one : tm;
  carried_one : tm; type_ : hom }.
Definition part_at (P : sg) (σ : list tm) (n : nat) : cone_part :=
  let k := length (entries P) - n in let es := skipn k (entries P) in let s := skipn k σ in
  match nth (k - 1) (entries P) carrier with field A r =>
    let a := atom_of A r in let x := nth (k - 1) σ (var 0) in let W := last σ (var 0) in let Z := output (view (sub_ty (at_ s) A)) in
    let ones := cone_ones es s in let H := last_gap (view (sub_ty (at_ s) A)) in
    let K := total entry_size es + total mor_size es in
    let C := gen_C no_self Last es a s ones in let pt := point_of no_self Last es a s ones x in
    let gen_carried := con (ordinary_motive (eMor (wk_sg K (Sg Last es)) (map (wk K) s))) (ren_ty (wk_in K K) C) (wk K pt) (vs 0 K) in
    let q := con (ordinary_motive (eMor (Sg Last es) s)) C pt in
    let dC := eqT (maps [wk K W] (wk K Z)) gen_carried (wk K x) in let E := ordinary_motive (eMor (Sg Last es) s) in
    let dp := glue H [q (ones ++ s); pt; x] [(0, 1, conb E C pt); (1, 2, unit_l W Z x)] 0 2 in
    Part q (con E dC dp) dp (conb E dC dp) (conb E C pt) H
  | _ => Part (fun _ => var 0) (fun _ => var 0) (var 0) (var 0) (var 0) (Hom None 0 []) end.
(* the cell t ; υ_e ≡ σ_e *)
Definition cone_beta (P : sg) (σ : list tm) (n : nat) : tm :=
  let e := map (lft P σ) (rev (seq 0 n)) ++ map (gen P) (rev (seq 0 n)) in let D := part_at P σ n in
  let W := last σ (var 0) in let x := nth (length (entries P) - n - 1) σ (var 0) in
  glue (type_ D) [carried_ D e; thenm W (gen P 0) (output (type_ D)) (lft P σ 0) (gen P n); x] [(0, 1, lft P σ n); (0, 2, drop_ D e)] 1 2.

(* The telescopes (y, c : u ≡ y) and (y, c : y ≡ u) *)
Definition path_from (T : ty) (u : tm) : tel := ePt true (gap_of (last_gap (view T))) T u.
Definition path_to (T : ty) (u : tm) : tel := ePt false (gap_of (last_gap (view T))) T u.
(* F[u] ≡ F[y] from c : u ≡ y, or from c : y ≡ u if [flip] is set. F : ty_of H is over one more variable, of type T *)
Definition cong (H : hom) (F : tm) (flip : bool) (T : ty) (u y c : tm) : tm :=
  let Fu := sub (at_ [u]) F in
  con (ordinary_motive (if flip then path_to T u else path_from T u))
      (eq_ (view (wk_ty 2 (ty_of H))) (wk 2 Fu) (ren (fun n => match n with 0 => 1 | S n => n + 2 end) F)) (refl H Fu) [c; y].
