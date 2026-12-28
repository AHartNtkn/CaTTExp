(* The second of the sheet's two lines for inputs beside the carrier
   (spec/kernel-summary.md §6, "Inputs beside the carrier"): a cone of
   operations whose linear source is the carrier W inside a list,
   d : (L⃗, W, R⃗ ▸ T) with L⃗, R⃗ and T over Γ, and its limit U := ∀Δ, with
   the lift on a list of any length:

     (form)    U : ⋆,   υ_d : (L⃗, U, R⃗ ▸ T)
     (lift)    σ a structure on W₁, …, Wₙ, σ_d : (L⃗, W₁, …, Wₙ, R⃗ ▸ T)
                                 ⟹  [σ] : (W₁, …, Wₙ ▸ U),   υ_d ∘ ⟪L⃗, [σ], R⃗⟫ ≡ σ_d
     (unit)    f : (W₁, …, Wₙ ▸ U) with κ_d : υ_d ∘ ⟪L⃗, f, R⃗⟫ ≡ σ_d,
               C a type over these, p : C[[σ], the cells of (lift)]  ⟹  p⦃f, κ⦄ : C
     (unit-β)                    ⟹  p⦃[σ], the cells⦄ ≡ p

   υ_d ∘ ⟪L⃗, f, R⃗⟫ is the coherence over the planar tree with f below υ_d
   (Core/PlanarTree.v). A\C := ∀(e : (A, W ▸ C)) and C/A := ∀(e : (W, A ▸ C))
   are such cones, ⊤ is the cone with no entry, and n = 0 gives points
   ( ▸ U). (unit) has the form of (coh′), as in Core/ShapeInputs.v.

   The signature is an index d_ctx E [] d_nil whose first q entries are Γ,
   the entry q the carrier W, and every later entry an operation
   ⟪L⃗, W, R⃗⟫ → T (or W → T), with L⃗, R⃗ and T terms over Γ.

   The rows are in Kernel.v's table as the head [cone_list], and unfolding
   definitions carries them to the rows of the unfolded index
   (ConeListsNatural.v); ConeListsKernelExamples.v checks I/I there. Not here
   yet: cells in the cone, (nat) for these signatures, and sources with the
   carrier inside a nested list. ConeListsExamples.v and MixExamples.v keep
   tables of their own. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.Multimap.
Import ListNotations.

Inductive cl_name := cl_form (q : nat) | cl_gen (q j : nat) | cl_lift (q n : nat) | cl_cell (q n j : nat)
  | cl_unit (q n : nat) | cl_unit_beta (q n : nat).
Definition cl_eqb x y := match x, y with
  | cl_form q, cl_form q' => Nat.eqb q q'
  | cl_gen q j, cl_gen q' j' | cl_lift q j, cl_lift q' j' | cl_unit q j, cl_unit q' j' | cl_unit_beta q j, cl_unit_beta q' j' =>
      Nat.eqb q q' && Nat.eqb j j'
  | cl_cell q n j, cl_cell q' n' j' => Nat.eqb q q' && (Nat.eqb n n' && Nat.eqb j j')
  | _, _ => false end.
Lemma cl_eqb_sound x y : cl_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [cl_eqb]; try discriminate; rewrite ?andb_true_iff, ?Nat.eqb_eq;
    first [intros -> | intros (-> & ->) | intros (-> & -> & ->)]; reflexivity.
Qed.
Lemma cl_eqb_refl x : cl_eqb x x = true.
Proof. destruct x; cbn [cl_eqb]; now rewrite ?Nat.eqb_refl. Qed.

Section ConeLists.
Context {K : Type} (mm : mm_name -> K) (view : K -> option mm_name) (cell : coh_name -> K) (cl : cl_name -> K).

Fixpoint terms_of (s : Sub K) : list (Tm K) := match s with sub_empty => [] | sub_extend s t => terms_of s ++ [t] end.
Definition sl (ts : list (Tm K)) : Sub K := fold_left sub_extend ts sub_empty.
Definition lst (ts : list (Tm K)) : Tm K := match ts with
  | [] => former (mm mm_nil) d_nil sub_empty
  | [t] => t
  | _ => former (mm (mm_list (length ts - 2))) d_nil (sl ts) end.
(* The inputs of a source *)
Definition items (S : Tm K) : list (Tm K) := match S with
  | former k d_nil s => match view k with Some (mm_list _) | Some mm_nil => terms_of s | _ => [S] end
  | _ => [S] end.
Definition is_var (i : nat) (t : Tm K) : bool := match t with var j => Nat.eqb i j | _ => false end.
(* (L⃗, R⃗) when the source is ⟪L⃗, W, R⃗⟫ with W = var q, L⃗ and R⃗ over Γ *)
Fixpoint split_at (q : nat) (ts : list (Tm K)) : option (list (Tm K) * list (Tm K)) := match ts with
  | [] => None
  | t :: ts => if is_var q t then (if existsb (uses_from q) ts then None else Some ([], ts))
               else if uses_from q t then None
               else option_map (fun '(l, r) => (t :: l, r)) (split_at q ts) end.
Definition op_parts q (A : Ty K) : option (list (Tm K) * list (Tm K) * Tm K) := match A with
  | arr star Sr Tg => if uses_from q Tg then None else
      match split_at q (items Sr) with Some (l, r) => Some (l, r, Tg) | None => None end
  | _ => None end.
Fixpoint all_some_l {A} (xs : list (option A)) : option (list A) := match xs with
  | [] => Some [] | Some x :: xs => option_map (cons x) (all_some_l xs) | None :: _ => None end.
Definition cl_ops q (E : Ctx K) : option (list (list (Tm K) * list (Tm K) * Tm K)) :=
  if Nat.ltb q (len E) && match lookup E q with Some star => true | _ => false end then
    all_some_l (map (fun j => match lookup E j with Some A => op_parts q A | None => None end) (seq (S q) (len E - S q)))
  else None.

Definition hom (vs : list nat) (z : nat) : Ty K := arr star (objlist mm vs) (var z).
Definition at_ k (E : Ctx K) (s : Sub K) : Tm K := former (cl k) (d_ctx E [] d_nil) s.
(* The arity of the lift on n objects: Γ, W₁ … Wₙ, then σ_d for each operation *)
Definition lift_ctx q (E : Ctx K) n (ops : list (list (Tm K) * list (Tm K) * Tm K)) : Ctx K :=
  let ws := map var (seq q n) in
  fold_left extend (map (fun '(l, r, T) => arr star (lst (l ++ ws ++ r)) T) ops) (fold_left extend (repeat star n) (take q E)).
(* υ_d ∘ ⟪L⃗, f, R⃗⟫ for f : ⟪ws⟫ → U and g : ⟪L⃗, U, R⃗⟫ → T, the coherence over the tree
   L⃗ (0 … a−1), W⃗ (a … a+n−1), U (a+n), R⃗ (a+n+1 … a+n+c), T (a+n+c+1), f, g *)
Definition tree n (l r : list (Tm K)) : Ctx K :=
  let a := length l in let c := length r in
  fold_left extend [hom (seq a n) (a + n); hom (seq 0 a ++ [a + n] ++ seq (S (a + n)) c) (a + n + c + 1)]
    (fold_left extend (repeat star (a + n + c + 2)) empty).
Definition tree_ty n (l r : list (Tm K)) : Ty K :=
  let a := length l in let c := length r in hom (seq 0 (a + n) ++ seq (S (a + n)) c) (a + n + c + 1).
Definition after (n : nat) (ws : list (Tm K)) (l r : list (Tm K)) (U T f g : Tm K) : Tm K :=
  coh_ cell (tree n l r) (tree_ty n l r) (sl (l ++ ws ++ [U] ++ r ++ [T; f; g])).

Definition cl_rows (b : cl_name) (ix : Data K) : option (row K) := match ix with
  | d_ctx E [] d_nil =>
    match b with
    | cl_form q => match cl_ops q E with
        | Some _ => Some {| premises := [is_ctx E]; arity := take q E; result := star |} | None => None end
    | cl_gen q j => match cl_ops q E with
        | Some ops => match nth_error ops j with
            | Some (l, r, T) => let U := at_ (cl_form q) E (ids q) in
                Some {| premises := [is_ctx E]; arity := take q E; result := arr star (lst (l ++ [U] ++ r)) T |}
            | None => None end
        | None => None end
    | cl_lift q n => match cl_ops q E with
        | Some ops => let U := at_ (cl_form q) E (ids q) in
            Some {| premises := [is_ctx E]; arity := lift_ctx q E n ops; result := arr star (lst (map var (seq q n))) U |}
        | None => None end
    | cl_cell q n j => match cl_ops q E with
        | Some ops => match nth_error ops j with
            | Some (l, r, T) =>
                let m := length ops in let ws := map var (seq q n) in
                let U := at_ (cl_form q) E (ids q) in
                let f := at_ (cl_lift q n) E (ids (q + n + m)) in
                Some {| premises := [is_ctx E]; arity := lift_ctx q E n ops;
                        result := eqv (arr star (lst (l ++ ws ++ r)) T) (after n ws l r U T f (at_ (cl_gen q j) E (ids q))) (var (q + n + j)) |}
            | None => None end
        | None => None end
    | _ => None end
  | d_ctx E [] (d_ty C d_nil) =>
    match b with
    | cl_unit q n | cl_unit_beta q n => match cl_ops q E with
        | Some ops =>
            let m := length ops in let ws := map var (seq q n) in let p := q + n + m in
            let U := at_ (cl_form q) E (ids q) in
            let L := lift_ctx q E n ops in
            let ucx := fold_left extend
              (map (fun j => match nth_error ops j with
                     | Some (l, r, T) => eqv (arr star (lst (l ++ ws ++ r)) T)
                                             (after n ws l r U T (var p) (at_ (cl_gen q j) E (ids q))) (var (q + n + j))
                     | None => star end) (seq 0 m))
              (extend L (arr star (lst ws) U)) in
            let six := d_ctx E [] d_nil in
            let lsub := sl (map var (seq 0 p) ++ [former (cl (cl_lift q n)) six (ids p)] ++
                            map (fun j => former (cl (cl_cell q n j)) six (ids p)) (seq 0 m)) in
            let C1 := subst_ty C lsub in
            match b with
            | cl_unit _ _ => Some {| premises := [is_ctx E; is_ty ucx C]; arity := extend ucx C1; result := C |}
            | _ => Some {| premises := [is_ctx E; is_ty ucx C]; arity := extend L C1;
                           result := eqv C1 (former (cl (cl_unit q n)) ix (sub_extend lsub (var p))) (var p) |} end
        | None => None end
    | _ => None end
  | _ => None end.
End ConeLists.
