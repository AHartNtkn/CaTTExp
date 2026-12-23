From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Syntax DesHeads DesArity Kernel.Rules Kernel.Brep Kernel.BrepDerived.
Import ListNotations.

(* The Gray tensor with a globe, W ⊗ Dᵏ (spec 09 §9.0 item 1: a k-cell between maps W → C is a lax transfor
   W ⊗ Dᵏ → C), as an instance of BREP at a sort. No head of its own.

   W ⊗ Dᵏ := ∀_{G_k}[W] at the sort X, where G_k is the declaration with one
   parameter W and the globe Dᵏ over the hom from W to X:
     W : ⋆, X : ⋆,  x⁻ x⁺ : W → X,  f⁻ f⁺ : x⁻ ⇒ x⁺, …,  top : (k-cell).
   A model of G_k in C is a k-cell between maps W → C, so by BREP's universal
   property this object represents what §9.0 item 1 asks of W ⊗ Dᵏ (argued,
   not checked here: the theorems below give types only). At k = 0, tensor 0 W
   is ∀(W → X), equivalent to W but not W itself.

   Levels: W = 0, X = 1, the level-j pair at 2 + 2j and 3 + 2j (j < k), the
   top cell at 2 + 2k. *)

Section Globe.
Context {K : Type} (des : des_name -> K) (brep : brep_name -> K).

(* It is the disk context Dᵏ⁺¹ of DesArity, read with its first object as the
   parameter W and its second as the sort X. *)
Definition globe_decl (k : nat) : Ctx K := DesArity.disk (S k).


(* W ⊗ Dᵏ, for any object W *)
Definition tensor (k : nat) (W : Tm K) : Tm K := forall_at brep (globe_decl k) [] 1 1 (subs [W]).

(* A k-cell between maps W → C, read as a map W ⊗ Dᵏ → C: the leg at the
   model whose entries are the cell and its boundary, listed as in G_k. *)
Definition read (k : nat) (W C : Tm K) (cells : list (Tm K)) : Tm K :=
  leg_at brep (globe_decl k) [] 1 1 (subs ([W; C] ++ cells)).

(* The disk of iterated identities on W: idsub W m is a substitution into the
   disk context Dᵐ with every variable at level 0 sent to W and every cell an
   identity, paired with its top. Its step adds the top again and the
   identity on it (DesHeads.identity). *)
Definition id_on (m : nat) (s : Sub K) : Tm K :=
  coh (DesArity.disk m) (arr (DesArity.disk_ty m) (var (m + m)) (var (m + m))) s.
Fixpoint idsub (W : Tm K) (m : nat) : Sub K * Tm K :=
  match m with
  | 0 => (sub_extend sub_empty W, W)
  | S m => let (s, t) := idsub W m in let i := id_on m s in (sub_extend (sub_extend s t) i, i)
  end.

(* The projection W ⊗ Dᵏ → W: the leg at the constant model (X := W, every
   cell an identity), which is idsub W (k + 1). *)
Definition proj (k : nat) (W : Tm K) : Tm K :=
  leg_at brep (globe_decl k) [] 1 1 (fst (idsub W (S k))).

(* The generic model of G_k, over the context (W : ⋆): the constructor at
   entry e, as a map or cell between maps W → W ⊗ Dᵏ. Points are BREP's
   generic operations; cells are BrepDerived.cell_ctor_any. *)
Definition W0 : Ctx K := extend empty star.
Definition ctor (k e : nat) : Tm K :=
  if Nat.leb e 3 then
    former (brep (mk_brep b_op 1 1 e)) (op_ix W0 [] (globe_decl k) [] (id_sub_n K 1)) (id_sub_n K 1)
  else match cell_ctor_any des brep W0 [] 1 (id_sub_n K 1) (globe_decl k) [] e with
       | Some t => t | None => var 0 end.

(* The face inclusions W ⊗ Dᵏ⁻¹ → W ⊗ Dᵏ (k ≥ 1), source (b = false) and
   target (b = true): the leg of G_{k-1} at the model in W ⊗ Dᵏ given by the
   generic model of G_k with its top removed and one of the two cells of
   level k - 1 as the new top. *)
Definition face (k : nat) (b : bool) (W : Tm K) : Tm K :=
  let lower := map (ctor k) (seq 2 (2 * (k - 1))) in
  let top := ctor k (if b then 3 + 2 * (k - 1) else 2 + 2 * (k - 1)) in
  subst_tm K (read (k - 1) (var 0) (tensor k (var 0)) (lower ++ [top])) (subs [W]).

(* The boundary W ⊗ ∂Dᵏ (k ≥ 1): the same declaration without its top cell,
   so a model is a parallel pair of (k-1)-cells between maps W → C. *)
Definition sphere_decl (k : nat) : Ctx K := extend (DesArity.disk k) (DesArity.disk_ty k).
Definition boundary (k : nat) (W : Tm K) : Tm K := forall_at brep (sphere_decl k) [] 1 1 (subs [W]).

(* Its inclusion W ⊗ ∂Dᵏ → W ⊗ Dᵏ: the leg at the generic model of G_k
   without its top. It is the map assembled from the two faces (argued, not
   checked: both are legs at generic entries of G_k, and the faces are its
   restrictions to the two copies of W ⊗ Dᵏ⁻¹ in the boundary; source and
   target faces have the same type). *)
Definition boundary_incl (k : nat) (W : Tm K) : Tm K :=
  subst_tm K (leg_at brep (sphere_decl k) [] 1 1
                (subs ([var 0; tensor k (var 0)] ++ map (ctor k) (seq 2 (2 * k))))) (subs [W]).

End Globe.
