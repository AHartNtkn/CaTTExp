From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Syntax DesHeads Kernel.Rules Kernel.Brep Kernel.BrepDerived.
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

(* The type of a level-j entry: ct 0 = W → X, ct (S j) = ct j between the
   level-j pair. *)
Fixpoint ct (j : nat) : Ty K :=
  match j with
  | 0 => arr star (var 0) (var 1)
  | S i => arr (ct i) (var (2 + 2 * i)) (var (3 + 2 * i))
  end.

Fixpoint globe_entries (k : nat) : list (Ty K) :=
  match k with
  | 0 => [ct 0]
  | S i => removelast (globe_entries i) ++ [ct i; ct i; ct (S i)]
  end.

Definition globe_decl (k : nat) : Ctx K := fold_left (@extend K) ([star; star] ++ globe_entries k) empty.

(* W ⊗ Dᵏ, for any object W *)
Definition tensor (k : nat) (W : Tm K) : Tm K := forall_at brep (globe_decl k) [] 1 1 (subs [W]).

(* A k-cell between maps W → C, read as a map W ⊗ Dᵏ → C: the leg at the
   model whose entries are the cell and its boundary, listed as in G_k. *)
Definition read (k : nat) (W C : Tm K) (cells : list (Tm K)) : Tm K :=
  leg_at brep (globe_decl k) [] 1 1 (subs ([W; C] ++ cells)).

(* Iterated identities on 1_W: idn 0 = 1_W, idn (S j) the identity on idn j. *)
Fixpoint disk_ty (n : nat) : Ty K :=
  match n with
  | 0 => star
  | S i => arr (disk_ty i) (var (2 * i)) (var (1 + 2 * i))
  end.
Fixpoint disk_ctx_list (n : nat) : list (Ty K) :=
  match n with
  | 0 => [star]
  | S i => removelast (disk_ctx_list i) ++ [disk_ty i; disk_ty i; disk_ty (S i)]
  end.
Definition disk_ctx n : Ctx K := fold_left (@extend K) (disk_ctx_list n) empty.
Definition ident_on n (bd : list (Tm K)) : Tm K :=
  coh (disk_ctx n) (arr (disk_ty n) (var (2 * n)) (var (2 * n))) (subs bd).
(* ids W j = [idn 0; …; idn j], with idn 0 = 1_W and idn (S i) the identity on
   idn i, whose disk boundary is W, W, idn 0, idn 0, …, idn (i-1), idn (i-1), idn i. *)
Definition pairs (ts : list (Tm K)) := flat_map (fun t => [t; t]) ts.
Fixpoint ids (W : Tm K) (j : nat) : list (Tm K) :=
  match j with
  | 0 => [ident_on 0 [W]]
  | S i => let l := ids W i in
           l ++ [ident_on (S i) ([W; W] ++ pairs (removelast l) ++ [last l W])]
  end.

(* The projection W ⊗ Dᵏ → W: the leg at the constant model (X := W, every
   cell an identity). *)
Definition proj (k : nat) (W : Tm K) : Tm K :=
  let l := ids W k in read k W W (pairs (removelast l) ++ [last l W]).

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
Definition sphere_decl (k : nat) : Ctx K :=
  fold_left (@extend K) ([star; star] ++ removelast (globe_entries k)) empty.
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
