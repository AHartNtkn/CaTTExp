(* Morphisms of structures by contraction (notes/morphisms-by-contraction.md §2),
   encoded on the signature fragment of Core/Structures.v, as an experiment beside it.

     (nat)    p : C[σ, 1_σ]   ⟹   p⟨h⟩ : C          C over Γ, Δ^σ, sources over Γ, σ,
                                                      target covariant in B
     (nat-β)                  ⟹   p⟨1_σ⟩ ≡ p

   Δ^σ = (B, τ : Δ[B], h : σ → τ) is a generic morphism out of σ; here σ is generic too,
   so C is over the context of (nat), Γ, σ, τ, h. The term carries C, as coh carries its
   type: the index is `d_ctx E [] (d_ty C d_nil)`.

   A morphism h : σ → τ has a map h_X at each carrier and at each other entry e one cell
       h_e : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e
   where ⟨h⟩ is (nat) over the prefix of the signature before e, at the type
   C_e := the type of S(h) ; τ_e. S(h) is h_X at a carrier and nothing over Γ; at a cell,
   S(h) ; – is the whiskering S(h) ◃ –. So C_e is
     - S(A) → T(B) at an operation,
     - S(h) ; u[τ] → S(h) ; v[τ] at a cell r : u → v (and ≡),
     - S(h) ◃ r[τ] ⇛ S(h) ◃ r′[τ] at a cell G : r ⇛ r′ between cells,
   and the ends u, v, r, r′ are any terms: nothing reads them. At 1_σ, C_e is the type of
   S(1) ; σ_e, which is the p of h_e. The identity 1_σ is 1 at carriers and the (nat-β)
   cell (S(1) ; σ_e)⟨1_σ⟩ ≡ S(1) ; σ_e at e. Everything recurses on the length of the
   signature only.

   The rows here: (form), (gen), (lift), (unit) as in Core/Structures.v, the lift cell as a
   morphism component in the new form, and the new (nat), (nat-β). Not here: bases,
   structures in multimaps, and the old (nat) at a map c, which the note derives
   (§3.1). Examples: Core/StructuresContractionExamples.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures.
Import ListNotations.

Section Contraction.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).

(* The entries: carriers, operations S → T, cells between maps, cells between cells,
   with ends that are any terms *)
Inductive cshape := c_sort | c_op (Sr Tg : Tm K) | c_cell (d : bool) (Sr Tg u v : Tm K)
  | c_cell3 (d1 d2 : bool) (Sr Tg u v r r' : Tm K).
Definition cshape_of (A : Ty K) : option cshape :=
  match A with
  | star => Some c_sort
  | arr star Sr Tg => Some (c_op Sr Tg)
  | arr (arr star Sr Tg) u v => Some (c_cell true Sr Tg u v)
  | eqv (arr star Sr Tg) u v => Some (c_cell false Sr Tg u v)
  | arr (arr (arr star Sr Tg) u v) r r' => Some (c_cell3 true true Sr Tg u v r r')
  | arr (eqv (arr star Sr Tg) u v) r r' => Some (c_cell3 false true Sr Tg u v r r')
  | eqv (arr (arr star Sr Tg) u v) r r' => Some (c_cell3 true false Sr Tg u v r r')
  | eqv (eqv (arr star Sr Tg) u v) r r' => Some (c_cell3 false false Sr Tg u v r r')
  | _ => None
  end.
Definition c_entry_ok (first : bool) q (E : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) | Some (c_cell _ Sr Tg _ _) | Some (c_cell3 _ _ Sr Tg _ _ _ _) => ends_ok first q E Sr Tg
  | None => false
  end.
Definition c_signature (first : bool) q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => c_entry_ok first q E A | None => false end)
                                (seq q (len E - q)).
Definition c_cov_entry q (E : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) | Some (c_cell _ Sr Tg _ _) | Some (c_cell3 _ _ Sr Tg _ _ _ _) => covariant_ends q E Sr Tg
  | None => false
  end.
Definition c_any q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => c_cov_entry q E A | None => false end)
                                (seq q (len E - q)).

(* S(h) ; c for c : A[tgt], where A is the type of an entry of E and hm k is the map at
   the carrier k: composition at an operation, whiskering at a cell, nothing when the
   source is over Γ *)
Definition one1 (a : Tm K) : Tm K := unit_ star a.
Definition whisk q E (src tgt : Sub K) (hm : nat -> Tm K) (A : Ty K) (c : Tm K) : Tm K :=
  match cshape_of A with
  | Some (c_op Sr Tg) =>
      pre (subst_tm Sr src) (subst_tm Sr tgt) (hat q E hm Sr) (subst_tm Tg tgt) c
  | Some (c_cell d Sr Tg u v) =>
      match hat q E hm Sr with
      | Some h => whiskL cell d (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (subst_tm u tgt) (subst_tm v tgt) c
      | None => c
      end
  | Some (c_cell3 d1 d2 Sr Tg u v r r') =>
      match hat q E hm Sr with
      | Some h => whiskL3 cell d1 d2 (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt)
                    (subst_tm u tgt) (subst_tm v tgt) (subst_tm r tgt) (subst_tm r' tgt) c
      | None => c
      end
  | _ => c
  end.
(* Its type C: the sources are over σ (src), the target over τ (tgt) *)
Definition ctype q E (src tgt : Sub K) (hm : nat -> Tm K) (A : Ty K) : Ty K :=
  let ends Sr Tg := (subst_tm Sr src, subst_tm Sr tgt, hat q E hm Sr, subst_tm Tg tgt) in
  match cshape_of A with
  | Some (c_op Sr Tg) => arr star (subst_tm Sr src) (subst_tm Tg tgt)
  | Some (c_cell d Sr Tg u v) =>
      let '(Sa, Sb, hS, Tb) := ends Sr Tg in
      rel d (arr star Sa Tb) (pre Sa Sb hS Tb (subst_tm u tgt)) (pre Sa Sb hS Tb (subst_tm v tgt))
  | Some (c_cell3 d1 d2 Sr Tg u v r r') =>
      let '(Sa, Sb, hS, Tb) := ends Sr Tg in
      let wr (x : Tm K) := match hS with
        | Some h => whiskL cell d1 Sa Sb h Tb (subst_tm u tgt) (subst_tm v tgt) x
        | None => x end in
      rel d2 (rel d1 (arr star Sa Tb) (pre Sa Sb hS Tb (subst_tm u tgt)) (pre Sa Sb hS Tb (subst_tm v tgt)))
        (wr (subst_tm r tgt)) (wr (subst_tm r' tgt))
  | _ => star
  end.

(* The context of (nat) at the prefix of length j: Γ, σ, τ, h. σ's entry k is at level k,
   τ's at j + (k − q), h's at j + (j − q) + (k − q). *)
Definition tsub q j : Sub K := extend_sub (ids q) j (j - q).
Definition hv q j k : Tm K := var (j + (j - q) + (k - q)).
Definition nat_head q (E : Ctx K) e (A : Ty K) : Data K :=
  d_ctx (Brep.take e E) [] (d_ty (ctype q (Brep.take e E) (ids e) (tsub q e) (hv q e) A) d_nil).
(* The arguments of the head at the prefix before e, from a morphism src → tgt with maps
   hm and components hc, and p *)
Definition prefix_args q (E : Ctx K) e (src tgt : Sub K) (hm hc : nat -> Tm K) (p : Tm K) : Sub K :=
  let comp_at k := match lookup E k with Some star => hm k | _ => hc k end in
  sub_extend
    (fold_left (fun s k => sub_extend s (comp_at k)) (seq q (e - q))
      (fold_left (fun s k => sub_extend s (subst_tm (var k) tgt)) (seq q (e - q))
         (fold_left (fun s k => sub_extend s (subst_tm (var k) src)) (seq q (e - q)) (ids q))))
    p.
(* The type of the component at the entry e of A : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e *)
Definition comp_ty q (E : Ctx K) e (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Ty K :=
  let p := whisk q E src src (fun k => one1 (subst_tm (var k) src)) A (subst_tm (var e) src) in
  eqv (ctype q E src tgt hm A)
    (former (st (mk_st s_nat true q 0)) (nat_head q E e A) (prefix_args q E e src tgt hm hc p))
    (whisk q E src tgt hm A (subst_tm (var e) tgt)).
Definition mor_ty q (E : Ctx K) j k : Ty K :=
  match lookup E k with
  | Some star => arr star (var k) (var (j + (k - q)))
  | Some A => comp_ty q E k A (ids j) (tsub q j) (hv q j) (hv q j)
  | None => star
  end.
Definition ncx q (E : Ctx K) j : Ctx K :=
  let Ej := Brep.take j E in
  fold_left (fun G k => extend G (mor_ty q Ej j k)) (seq q (j - q)) (instantiate Ej q (ids q) Ej).
(* 1_σ: 1 at a carrier, the (nat-β) cell at another entry *)
Definition one_at q (E : Ctx K) k : Tm K :=
  match lookup E k with
  | Some star => one1 (var k)
  | Some A => former (st (mk_st s_nat_beta true q 0)) (nat_head q E k A)
                (sub_extend (ids k) (whisk q E (ids k) (ids k) (fun m => one1 (var m)) A (var k)))
  | None => var k
  end.
Definition one_sub q (E : Ctx K) j : Sub K :=
  fold_left (fun s k => sub_extend s (one_at q E k)) (seq q (j - q))
    (fold_left (fun s k => sub_extend s (var k)) (seq q (j - q)) (ids j)).

(* The target of C is covariant in B: the bottom source is over Γ, σ, and the bottom target
   is a carrier of τ or over Γ, σ *)
Fixpoint bottom_of (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | arr star s t | eqv star s t => Some (s, t)
  | arr B _ _ | eqv B _ _ => bottom_of B
  | _ => None
  end.
Definition c_covariant q (E : Ctx K) (C : Ty K) : bool :=
  let n := len E in
  match bottom_of C with
  | Some (s, t) =>
      negb (uses_from n s) &&
      (negb (uses_from n t) ||
       match t with var x => Nat.leb n x && Nat.ltb x (n + (n - q)) && sort_at q E (x - n + q) | _ => false end)
  | None => false
  end.

Definition c_sig first q (ix : Data K) : option (Ctx K) :=
  match ix with d_ctx E [] d_nil => if c_signature first q E then Some E else None | _ => None end.

Definition ct_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match s_kind b, ix with
  | s_form, _ =>
      match c_sig first q ix with
      | Some E => if sort_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
      | None => None
      end
  | s_gen, _ =>
      match c_sig first q ix with
      | Some E =>
          match lookup E i with
          | Some A => if op_entry q E i then
                        Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A (gen_sub st first q ix E))) else None
          | None => None
          end
      | None => None
      end
  | s_lift, _ =>
      match c_sig first q ix with
      | Some E =>
          let U := at_head st s_form first q i ix (ids q) in
          if sort_entry q E i then
            Some (mk_row [is_ctx E] E (if first then arr star U (var i) else arr star (var i) U)) else None
      | None => None
      end
  | s_lift_cell, _ =>
      match c_sig first q ix with
      | Some E =>
          match lookup E i with
          | Some A =>
              let lift k := at_head st s_lift first q k ix (ids (len E)) in
              let lcell d := at_head st s_lift_cell first q d ix (ids (len E)) in
              let gs := gen_sub st first q ix E in
              if op_entry q E i then
                Some (mk_row [is_ctx E] E
                        (if first then comp_ty q E i A gs (ids (len E)) lift lcell
                         else comp_ty q E i A (ids (len E)) gs lift lcell))
              else None
          | None => None
          end
      | None => None
      end
  | s_unit, _ =>
      match c_sig first q ix with
      | Some E =>
          let U := at_head st s_form first q i ix (ids q) in
          if sort_entry q E i then
            Some (mk_row [is_ctx E] (Brep.take q E)
                    (eqv (arr star U U) (at_head st s_lift first q i ix (gen_sub st first q ix E)) (one1 U)))
          else None
      | None => None
      end
  | s_nat, d_ctx E [] (d_ty C d_nil) =>
      if c_any q E && (c_covariant q E C && (Nat.eqb i 0 && first)) then
        let n := len E in
        Some (mk_row [is_ctx E] (extend (ncx q E n) (subst_ty C (one_sub q E n))) C)
      else None
  | s_nat_beta, d_ctx E [] (d_ty C d_nil) =>
      if c_any q E && (c_covariant q E C && (Nat.eqb i 0 && first)) then
        let n := len E in let C1 := subst_ty C (one_sub q E n) in
        Some (mk_row [is_ctx E] (extend E C1)
                (eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend (one_sub q E n) (var n))) (var n)))
      else None
  | _, _ => None
  end.
End Contraction.
