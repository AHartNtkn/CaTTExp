From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Naturality.Glue.
Import ListNotations.

(* Naturality cylinders of pure terms (ledger C1, port part R4), as functions on
   closed data. Agda: CaTTExp.Naturality.Raw; notation of
   notes/conjectures/naturality-arbitrary-depth.md §2 and
   notes/relative-coherence.md §4.

   A cylinder datum on Γ landing in Δ has two substitutions m⁻, m⁺ : Δ → Γ (the
   source actions t⁻ = t[m⁻], t⁺ = t[m⁺]), a selection of the variables of Γ,
   and the cylinder x↑ of each selected variable. For a term t of Γ, [cyl] is
   t↑, by structural recursion:

     cyl (var x)     = θ x
     cyl (coh Q B γ) = Kf Q B Y′ [γ↑]

   with Y′ the arguments that mention a selected variable and γ↑ sending q to
   γ(q)⁻, γ(q)⁺, γ(q)↑ for q ∈ Y′ and to γ(q)⁻ otherwise. Kf is a filler
   family, a parameter here (Naturality/DimOne.v gives one in dimension 1).
   Terms with formers or constants are not covered: their cylinder is [junk].

   The ends are the nested whiskers of §2.2,
     a_t = ( … ((t⁻ ▹₀ (τⁿ t)↑) ▹₁ (τⁿ⁻¹ t)↑) … ) ▹_{n−1} (τ t)↑
     b_t = (σ t)↑ ◃_{n−1} ( … ((σⁿ⁻¹ t)↑ ◃₁ ((σⁿ t)↑ ◃₀ t⁺)) … )
   with a factor w↑ omitted when w is untouched by the selection. *)
Section Cylinder.
Context {K : Type}.

Definition Sel := list bool.               (* one entry per variable, in order *)

Definition sel_at (Y : Sel) (i : nat) : bool := nth i Y false.

(* Entries of the cylinder of a prefix: three per selected variable, one otherwise. *)
Fixpoint cnt (Y : Sel) : nat :=
  match Y with
  | [] => 0
  | b :: rest => (if b then 3 else 1) + cnt rest
  end.

Record datum := {
  m_minus : Sub K;
  m_plus : Sub K;
  sel : nat -> bool;
  theta : nat -> Tm K
}.

Definition filler := Ctx K -> Ty K -> Sel -> Tm K.

Definition junk : Tm K := coh empty star sub_empty.

Definition touched (D : datum) (t : Tm K) : bool := existsb (sel D) (fv_tm K t).

Fixpoint mask (D : datum) (s : Sub K) : Sel :=
  match s with
  | sub_empty => []
  | sub_extend r t => mask D r ++ [touched D t]
  end.

Definition lift_one (r : Sub K) (a b c : Tm K) (touch : bool) : Sub K :=
  if touch then sub_extend (sub_extend (sub_extend r a) b) c else sub_extend r a.

Section WithFiller.
Context (Kf : filler).

Fixpoint cyl (D : datum) (t : Tm K) {struct t} : Tm K :=
  match t with
  | var x => theta D x
  | coh Q B g => subst_tm K (Kf Q B (mask D g)) (lift D g)
  | cst _ => junk
  | former _ _ _ => junk
  end
with lift (D : datum) (s : Sub K) {struct s} : Sub K :=
  match s with
  | sub_empty => sub_empty
  | sub_extend r t =>
      lift_one (lift D r) (subst_tm K t (m_minus D)) (subst_tm K t (m_plus D)) (cyl D t) (touched D t)
  end.

(* Optional whiskers: omitted when the whiskering cell is untouched. *)
Definition rw_opt k (c : Tm K) (C : Ty K) (z h : Tm K) (b : bool) := if b then rw k c C z h else c.
Definition lw_opt k (h x c : Tm K) (C : Ty K) (b : bool) := if b then lw k h x c C else c.

(* The ends, through dimension k. P k t A is a_t's prefix through the
   (k−1)-whisker and TP k A its type; L k t A and TL k A likewise for b_t.
   Defined by recursion on k; at each k the types by recursion on A. *)
Record level := { lP : Tm K -> Ty K -> Tm K; lL : Tm K -> Ty K -> Tm K;
                  lTP : Ty K -> Ty K; lTL : Ty K -> Ty K }.

Fixpoint ends (D : datum) (k : nat) : level :=
  match k with
  | 0 => {| lP := fun t _ => subst_tm K t (m_minus D); lL := fun t _ => subst_tm K t (m_plus D);
            lTP := fun A => subst_ty A (m_minus D); lTL := fun A => subst_ty A (m_plus D) |}
  | S j =>
      let e := ends D j in
      let P' t A :=
        rw_opt j (lP e t A) (lTP e A) (lL e (tgt_at j A) (cells_ty j A))
          (cyl D (tgt_at j A)) (touched D (tgt_at j A)) in
      let L' t A :=
        lw_opt j (cyl D (src_at j A)) (lP e (src_at j A) (cells_ty j A))
          (lL e t A) (lTL e A) (touched D (src_at j A)) in
      let fix TP' (A : Ty K) : Ty K :=
        match A with
        | star => star
        | arr B s u =>
            if Nat.eqb j (dim K B) then arr (lTP e B) (lP e s B) (lL e u B)
            else arr (TP' B) (P' s B) (P' u B)
        end in
      let fix TL' (A : Ty K) : Ty K :=
        match A with
        | star => star
        | arr B s u =>
            if Nat.eqb j (dim K B) then arr (lTP e B) (lP e s B) (lL e u B)
            else arr (TL' B) (L' s B) (L' u B)
        end in
      {| lP := P'; lL := L'; lTP := TP'; lTL := TL' |}
  end.

Definition a_end D t A := lP (ends D (dim K A)) t A.
Definition b_end D t A := lL (ends D (dim K A)) t A.

(* t↑ : a_t → b_t. *)
Definition cyl_ty D t A := arr (lTP (ends D (dim K A)) A) (a_end D t A) (b_end D t A).

(* The cylinder context Q↑Y and its generic datum. Variable i of Q has its
   copies at level cnt (firstn i Y) of Q↑Y: q⁻, then q⁺ and q↑ when selected. *)
Definition base_of (Y : Sel) i := cnt (firstn i Y).

Fixpoint gen_sub (f : nat -> nat) (n : nat) : Sub K :=
  match n with 0 => sub_empty | S m => sub_extend (gen_sub f m) (var (f m)) end.

Definition gen_minus Y := gen_sub (base_of Y) (length Y).
Definition gen_plus Y := gen_sub (fun i => base_of Y i + (if sel_at Y i then 1 else 0)) (length Y).

Definition gen (Y : Sel) : datum :=
  {| m_minus := gen_minus Y; m_plus := gen_plus Y; sel := sel_at Y;
     theta := fun i => var (base_of Y i + 2) |}.

Fixpoint cyl_ctx (Q : Ctx K) (Y : Sel) : Ctx K :=
  match Q with
  | empty => empty
  | extend Q' A =>
      let n := len Q' in
      let Y' := firstn n Y in
      let G := extend (cyl_ctx Q' Y') (subst_ty A (gen_minus Y')) in
      if sel_at Y n
      then extend (extend G (subst_ty A (gen_plus Y'))) (cyl_ty (gen (firstn (S n) Y)) (var n) A)
      else G
  end.

(* The coherence c = coh Q B id whose cylinder Kf Q B Y fills. *)
Definition coh_id (Q : Ctx K) (B : Ty K) : Tm K := coh Q B (id_sub_n K (len Q)).

End WithFiller.
End Cylinder.
