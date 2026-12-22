From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Naturality.Glue Naturality.Cylinder.
Import ListNotations.

(* The filler family K₁ for the coherences of dimension 1 (Agda:
   CaTTExp.Naturality.DimOne). Every such coherence is over a chain

     Θ_m = (x₀ —e₁→ x₁ —e₂→ … —e_m→ x_m),   c = coh Θ_m (x₀ → x_m) id.

   In Θ_m↑Y the cylinder c↑ : a_c → b_c is a ladder of 2-cells. With
   c⁻_j = (… (1 ∗ e₁⁻) ∗ …) ∗ e_j⁻, c⁺_j likewise, U_j = c⁻_j ▹ x_j↑ and
   V_j = x₀↑ ◃ c⁺_j (factors omitted for unselected variables):

     H_0     = fill(U_0, V_0)
     H_{j+1} = fill(U_{j+1}, c⁻_j ◃ a_e) ; (c⁻_j ◃ e↑) ; fill(c⁻_j ◃ b_e, U_j ▹ e⁺)
               ; (H_j ▹ e⁺) ; fill(V_j ▹ e⁺, V_{j+1})                 (e = e_{j+1} selected)
     H_{j+1} = fill(U_{j+1}, U_j ▹ e⁺) ; (H_j ▹ e⁺) ; fill(V_j ▹ e⁺, V_{j+1})   (otherwise)
     c↑      = fill(a_c, U_m) ; H_m ; fill(V_m, b_c).

   [fill u v] is the coherence between two 1-cells with the same path, over the
   chain of that path; [;] is vertical composition. No search: everything is
   computed from the shape.

   Typing is NOT proved here. Naturality/DimOneTest.v checks by evaluation that
   the checker accepts k1 with type exactly cyl_ty on chains of length ≤ 3 (CaTT
   side) and ≤ 2 (Gray side), for every up-closed nonempty selection. *)
Section DimOne.
Context {K : Type}.

Definition vtx (i : nat) : nat := match i with 0 => 0 | S j => 2 * j + 1 end.

Fixpoint chain (m : nat) : Ctx K :=
  match m with
  | 0 => extend empty star
  | S n => extend (extend (chain n) star) (arr star (var (vtx n)) (var (vtx (S n))))
  end.

(* The 1-dimensional variables met along a term, in order. *)
Fixpoint path (D : Ctx K) (t : Tm K) {struct t} : list nat :=
  match t with
  | var v => match lookup D v with Some A => if Nat.eqb (dim K A) 1 then [v] else [] | None => [] end
  | coh _ _ s => path_sub D s
  | _ => []
  end
with path_sub (D : Ctx K) (s : Sub K) {struct s} : list nat :=
  match s with
  | sub_empty => []
  | sub_extend r t => path_sub D r ++ path D t
  end.

Definition edge_ends (D : Ctx K) (e : nat) : Tm K * Tm K :=
  match lookup D e with Some (arr _ s t) => (s, t) | _ => (var 0, var 0) end.

Definition level_of (t : Tm K) : nat := match t with var v => v | _ => 0 end.

(* The relabelling of D's variables into the chain of a path, and back. *)
Definition relabel (D : Ctx K) (x0 : Tm K) (p : list nat) : Sub K :=
  let pairs := (level_of x0, 0) ::
    concat (map (fun '(i, e) => [(e, 2 * (S i)); (level_of (snd (edge_ends D e)), vtx (S i))])
               (combine (seq 0 (length p)) p)) in
  gen_sub (fun v => match find (fun '(a, _) => Nat.eqb a v) pairs with Some (_, b) => b | None => 0 end)
          (len D).

Definition chain_args (D : Ctx K) (x0 : Tm K) (p : list nat) : Sub K :=
  of_list (sub_extend sub_empty x0)
    (concat (map (fun e => [snd (edge_ends D e); var e]) p)).

(* fill u v : u → v, for 1-cells u, v : x₀ → x with the same path. *)
Definition fill (D : Ctx K) (u v : Tm K) (U : Ty K) : Tm K :=
  let p := path D u in
  let x0 := src_at 0 U in
  let r := relabel D x0 p in
  coh (chain (length p)) (arr (arr star (var 0) (var (vtx (length p)))) (subst_tm K u r) (subst_tm K v r))
    (chain_args D x0 p).

(* Cells with their types. *)
Definition vc (a : Tm K * Ty K) (b : Tm K * Ty K) : Tm K * Ty K :=
  (comp 1 (fst a) (snd a) (fst b) (snd b), comp_type 1 (fst a) (snd a) (fst b) (snd b)).

Definition fl (D : Ctx K) (u v : Tm K) (U : Ty K) : Tm K * Ty K := (fill D u v U, arr U u v).

Definition idc (x : Tm K) : Tm K := coh (disc 0) (arr star (var 0) (var 0)) (sub_extend sub_empty x).

Section Ladder.
Context (Y : Sel).
Local Notation lv := (base_of Y).
Definition mi v : Tm K := var (lv v).
Definition pl v : Tm K := var (lv v + (if sel_at Y v then 1 else 0)).
Definition up v : Tm K := var (lv v + 2).
Definition s v := sel_at Y v.
Definition ob : Ty K := star.
Definition ar (a b : Tm K) : Ty K := arr star a b.

(* c⁻_j and c⁺_j, with their types. *)
Fixpoint cpath (copy : nat -> Tm K) (j : nat) : Tm K * Ty K :=
  match j with
  | 0 => (idc (copy 0), ar (copy 0) (copy 0))
  | S i => let (c, C) := cpath copy i in
           (comp 0 c C (copy (2 * S i)) (ar (copy (vtx i)) (copy (vtx (S i)))),
            ar (copy 0) (copy (vtx (S i))))
  end.

Definition U_ j : Tm K * Ty K :=
  let (c, C) := cpath mi j in
  if s (vtx j) then (rw 0 c C (pl (vtx j)) (up (vtx j)), ar (mi 0) (pl (vtx j))) else (c, C).

Definition V_ j : Tm K * Ty K :=
  let (c, C) := cpath pl j in
  if s 0 then (lw 0 (up 0) (mi 0) c C, ar (mi 0) (pl (vtx j))) else (c, C).

(* The ends of e = e_{j+1} : x_j → x_{j+1} and its cylinder. *)
Definition a_e j : Tm K :=
  let e := 2 * S j in
  if s (vtx (S j)) then rw 0 (mi e) (ar (mi (vtx j)) (mi (vtx (S j)))) (pl (vtx (S j))) (up (vtx (S j)))
  else mi e.
Definition b_e j : Tm K :=
  let e := 2 * S j in
  if s (vtx j) then lw 0 (up (vtx j)) (mi (vtx j)) (pl e) (ar (pl (vtx j)) (pl (vtx (S j))))
  else pl e.

Context (D : Ctx K).

Definition rwc (h : Tm K * Ty K) (z e : Tm K) : Tm K * Ty K :=
  (rw 0 (fst h) (snd h) z e, rw_type 0 (fst h) (snd h) z e).
Definition lwc (c : Tm K * Ty K) (x : Tm K) (h : Tm K * Ty K) : Tm K * Ty K :=
  (lw 0 (fst c) x (fst h) (snd h), lw_type 0 (fst c) x (fst h) (snd h)).

Fixpoint H_ (j : nat) : Tm K * Ty K :=
  match j with
  | 0 => let (u, Uty) := U_ 0 in fl D u (fst (V_ 0)) Uty
  | S i =>
      let e := 2 * S i in
      let x := vtx i in let y := vtx (S i) in
      let Hi := H_ i in
      let (ui, Ui) := U_ i in let (vi, Vi) := V_ i in
      let (u, Uty) := U_ (S i) in let (v, _) := V_ (S i) in
      let rwe (a : Tm K * Ty K) := rw 0 (fst a) (snd a) (pl y) (pl e) in
      let Hie := rwc Hi (pl y) (pl e) in
      let tail := vc Hie (fl D (rwe (vi, Vi)) v (ar (mi 0) (pl y))) in
      if s e then
        let (cm, Cm) := cpath mi i in
        let ety := arr (ar (mi x) (pl y)) (a_e i) (b_e i) in
        let step := lwc (cm, Cm) (mi 0) (up e, ety) in
        let ca := lw 0 cm (mi 0) (a_e i) (ar (mi x) (pl y)) in
        let cb := lw 0 cm (mi 0) (b_e i) (ar (mi x) (pl y)) in
        vc (fl D u ca Uty) (vc step (vc (fl D cb (rwe (ui, Ui)) (ar (mi 0) (pl y))) tail))
      else vc (fl D u (rwe (ui, Ui)) Uty) tail
  end.

End Ladder.

(* K₁ Q B Y: the ladder when Q is a chain and B its composite type, junk otherwise.
   a_c and b_c are taken from Cylinder's ends, so the type is cyl_ty literally. *)
Definition k1_body (Kf : filler) (m : nat) (Y : Sel) : Tm K :=
  let Q := chain m in
  let B := arr star (var 0) (var (vtx m)) in
  let D := cyl_ctx Kf Q Y in
  let c := coh_id Q B in
  let G := gen Y in
  let ac := a_end Kf G c B in
  let bc := b_end Kf G c B in
  let T := lTP (ends Kf G (dim K B)) B in
  let (u, _) := U_ Y m in
  let (v, _) := V_ Y m in
  fst (vc (fl D ac u T) (vc (H_ Y D m) (fl D v bc T))).

Definition k1 (Q : Ctx K) (B : Ty K) (Y : Sel) : Tm K :=
  let m := len Q / 2 in
  let eqk := fun (_ _ : K) => false in
  if eqb_ctx K eqk Q (chain m) && eqb_ty K eqk B (arr star (var 0) (var (vtx m)))
  then k1_body (fun _ _ _ => junk) m Y
  else junk.

End DimOne.
