(* Graded carriers of a first or last signature (spec/kernel-summary.md §§6, 9; port
   items N11, N18 and N19 of notes/port-scope.md).

   A first or last signature E may end with data at its carriers: after the entries
   that Core/Structures.v reads (its prefix E₀), pairs of entries, each equal
   to the datum of a grade at a carrier X_j of E₀, as Core/CarrierData.v
   computes it:
     grpd_1, grpd_2      c : u_k ≡ v_k,  r : |c| ≡ ev_k        (Inv(ev_k))
     trunc n, n = −2..1  s : P_{n+2}X → C_mX,  ε : δ_n ∘ s ≡ 1  (s ∘ ! ≡ 1 at −2).
   The grade is displayed: it is read off the entries' types, which are
   compared with the computed ones (eqb_ty, with the kernel's equality of
   heads `eqK`). No label stands for it.

   The rows read E₀ for the shape of the signature, and E for arities:
     (form)       U_i at a carrier of E₀, as before;
     (gen)        υ at every entry of E, so also υ's own data;
     (lift)       σ gives every entry of E, so also its data: for a last
                  signature the data of the source, for a first one the
                  data of the target (so |W| maps only into groupoids, and
                  ‖A‖_n only into n-truncated objects);
     (lift cell)  at the operations and cells of E₀, as before, over E;
     (unit)       [υ] ≡ 1, with υ's data among the lift's arguments.
                  This is the old carrier row; Core/Structures.v now has (unit) by
                  contraction, which does not yet read signatures with data.
   A morphism has no component at the data: each is a property. (nat) and
   (nat-β) are those of Core/Structures.v, which refuse an index with data.
   An index with no data gets the rows of Core/Structures.v (`st_rows`).

   For a first signature with data, U is the free graded object: the free
   groupoid |W| (notes/core-and-points-operations.md §2C) and the truncation
   ‖A‖_n. That the initial model exists is the soundness claim of §2C for
   linear signatures with the datum, at argument level, not proved here.

   Refused: trunc n on a carrier of a last signature (only grpd_k there, see
   [grades_for]), data on a first signature with a base, data at an entry that is not a carrier
   of E₀, and a pair of entries that is no grade's datum (it is then not in
   the fragment at all). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData.
Import ListNotations.

Section Grpd.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool).

Fixpoint eqb_tys (As Bs : list (Ty K)) : bool := match As, Bs with
  | [], [] => true | A :: As, B :: Bs => eqb_ty K eqK A B && eqb_tys As Bs | _, _ => false end.
(* The grades a signature may carry. A first signature may carry every grade
   of Core/CarrierData.v: the objects with a grade are closed under limits,
   so the free graded object exists. A last signature may carry only
   grpd_k (sheet §6, "Δ is last"): a last structure needs its grade closed
   under colimits, which grpd_k is and trunc n is not. With trunc −2 on the
   carrier of (Y; X; ι : X → Y), every point y : ⊤ → Y would lift to the
   contractible U, so any two points of any Y would be joined by a cell ≡.
   That is refused (StructuresGrpdExamples.v, `trunc_last_refused`). *)
Definition grades_for (first : bool) (X : Tm K) (l : nat) : list (list (Ty K)) :=
  if first then grades st cell X l else [grpd1 st cell X l; grpd2 st cell X l].
(* The entries at levels l, l + 1 are a grade's datum at a carrier x < l of E *)
Definition datum_at first q (E : Ctx K) (l : nat) : bool :=
  match lookup E l, lookup E (S l) with
  | Some A, Some B =>
      existsb (fun x => sort_entry q E x && existsb (eqb_tys [A; B]) (grades_for first (var x) l)) (seq q (l - q))
  | _, _ => false end.
(* The prefix E₀: the data are pairs at the end *)
Fixpoint prefix_len (fuel : nat) first q (E : Ctx K) (b : nat) : nat := match fuel with
  | 0 => b
  | S fuel => if Nat.leb (q + 2) b && datum_at first q E (b - 2) then prefix_len fuel first q E (b - 2) else b end.
Definition data_start first q (E : Ctx K) : nat := prefix_len (len E) first q E (len E).

Definition grpd_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match ix with
  | d_ctx E [] d_nil =>
      let n0 := data_start first q E in
      if Nat.eqb n0 (len E) then st_rows st cell eqK b ix else
      let E0 := Brep.take n0 E in
      if signature st eqK first q E0 then
        let gs := gen_sub st first q ix E in
        let U := at_head st s_form first q i ix (ids q) in
        match s_kind b with
        | s_form => if sort_entry q E0 i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
        | s_gen =>
            match lookup E i with
            | Some A => if op_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A gs)) else None
            | None => None end
        | s_lift => if sort_entry q E0 i then
                      Some (mk_row [is_ctx E] E (if first then arr star U (var i) else arr star (var i) U)) else None
        | s_lift_cell =>
            match lookup E0 i with
            | Some A =>
                let lift k := at_head st s_lift first q k ix (ids (len E)) in
                let lcell d := at_head st s_lift_cell first q d ix (ids (len E)) in
                if op_entry q E0 i then
                  Some (mk_row [is_ctx E] E
                    (if first then comp_ty st cell eqK q E0 i A gs (ids (len E0)) lift lcell
                     else comp_ty st cell eqK q E0 i A (ids (len E0)) gs lift lcell))
                else None
            | None => None end
        | s_unit =>
            if sort_entry q E0 i then
              Some (mk_row [is_ctx E] (Brep.take q E) (eqv (arr star U U) (at_head st s_lift first q i ix gs) (one U)))
            else None
        | _ => None end
      else None
  | _ => st_rows st cell eqK b ix
  end.
End Grpd.
