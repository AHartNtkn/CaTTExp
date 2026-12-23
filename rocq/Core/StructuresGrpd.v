(* The groupoid datum on a carrier of a last signature (spec/kernel-summary.md
   §4, the datum Inv(ev_1); port items N11 and N19 of notes/port-scope.md).

   A last signature E with a label (j, inv) on a carrier j says that the
   carrier is a groupoid. The datum is Inv of the universal cell of the arrow
   object of X_j:
     c_j : a ≡ b,   r_j : |c_j| ≡ u,       between maps C₁(X_j) → X_j,
   where C₁(A) is the last structure of the path-object signature
     Ep := (A; W; a, b : W → A; u : a → b)
   over A, with its ends a, b and its cell u as heads of the same family, and
   |c| is arrow_of (Core/Contract.v). Nothing outside the family is used.

   The rows read E followed by the datum: for each label, in the order of the
   list, the two entries c_j and r_j (`with_datum`). So
     (form)       U_i as before;
     (gen)        υ also at the datum entries: υ's own datum;
     (lift)       a structure σ has the datum at each labelled carrier, as two
                  more entries at the end of its arity;
     (lift cell)  at the entries of E, as before, over the longer arity;
     (unit)       [υ] ≡ 1, with υ's datum in the lift's arguments.
   A morphism has no component at the datum: it is a property (the datum is a
   pair of a cell and an ≡ to its |·|). (nat) and (nat-β) read signatures with no labels
   only, so they are not affected. Without labels the rows are those of
   Core/Structures.v (`st_rows`).

   Refused: labels on a first signature, on an entry that is not a carrier,
   any label other than inv, a carrier labelled twice, and labels on an index
   with a base or with the data of (nat).

   Only k = 1. The k-datum for k ≥ 2 would use C_k in place of C₁. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures.
Import ListNotations.

Section Grpd.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).

(* The path-object signature over a parameter A, and C₁(A) with its ends and cell *)
Definition ar2 (x y : nat) : Ty K := arr star (var x) (var y).
Definition Ep : Ctx K := fold_left extend [star; star; ar2 1 0; ar2 1 0; arr (ar2 1 0) (var 2) (var 3)] empty.
Definition ep_head k i (A : Tm K) : Tm K := at_head st k false 1 i (d_ctx Ep [] d_nil) (sub_extend sub_empty A).
Definition cot (A : Tm K) := ep_head s_form 1 A.
Definition end_a (A : Tm K) := ep_head s_gen 2 A.
Definition end_b (A : Tm K) := ep_head s_gen 3 A.
Definition ucell (A : Tm K) := ep_head s_gen 4 A.

(* The two entries of the datum at a carrier X, with c at level n *)
Definition datum_c (X : Tm K) : Ty K := eqv (arr star (cot X) X) (end_a X) (end_b X).
Definition datum_r (X : Tm K) (n : nat) : Ty K :=
  eqv (arr (arr star (cot X) X) (end_a X) (end_b X)) (arrow_of cell (arr star (cot X) X) (end_a X) (end_b X) (var n)) (ucell X).
Definition with_datum (E : Ctx K) (js : list nat) : Ctx K :=
  fold_left (fun G j => extend (extend G (datum_c (var j))) (datum_r (var j) (len G))) js E.

(* The labels: inv on distinct carriers *)
Fixpoint carriers (ls : labels) : option (list nat) := match ls with
  | [] => Some []
  | (j, inv) :: ls => option_map (cons j) (carriers ls)
  | _ :: _ => None end.
Fixpoint distinct (js : list nat) : bool := match js with
  | [] => true | j :: js => negb (existsb (Nat.eqb j) js) && distinct js end.
Definition labelled q (E : Ctx K) (ls : labels) : option (list nat) :=
  match carriers ls with
  | Some js => if forallb (sort_entry q E) js && distinct js then Some js else None
  | None => None end.

Definition grpd_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match ix with
  | d_ctx E ((_ :: _) as ls) d_nil =>
      match labelled q E ls with
      | Some js =>
          if negb first && signature false q E then
            let E' := with_datum E js in
            let gs := gen_sub st false q ix E' in
            let U := at_head st s_form false q i ix (ids q) in
            match s_kind b with
            | s_form => if sort_entry q E i then Some (mk_row [is_ctx E'] (Brep.take q E) star) else None
            | s_gen =>
                match lookup E' i with
                | Some A => if op_entry q E' i then Some (mk_row [is_ctx E'] (Brep.take q E) (subst_ty A gs)) else None
                | None => None end
            | s_lift => if sort_entry q E i then Some (mk_row [is_ctx E'] E' (arr star (var i) U)) else None
            | s_lift_cell =>
                match lookup E i with
                | Some A =>
                    let lift k := at_head st s_lift false q k ix (ids (len E')) in
                    let lcell d := at_head st s_lift_cell false q d ix (ids (len E')) in
                    if op_entry q E i then
                      Some (mk_row [is_ctx E'] E' (mtype cell q E A (ids (len E)) gs lift lcell (var i) (subst_tm (var i) gs)))
                    else None
                | None => None end
            | s_unit =>
                if sort_entry q E i then
                  Some (mk_row [is_ctx E'] (Brep.take q E) (eqv (arr star U U) (at_head st s_lift false q i ix gs) (one U)))
                else None
            | _ => None end
          else None
      | None => None end
  | d_ctx _ (_ :: _) _ => None
  | _ => st_rows st cell b ix
  end.

(* Without labels, the rows are those of Core/Structures.v *)
Lemma grpd_rows_unlabelled b E d : grpd_rows b (d_ctx E [] d) = st_rows st cell b (d_ctx E [] d).
Proof. reflexivity. Qed.
End Grpd.
