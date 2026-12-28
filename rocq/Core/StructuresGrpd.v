(* Graded carriers of a first signature (spec/kernel-summary.md §§6, 9; port
   items N11, N18 and N19 of notes/port-scope.md).

   A first signature E may end with data at its carriers (a last one may not, see
   [allowed]): after the entries
   that Core/Structures.v reads (its prefix E₀), pairs of entries, each equal
   to the datum of a grade at a carrier X_j of E₀, as Core/CarrierData.v
   computes it:
     grpd_k, k ≥ 1       c : u_k ≡ v_k,  r : |c| ≡ ev_k        (Inv(ev_k))
     trunc n, n ≥ −2     s : P_{n+2}X → C_mX,  ε : δ_n ∘ s ≡ 1  (s ∘ ! ≡ 1 at −2).
   The grade of a pair is read from its first entry (`grade_of`), so every k and n
   is recognised and nothing is searched.
   The index displays the data as a part of their own: d_ctx E₀ [] (d_ctx D [] rest),
   with E = E₀ ++ D (`data_ok`). Data are never found by shape: a plain index
   d_ctx E [] rest has none, whatever its last entries are, so unfolding a
   definition cannot turn ordinary entries into data (Core/GrpdSeesDefinitions.v).
   Each pair of D is checked, at its place, against the computed datum (eqb_ty,
   with the kernel's equality of heads `eqK`); the computed data hold no
   definitions, so a pair that passes is not changed by unfolding.

   The rows read E₀ for the shape of the signature, and E for arities:
     (form)       U_i at a carrier of E₀, as before;
     (gen)        υ at every entry of E, so also υ's own data;
     (lift)       σ gives every entry of E, so also its data, for a
                  first signature the data of the target (so |W| maps only
                  into groupoids, and ‖A‖_n only into n-truncated objects);
     (lift cell)  at the operations and cells of E₀, as before, over E;
     (unit)       p : C[[τ]] ⟹ p⦃h⦄ : C and (unit-β), as in Core/Structures.v, with C
                  displayed (`d_ctx E₀ [] (d_ctx D [] (d_ty C d_nil))`); τ is E with its data, and h
                  has components only at the entries of E₀. The old carrier row
                  [υ] ≡ 1 is derived (`usual_unit_d`).
   A morphism has no component at the data: each is a property. (nat) and
   (nat-β) are those of Core/Structures.v, which refuse an index with data.
   Any other index gets the rows of Core/Structures.v (`st_rows`). One of them starts with
   two contexts too: d_ctx E [] (d_ctx G [] (d_sub g …)) is a frame g : G → Γ, not data.
   (unit) over a signature with data takes a frame after the data.

   For a first signature with data, U is the free graded object: the free
   groupoid |W| (notes/core-and-points-operations.md §2C) and the truncation
   ‖A‖_n. That the initial model exists is the soundness claim of §2C for
   linear signatures with the datum, at argument level, not proved here.

   Refused: every grade on a carrier of a last signature ([allowed], `no_last_data`),
   data on a first signature with a carrier over an object (its map p : X → B need not extend
   to the graded object that U is), data at an entry that is not a carrier
   of E₀, a pair of entries that is no grade's datum, and an empty D. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.StructureNames Core.Structures Core.CarrierData.
Import ListNotations.

Section Grpd.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (eqK : K -> K -> bool) (mm : Multimap.mm_name -> K).

Fixpoint eqb_tys (As Bs : list (Ty K)) : bool := match As, Bs with
  | [], [] => true | A :: As, B :: Bs => eqb_ty K eqK A B && eqb_tys As Bs | _, _ => false end.
(* The grades a signature may carry. A first signature may carry every grade
   of Core/CarrierData.v: the objects with a grade are closed under limits,
   so the free graded object exists. A last signature carries none. trunc n
   would be unsound there: with trunc −2 on the carrier of (Y; X; ι : X → Y), every point
   y : ⊤ → Y would lift to the contractible U, so any two points of any Y would be
   joined by a cell ≡ (StructuresGrpdExamples.v, `trunc_last_refused`). grpd_k was
   accepted there until 2026-12-23, for the old Core(Y) := last(W; e : W → Y; grpd_k of W).
   It is not needed: the new Core(Y) is the last structure ν(X; ι : X → Y; k, k′ : X × I →
   X ⊗ I; k ; can ≡ 1; can ; k′ ≡ 1) of Core/CoreCan.v (`core_with_can`), with plain
   entries, and it is the old core (notes/signature-places.md §3, Corollary;
   notes/k-core-by-classifier.md, Consequence). So the grade of a last carrier is
   refused at every k (StructuresGrpdExamples.v, `grpd_last_refused`). *)
Definition allowed (first : bool) (g : grade) : bool := first.
(* The entries at levels l, l + 1 of E are the datum of an allowed grade at a carrier x of E₀.
   The grade is read from the first entry ([grade_of]); the pair is then compared with
   the computed datum. *)
Definition datum_at first q (E0 E : Ctx K) (l : nat) : bool :=
  match lookup E l, lookup E (S l) with
  | Some A, Some B =>
      match grade_of A with
      | Some g => allowed first g && existsb (fun x => sort_entry q E0 x && eqb_tys [A; B] (datum st cell g (var x) l)) (seq q (len E0 - q))
      | None => false end
  | _, _ => false end.
(* The index displays the data: d_ctx E₀ [] (d_ctx D [] rest), with E₀ the signature
   that Core/Structures.v reads and D the data, in pairs, whose levels go on from E₀'s;
   the signature is E := E₀ ++ D. Nothing is found by shape: a plain index d_ctx E [] rest
   has no data, whatever its last entries are, and each pair of D is checked at its
   place. *)
Fixpoint app_ctx (G D : Ctx K) : Ctx K := match D with empty => G | extend D A => extend (app_ctx G D) A end.
Definition data_ok first q (E0 D : Ctx K) : bool :=
  let n0 := len E0 in let m := len D in
  Nat.ltb 0 m && (Nat.even m && (unbased st eqK mm first q E0 &&
  forallb (fun k => datum_at first q E0 (app_ctx E0 D) (n0 + 2 * k)) (seq 0 (Nat.div2 m)))).
(* A last signature has no data: Core(Y) is now the last structure of Core/CoreCan.v
   (`core_with_can`), with the entries k, k′ and its two cells, so the old grpd_k datum on a
   last carrier is gone (notes/signature-places.md §3, notes/k-core-by-classifier.md). *)
Lemma no_last_data q (E0 D : Ctx K) : data_ok false q E0 D = false.
Proof.
  assert (d : forall l, datum_at false q E0 (app_ctx E0 D) l = false).
  { intros l. unfold datum_at, allowed. destruct (lookup (app_ctx E0 D) l), (lookup (app_ctx E0 D) (S l)); try reflexivity. match goal with |- context [grade_of ?A] => destruct (grade_of A) end; reflexivity. }
  unfold data_ok. destruct (Nat.ltb 0 (len D)) eqn:p; [|reflexivity]. destruct (Nat.even (len D)) eqn:ev; [|reflexivity].
  apply Nat.ltb_lt in p. apply Nat.even_spec in ev as [w ew]. rewrite ew, Nat.div2_double.
  rewrite ew in p. destruct w as [|w]; [exact (False_ind _ (Nat.lt_irrefl 0 p))|].
  replace (forallb _ (seq 0 (S w))) with false; [now rewrite !andb_false_r|].
  symmetry. cbn [seq]. apply andb_false_iff. left. apply d.
Qed.

(* (unit) over a signature E with data, from its prefix E₀ of n0 entries: Core/Structures.v's
   context of h and its lift [τ], with components only at the entries of E₀, since a
   morphism has none at the data (each is a property). The data are at the end, so h's
   component at k is still at len E + (k − q). *)
Definition ucx_d first q (sx : Data K) (E : Ctx K) n0 : Ctx K :=
  let gs := gen_sub st first q sx E in let n := len E in
  let ent k := match lookup E k with
    | Some star => let U := at_head st s_form first q k sx (ids q) in
                   if first then arr star U (var k) else arr star (var k) U
    | Some A => if first then comp_ty st cell eqK mm q E k A gs (ids n) (uh E q) (uh E q) else comp_ty st cell eqK mm q E k A (ids n) gs (uh E q) (uh E q)
    | None => star end in
  fold_left (fun G k => extend G (ent k)) (seq q (n0 - q)) E.
Definition lift_sub_d first q (sx : Data K) (E : Ctx K) n0 : Sub K :=
  let n := len E in
  fold_left (fun s k => sub_extend s (match lookup E k with
      | Some star => at_head st s_lift first q k sx (ids n)
      | _ => at_head st s_lift_cell first q k sx (ids n) end)) (seq q (n0 - q)) (ids n).

Definition grpd_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match ix with
  | d_ctx _ [] (d_ctx _ [] (d_sub _ _)) => st_rows st cell eqK mm b ix
  | d_ctx E0 [] (d_ctx D [] rest) =>
      if data_ok first q E0 D then
        let E := app_ctx E0 D in let n0 := len E0 in let n := len E in
        let gs := gen_sub st first q ix E in
        let U := at_head st s_form first q i ix (ids q) in
        match rest, s_kind b with
        | d_nil, s_form => if sort_entry q E0 i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
        | d_nil, s_gen =>
            match lookup E i with
            | Some A => if op_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A gs)) else None
            | None => None end
        | d_nil, s_lift => if sort_entry q E0 i then
                      Some (mk_row [is_ctx E] E (if first then arr star U (var i) else arr star (var i) U)) else None
        | d_nil, s_lift_cell =>
            match lookup E0 i with
            | Some A =>
                let lift k := at_head st s_lift first q k ix (ids n) in
                let lcell d := at_head st s_lift_cell first q d ix (ids n) in
                if op_entry q E0 i then
                  Some (mk_row [is_ctx E] E
                    (if first then comp_ty st cell eqK mm q E0 i A gs (ids n0) lift lcell
                     else comp_ty st cell eqK mm q E0 i A (ids n0) gs lift lcell))
                else None
            | None => None end
        | _, s_unit | _, s_unit_beta =>
            match framed q E rest with
            | Some (G, g, prem, C) =>
                if Nat.eqb i 0 then
                  let sx := d_ctx E0 [] (d_ctx D [] d_nil) in
                  let L := place E G g (lift_sub_d first q sx E n0) in let C1 := subst_ty C L in
                  match s_kind b with
                  | s_unit => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ucx_d first q sx E n0)) C1) C)
                  | _ => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g E) C1)
                                 (eqv C1 (former (st (mk_st s_unit first q 0)) ix (sub_extend L (var (len G + (n - sub_len g))))) (var (len G + (n - sub_len g)))))
                  end
                else None
            | None => None end
        | _, _ => None end
      else None
  | _ => st_rows st cell eqK mm b ix
  end.

(* The old carrier row [υ]_X ≡ 1, derived from (unit) as in Core/Structures.v's
   `usual_unit`: (unit) at C := ([τ]_X ≡ h_X), with p := refl, at τ := υ and h := 1_υ.
   Here for a signature with data, where h has components only at E₀. *)
Definition usual_unit_d first q i (E0 D : Ctx K) : Tm K :=
  let E := app_ctx E0 D in
  let sx := d_ctx E0 [] (d_ctx D [] d_nil) in let n0 := len E0 in
  let n := len E in let gs := gen_sub st first q sx E in
  let U := at_head st s_form first q i sx (ids q) in
  let AU := if first then arr star U (var i) else arr star (var i) U in
  let C := eqv AU (at_head st s_lift first q i sx (ids n)) (uh E q i) in
  let one_k k := match lookup E k with Some star => one (at_head st s_form first q k sx (ids q)) | _ => subst_tm (one_at st cell eqK mm q E k) gs end in
  let args := fold_left (fun s k => sub_extend s (one_k k)) (seq q (n0 - q)) gs in
  former (st (mk_st s_unit first q 0)) (d_ctx E0 [] (d_ctx D [] (d_ty C d_nil)))
    (sub_extend args (refl_ cell (arr star U U) (at_head st s_lift first q i sx gs))).
End Grpd.
