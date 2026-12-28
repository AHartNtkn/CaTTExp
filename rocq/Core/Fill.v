(* (fill), assumption 10 (spec/kernel-summary.md §8; S137), in the kernel's table (Core/Kernel.v, the
   family `filling`; the rows and the terms are in Core/FillRows.v):
     (fill)  X, Y : ⋆,  f : X → Y,  i : Inv(Im(gap(Cube(f))) → Lifts(Cube(f)))   ⟹   Inv(f)
   Its two symbols are typed at their arity ([fill_c_ok], [fill_d_ok]), and the image
     Im(a) := μ(M over H; η : G → M over a; t : pr₁ ≡ pr₂ : M ×_H M → M over H),   a : G → H,
   has its entries, of the types that are read off below ([im_ok]; its lift is in Core/ImageSource.v).
   Not here: a validity test beyond typing, soundness (argument level, S137), and D. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.EquationCells.
From CaTTExp Require Core.FillRows Core.FillFormers.
Import ListNotations.

Abbreviation fill_c := FillRows.fill_c. Abbreviation fill_d := FillRows.fill_d.
Definition K := head Empty_set.
Definition T : table K := bare_kernel.
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Local Notation cell := (@rule Empty_set). Local Notation st := (@structure Empty_set).
Definition ctx (As : list (Ty K)) : Ctx K := ctx_of As.
Local Abbreviation all f := (f st cell (@multimap Empty_set) (@shape Empty_set) (@product Empty_set) (@cone_list Empty_set)).

(* ---- Im(a), over G = 0, H = 1, a = 2 ---- *)
Inductive im_name := im_form | im_to | im_eta | im_eta_over | im_join | im_join_over.
Definition im_entry (k : im_name) : nat := match k with im_form => 3 | im_to => 4 | im_eta => 5 | im_eta_over => 6 | im_join => 7 | im_join_over => 8 end.
Definition im (k : im_name) (G H a : Tm) : Tm := FillRows.im st cell (im_entry k) G H a.
Definition Im := im im_form.
Definition to_ G H a := mp (Im G H a) H (im im_to G H a).
Definition im_arity : Ctx K := ctx [star; star; ob 0 1].
Definition im_type (k : im_name) : Ty K :=
  let G := v 0 in let H := v 1 in let a := v 2 in let I := Im G H a in let t := im im_to G H a in
  let P := pull st I H t I t in
  let up := p_up st I H t I t in let down := p_down st I H t I t in
  match k with
  | im_form => star
  | im_to => hom I H
  | im_eta => hom G I
  | im_eta_over => eqv (hom G H) (comp G I (im im_eta G H a) H t) a
  | im_join => eqv (hom P I) up down
  | im_join_over => eqv (eqv (hom P H) (comp P I up H t) (comp P I down H t))
      (whisk_at cell false [false] [P; I; H; t] [(up, down)] (im im_join G H a)) (p_cell st I H t I t) end.

(* ---- (fill) ---- *)
Definition bar_ (x y c : Tm) : Tm := arrow_of cell star x y c.
Definition CX := FillFormers.Cube (v 0). Definition CY := FillFormers.Cube (v 1). Definition Cf := FillFormers.Cubef (v 0) (v 1) (v 2).
(* S, ℕ, p : S → ℕ *)
Definition SN : list Tm := [FillFormers.Sph; FillFormers.NN; FillFormers.pS].
(* Lifts(g), G × ℕ, gap(g) and the map Im(gap(g)) → Lifts(g), for g : G → H *)
Definition Lifts := FillRows.Lifts st cell. Definition GN := FillRows.GN st. Definition gap := FillRows.gap st cell.
Definition ImG := FillRows.ImG st cell. Definition toG := FillRows.toG st cell.
Definition fill_arity : Ctx K := all (@FillRows.fill_arity K).
Definition fill_at := FillRows.fill_at (@filling Empty_set).
Definition checks (G : Ctx K) t A := Typing.checks K T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx K T G * ok_tm K T G t A.
Proof. exact (checks_sound K T 60 G t A). Qed.
Definition ctx_ok (G : Ctx K) := check_ctx K T (check_premises K T 60) G.
Definition v5 := map v (seq 0 5).
Example im_ok : forallb (fun k => checks im_arity (im k (v 0) (v 1) (v 2)) (im_type k))
  [im_form; im_to; im_eta; im_eta_over; im_join; im_join_over] = true.
Proof. vm_compute. reflexivity. Qed.
Example fill_c_ok : checks fill_arity (fill_at fill_c v5) (eqv star (v 0) (v 1)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example fill_d_ok : checks fill_arity (fill_at fill_d v5) (eqv (ob 0 1) (bar_ (v 0) (v 1) (fill_at fill_c v5)) (v 2)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
