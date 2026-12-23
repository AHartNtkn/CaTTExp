(* (fill), assumption 10 (spec/kernel-summary.md §8; S137), as rows of a table over the kernel's:
     (fill)  X, Y : ⋆,  f : X → Y,  i : Inv(Im(gap(Cube(f))) → Lifts(Cube(f)))   ⟹   Inv(f)
   Inv(t) for t : a → b is the pair c : a ≡ b, d : |c| ≡ t, so (fill) is two operation symbols, fill_c
   and fill_d, with one arity, and the type of fill_d mentions fill_c. An operation symbol is a row with no
   premises other than its arity and its result, and Typing.v checks both wherever it is used.

   The table is the kernel's table (Core/Kernel.v), where the names of `defined` are the eight symbols below.
   Cube, Lifts, gap, ℕ and the spheres are the kernel's own terms (Core/FillFormers.v, Core/FillGap.v),
   read in the larger table by [in_tm], which changes nothing but the type of names.

   One former is a stand-in, the image
     Im(a) := μ(M over H; η : G → M over a; t : pr₁ ≡ pr₂ : M ×_H M → M over H),   a : G → H.
   Core/Structures.v does not take the source M ×_H M, a pullback with the carrier twice (port item N16;
   Img needs the same). So Im's entries (form) and (gen) are symbols of their own, im_rows, with the types
   that this signature gives them, over the kernel's real pullback. Its (lift), (unit) and (nat) are not here.
   What is derived in Core/FillCubes.v uses the entries only, so it holds for the real Im too. But without
   Im's (lift) and (unit) the premise of (fill) can hardly be proved for maps other than those whose gap map
   has a section, so the rule here is weaker in use than the sheet's (S138).

   Not here: a validity test beyond typing, soundness (argument level, S137), and D. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.Equations.
From CaTTExp Require Core.MultimapStructures Core.FillFormers Core.FillGap.
Import ListNotations.

Inductive im_name := im_form | im_to | im_eta | im_eta_over | im_join | im_join_over.
Inductive fill_name := im_ (k : im_name) | fill_c | fill_d.
Definition fill_eqb (a b : fill_name) : bool := match a, b with
  | im_ im_form, im_ im_form | im_ im_to, im_ im_to | im_ im_eta, im_ im_eta | im_ im_eta_over, im_ im_eta_over
  | im_ im_join, im_ im_join | im_ im_join_over, im_ im_join_over | fill_c, fill_c | fill_d, fill_d => true | _, _ => false end.
Lemma fill_eqb_sound a b : fill_eqb a b = true -> a = b.
Proof. destruct a as [[]| |], b as [[]| |]; cbn; congruence. Qed.

Definition K := head fill_name.
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Local Notation cell := (@rule fill_name). Local Notation st := (@structure fill_name).
Local Notation path := (path cell). Local Notation turn := (turn cell). Local Notation pre_ := (pre_ cell). Local Notation post_ := (post_ cell).
Local Notation assoc := (assoc cell). Local Notation one_l := (one_l cell). Local Notation one_r := (one_r cell).
Definition ctx (As : list (Ty K)) : Ctx K := ctx_of As.

(* The kernel's terms, read in the larger table *)
Definition into (k : head Empty_set) : K := match k with
  | rule c => rule c | multimap c => multimap c | structure c => structure c | descent c => descent c
  | shape c => shape c | product c => product c | cone_list c => cone_list c | defined n => match n with end end.
Fixpoint in_ty (A : Ty (head Empty_set)) : Ty K := match A with
  | star => star | arrg B t u g => arrg (in_ty B) (in_tm t) (in_tm u) g | eqv B t u => eqv (in_ty B) (in_tm t) (in_tm u) end
with in_tm (t : Core.Syntax.Tm (head Empty_set)) : Tm := match t with
  | var i => var i | coh D A s => coh (in_ctx D) (in_ty A) (in_sub s) | former k ix s => former (into k) (in_data ix) (in_sub s) end
with in_ctx (G : Ctx (head Empty_set)) : Ctx K := match G with empty => empty | extend G A => extend (in_ctx G) (in_ty A) end
with in_sub (s : Sub (head Empty_set)) : Sub K := match s with sub_empty => sub_empty | sub_extend s t => sub_extend (in_sub s) (in_tm t) end
with in_data (d : Data (head Empty_set)) : Data K := match d with
  | d_nil => d_nil | d_ctx G l d => d_ctx (in_ctx G) l (in_data d) | d_ty A d => d_ty (in_ty A) (in_data d)
  | d_tm t d => d_tm (in_tm t) (in_data d) | d_sub s d => d_sub (in_sub s) (in_data d) end.

(* ---- Im(a) := μ(M over H; η : G → M over a; t : pr₁ ≡ pr₂ : M ×_H M → M over H), over G = 0, H = 1, a = 2 ---- *)
Definition im (k : im_name) (G H a : Tm) : Tm := former (defined (im_ k)) d_nil (subs [G; H; a]).
Definition Im := im im_form.
Definition to_ G H a := mp (Im G H a) H (im im_to G H a).
Definition im_rows (k : im_name) : row K :=
  let G := v 0 in let H := v 1 in let a := v 2 in let I := Im G H a in let t := im im_to G H a in
  let P := pull st I H t I t in
  let up := p_up st I H t I t in let down := p_down st I H t I t in
  {| premises := []; arity := ctx [star; star; ob 0 1];
     result := match k with
       | im_form => star
       | im_to => hom I H
       | im_eta => hom G I
       | im_eta_over => eqv (hom G H) (comp G I (im im_eta G H a) H t) a
       | im_join => eqv (hom P I) up down
       | im_join_over => let e := post_ (eqn P I up down (im im_join G H a)) (to_ G H a) in
           eqv (eq_ty e) (pf e) (p_cell st I H t I t) end |}.

(* ---- (fill) ---- *)
Definition bar_ (x y c : Tm) : Tm := arrow_of cell star x y c.
Definition of_map (t : Core.Syntax.Tm (head Empty_set)) (X Y f : Tm) : Tm := subst_tm (in_tm t) (subs [X; Y; f]).
Definition CX := in_tm (FillFormers.Cube (var 0)). Definition CY := in_tm (FillFormers.Cube (var 1)).
Definition Cf := in_tm (FillFormers.Cubef (var 0) (var 1) (var 2)).
(* S, ℕ, p : S → ℕ *)
Definition SN : list Tm := map in_tm [FillFormers.Sph FillFormers.NN FillFormers.suc; FillFormers.NN; FillFormers.pS FillFormers.NN FillFormers.suc].
(* Lifts(g), G × ℕ and gap(g), for g : G → H *)
Definition at_g (t : Core.Syntax.Tm (head Empty_set)) (G H g : Tm) : Tm := subst_tm (in_tm t) (subs (SN ++ [G; H; v 0; g])).
Definition Lifts := at_g FillGap.L. Definition GN := at_g FillGap.GN. Definition gap := at_g FillGap.gap.
Definition ImG G H g := Im (GN G H g) (Lifts G H g) (gap G H g).
Definition toG G H g := im im_to (GN G H g) (Lifts G H g) (gap G H g).
Definition fill_arity : Ctx K := let I := ImG CX CY Cf in let L := Lifts CX CY Cf in
  ctx [star; star; ob 0 1; eqv star I L; eqv (hom I L) (bar_ I L (v 3)) (toG CX CY Cf)].
Definition fill_at (k : fill_name) (l : list Tm) : Tm := former (defined k) d_nil (subs l).
Definition fill_rows (k : fill_name) : option (row K) := match k with
  | im_ k => Some (im_rows k)
  | fill_c => Some {| premises := []; arity := fill_arity; result := eqv star (v 0) (v 1) |}
  | fill_d => Some {| premises := []; arity := fill_arity; result := eqv (ob 0 1) (bar_ (v 0) (v 1) (fill_at fill_c (map v (seq 0 5)))) (v 2) |} end.
Definition base := kernel fill_eqb fill_eqb_sound.
Definition T : table K := {|
  term_rows := fun k ix => match k, ix with defined k, d_nil => fill_rows k | defined _, _ => None | _, _ => term_rows K base k ix end;
  same_name := same_name K base; same_name_sound := same_name_sound K base; pasting := pasting K base;
  coherence_case := coherence_case K base; operation_case := operation_case K base; width := width K base;
  width_subst := width_subst K base; width_former := width_former K base |}.
Definition checks (G : Ctx K) t A := Typing.checks K T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx K T G * ok_tm K T G t A.
Proof. exact (checks_sound K T 60 G t A). Qed.
Definition ctx_ok (G : Ctx K) := check_ctx K T (check_premises K T 60) G.
Definition v5 := map v (seq 0 5).
Example im_ok : forallb (fun k => match fill_rows (im_ k) with Some r => checks (arity r) (im k (v 0) (v 1) (v 2)) (result r) | None => false end)
  [im_form; im_to; im_eta; im_eta_over; im_join; im_join_over] = true.
Proof. vm_compute. reflexivity. Qed.
Example fill_c_ok : checks fill_arity (fill_at fill_c v5) (eqv star (v 0) (v 1)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example fill_d_ok : checks fill_arity (fill_at fill_d v5) (eqv (ob 0 1) (bar_ (v 0) (v 1) (fill_at fill_c v5)) (v 2)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
