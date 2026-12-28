(* Examples of Core/KernelDecidable.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.Multimap Core.StructureNames Core.CheckerComplete Core.RuleDecidable Core.DefinitionsDecidable Core.ConeListsDecidable Core.MultimapDecidable Core.StructuresDecidable Core.ShapeInputs Core.ShapeInputsDecidable Core.Desc Core.Shared Core.Kernel.
From CaTTExp Require Core.ConeLists Core.Products.
Import ListNotations.
From CaTTExp Require Import Core.KernelDecidable.

(* Runs with computed fuel. For m, m' : (X, Y ▸ T) and p : m → m' in the middle gap, refl_p is
   typed at p ≡ p, and not when the gap of p is another one. *)
Definition no_names (a b : Empty_set) : bool := true.
Lemma no_names_sound a b : no_names a b = true -> a = b. Proof. destruct a. Qed.
Section Runs.
Local Notation K := (head Empty_set).
Let H : Ty K := mm_hom multimap [0; 1] 2.
Let B g : Ty K := arrg H (var 3) (var 4) g.
Let G g : Ctx K := extend (extend (extend (stars 3) H) H) (B g).
Let run g g' : bool := kernel_dec no_names no_names_sound [] (G g) (refl_ rule (B g) (var 5)) (eqv (B g') (var 5) (var 5)).
Example middle_gap : (map (fun g => run g g) [0; 1; 2; 3], run 2 0) = ([true; true; true; false], false).
Proof. vm_compute. reflexivity. Qed.
(* The residual A/B := ∀(e : (W, B ▸ A)) over A, B : ⋆, with its evaluation (A/B, B ▸ A) and the
   cell of its lift at one input. The evaluation has no type with the inputs exchanged, and a
   source with the carrier twice is refused. *)
Let two : Ctx K := extend (extend empty star) star.
Let src (ts : list (Tm K)) : Ctx K := extend (extend two star) (arr star (ConeLists.lst multimap ts) (var 0)).
Let E := src [var 2; var 1].
Let at_ b s : Tm K := former (cone_list b) (d_ctx E [] d_nil) s.
Let form := at_ (ConeLists.cl_form 2) (ids 2).
Let ev := at_ (ConeLists.cl_gen 2 0) (ids 2).
Let dec := kernel_dec no_names no_names_sound [].
Let ev_ty ts : Ty K := arr star (ConeLists.lst multimap ts) (var 0).
Let cell_ty : Ty K := eqv (ev_ty [var 2; var 1]) (ConeLists.after multimap rule 1 [var 2] [] [var 1] form (var 0) (at_ (ConeLists.cl_lift 2 1) (ids 4)) ev) (var 3).
Example residual : (dec two form star, dec two ev (ev_ty [form; var 1]), dec E (at_ (ConeLists.cl_cell 2 1 0) (ids 4)) cell_ty) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example residual_refused : (dec two ev (ev_ty [var 1; form]), dec two (former (cone_list (ConeLists.cl_form 2)) (d_ctx (src [var 2; var 2]) [] d_nil) (ids 2)) star) = (false, false).
Proof. vm_compute. reflexivity. Qed.
End Runs.
(* Definitions over the kernel: planar substitution of a map with two inputs into one with one
   input, under a name, and a second name that uses it. The second is refused alone, and
   so is a definition under the name of a former of the kernel. *)
Section Listed_runs.
Local Notation K := (head nat).
Let sound a b : Nat.eqb a b = true -> a = b := proj1 (Nat.eqb_eq a b).
Let graft (body : Tm K) : definition := {| def_arity := psub_arity multimap 0 1 0; def_result := psub_result multimap 0 1 0; def_body := body |}.
Let first := graft (former (multimap (mm_psub 0 1 0)) d_nil (ids 6)).
Let second := graft (former (defined 0) d_nil (ids 6)).
Example named_graft : map (kernel_list_dec Nat.eqb sound) [[(defined 1, second); (defined 0, first)]; [(defined 1, second)]; [(product (Products.pr_eqv 1), first)]] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.
End Listed_runs.
(* Structures: ℕ as the first structure over a parameter P (Core/StructuresExamples.v). Its
   carrier, zero : P → ℕ, the lift, and the cell of the lift at the successor at the type of
   its row. Refused: zero with its ends exchanged, and the cell at the type of the lift. *)
From CaTTExp Require Import Core.StructuresExamples.
Section Structure_runs.
Let dec := kernel_dec no_names no_names_sound [].
Example natural_numbers : (dec P1 U star, dec P1 zero (arr star (var 0) U), dec Enat lift (arr star U (var 1))) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example zero_refused : dec P1 zero (arr star U (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Let at_succ := hd s_lift_cell true 1 3 Enat (ids 4).
Example lift_at_succ : option_map (fun A => (dec Enat at_succ A, dec Enat at_succ (arr star U (var 1)))) (candidate _ T Enat at_succ) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
End Structure_runs.
(* Products, shapes and descent: the first cell of (A1), and its type with the ends exchanged;
   the lift of a map (B ▸ C) to (⟦D⁰⟧, B ▸ C), and at the type of the map; the fibration that descent
   gives along ≡, its first datum, at the type of its row and at ⋆. *)
Section Other_runs.
Local Notation K := (head Empty_set).
Let T := kernel no_names no_names_sound.
Let dec := kernel_dec no_names no_names_sound [].
Let unit_ : Tm K := Products.unit_obj structure multimap. Let top_ : Tm K := Products.top_obj structure.
Let e : Tm K := Products.a1_eqv product.
Example product_runs : (dec empty e (eqv star unit_ top_), dec empty e (eqv star top_ unit_)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Let A01 : Ctx K := alpha_ctx multimap 0 0 1.
Let l : Tm K := lift_tm multimap shape 0 0 1.
Example shape_runs : (dec A01 l (fmap structure multimap 0 0 1), dec A01 l (mty multimap 0 1)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Let G : Ctx K := g_ctx (gluing_of structure rule t_eqv).
Let first_datum : Tm K := symbol structure rule descent t_eqv 0.
Example descent_runs : option_map (fun A => (dec G first_datum A, dec G first_datum star)) (candidate _ T G first_datum) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
End Other_runs.
