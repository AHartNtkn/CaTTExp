(* Checks of Core/Products.v in the kernel's table (Core/Kernel.v's
   bare_kernel), which has (prod) as the head [product]. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.StructureNames Core.Structures Core.Products Core.Kernel.
Import ListNotations.

Local Abbreviation name := (head Empty_set).
Local Abbreviation T := bare_kernel.
Local Abbreviation n_rule := (@rule Empty_set).
Local Abbreviation n_st := (@structure Empty_set).
Local Abbreviation n_mm := (@multimap Empty_set).
Local Abbreviation n_pr := (@product Empty_set).
Definition checks G t A := Typing.checks name T 60 G t A.
Definition typed G t := infer name T (check_premises name T 60) G t.

Definition I := unit_obj n_st n_mm.
Definition Top := top_obj (K := name) n_st.
Definition bang := to_top n_st n_mm.
(* the parts: the unit and ⊤ are objects, and ! : I → ⊤ *)
Example parts_typed : (checks empty I star, checks empty Top star, checks empty bang (arr star I Top)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
(* (A1): e : I ≡ ⊤ and d : |e| ≡ ! *)
Definition e0 := former (n_pr (pr_eqv 0)) d_nil sub_empty.
Definition d0 := former (n_pr (pr_cell 0)) d_nil sub_empty.
Example a1_typed : (checks empty e0 (eqv star I Top),
  checks empty d0 (eqv (arr star I Top) (arrow_of n_rule star I Top e0) bang)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
(* refused: other n, until mix(P|Q) is in *)
Example other_n_refused : (typed empty (former (n_pr (pr_eqv 2)) d_nil sub_empty), typed empty (former (n_pr (pr_cell 1)) d_nil sub_empty)) = (None, None).
Proof. vm_compute. reflexivity. Qed.
(* refused: the flipped values. e at ⊤ ≡ I, ! the other way, and d with the wrong ends *)
Example flips_refused : (checks empty e0 (eqv star Top I), checks empty bang (arr star Top I),
  checks empty d0 (eqv (arr star I Top) bang (arrow_of n_rule star I Top e0))) = (false, false, false).
Proof. vm_compute. reflexivity. Qed.
