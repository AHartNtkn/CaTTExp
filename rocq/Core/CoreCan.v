(* The canonical map can : X ⊗ I → X × I of Core(Y), with I := ⟦D¹⟧, as a term of
   the kernel's table (Core/Kernel.v's bare_kernel), and Core(Y) with both of its
   cells written out:
     Core(Y) := ν(X; ι : X → Y; k, k′ : X × I → X ⊗ I; k ; can ≡ 1; can ; k′ ≡ 1),
   the second cell read on the universal multimap η : ⟪X, I⟫ → X ⊗ I, since X ⊗ I is
   not a source of a last entry (η ; can ; k′ ≡ η, which is can ; k′ ≡ 1 by the uniqueness of
   rec out of X ⊗ I).

   can is the lift of the product X × I (a last structure) at X ⊗ I, at the two maps
     p₁ := rec_⊗ of the (shape) cylinder [1⟨1_X⟩] : (X, I ▸ X) (Core/ShapeInputs.v),
     p₂ := rec_⊗ of ev ∘ ⟪f, I⟫ : (X, I ▸ I),
   where ev : (I/I, I ▸ I) is the evaluation of the residual I/I := ∀(e : (W, I ▸ I))
   (Core/ConeLists.v, in the table since PR 3959), and f : X → I/I is
     X → ⊤ (the lift of ⊤),  ⊤ → unit (|e₀⁻¹| for (A1) e₀ : unit ≡ ⊤, Core/Products.v),
     unit → I/I (rec of the unit μ(Z; z : ( ▸ Z)) at [1_I] : ( ▸ I/I), the lift of 1_I
     on the empty list).
   Nothing here is a new rule: every head is a row of the table. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.MultimapStructures Core.Products Core.Kernel Core.MultimapStructuresExamples.
From CaTTExp Require Core.ConeLists.
Import ListNotations.

Local Abbreviation K := mhead.
Local Abbreviation n_cl := (@cone_list Empty_set).
Local Abbreviation n_pr := (@product Empty_set).
Definition tl_ := ConeLists.lst m_mm.
Definition cl_at b E s : Tm K := former (n_cl b) (d_ctx E [] d_nil) s.
Definition GX := ctx [star].
Definition X : Tm K := var 0.

(* I/I at I := ⟦D¹⟧, its evaluation, and [1_I] : ( ▸ I/I) *)
Definition Eii : Ctx K := ctx [star; arr star (tl_ [var 0; D1]) D1].
Definition II := cl_at (ConeLists.cl_form 0) Eii sub_empty.
Definition ev := cl_at (ConeLists.cl_gen 0 0) Eii sub_empty.
Definition idI : Tm K := coh_ m_rule (ctx [star]) (arr star (var 0) (var 0)) (subs [D1]).
Definition oneI := cl_at (ConeLists.cl_lift 0 0) Eii (subs [idI]).
Example residual_parts : (checks empty II star, checks empty ev (arr star (tl_ [II; D1]) D1), checks empty oneI (arr star (tl_ []) II)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.

(* f : X → ⊤ → unit → I/I *)
Definition Un := unit_obj m_st m_mm.
Definition Top := top_obj (K := K) m_st.
Definition e0 := former (n_pr (pr_eqv 0)) d_nil sub_empty.
Definition e0inv := coh_ m_rule (ctx [star; star; eqv star (var 0) (var 1)]) (eqv star (var 1) (var 0)) (subs [Un; Top; e0]).
Definition top2u := arrow_of m_rule star Top Un e0inv.
Definition x2top : Tm K := former (m_st (mk_st s_lift false 0 0)) (d_ctx (top_sig (K := K)) [] d_nil) (subs [X]).
Definition u2II : Tm K := hd s_lift 0 0 (unit_sig m_mm) (subs [II; oneI]).
Example point_parts : (checks empty e0inv (eqv star Top Un), checks empty top2u (arr star Top Un),
  checks GX x2top (arr star X Top), checks empty u2II (arr star Un II)) = (true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
Definition f := comp X Top x2top II (comp Top Un top2u II u2II).
Example f_typed : checks GX f (arr star X II) = true.
Proof. vm_compute. reflexivity. Qed.

(* the two multimaps (X, I ▸ X) and (X, I ▸ I), and their recs out of X ⊗ I *)
Definition m1 := subst_tm (sh_ 1 1 0) (subs [X; X; one X; one X; unit_ (arr star X X) (one X)]).
Definition m2 := ConeLists.after m_mm m_rule 1 [X] [] [D1] II D1 f ev.
Example multimaps_typed : (checks GX m1 (arr star (tl_ [X; D1]) X), checks GX m2 (arr star (tl_ [X; D1]) D1)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Definition p1 := hd s_lift 2 2 Eten (subs [X; D1; X; m1]).
Definition p2 := hd s_lift 2 2 Eten (subs [X; D1; D1; m2]).
Example projections_typed : (checks GX p1 (arr star (tenAt X D1) X), checks GX p2 (arr star (tenAt X D1) D1)) = (true, true).
Proof. vm_compute. reflexivity. Qed.

(* can : X ⊗ I → X × I *)
Definition can := hl s_lift 2 2 Eprod (subs [X; D1; tenAt X D1; p1; p2]).
Example can_typed : checks GX can (arr star (tenAt X D1) (prodAt X D1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Core(Y) with both cells: Y = 0, X = 1, ι = 2, k = 3, k′ = 4, then k ; can ≡ 1 and
   η ; can ; k′ ≡ η. It is formed, the context of its morphisms is well formed, and its
   lift is typed *)
Definition canX := subst_tm can (subs [var 1]).
Definition XtI := tenAt (var 1) D1.
Definition Ecore2 := ctx [star; star; arr star (var 1) (var 0); arr star XI XtI; arr star XI XtI;
  eqv (arr star XI XI) (comp XI XtI (var 3) XI canX) (one XI);
  eqv (arr star XIl XtI) (comp XIl XtI etaX XtI (comp XtI XI canX XtI (var 4))) etaX].
Example core_with_can : checks (ctx [star]) (hl s_form 1 1 Ecore2 (ids 1)) star = true /\ ncx_ok 1 Ecore2 7 = true /\
  checks Ecore2 (hl s_lift 1 1 Ecore2 (ids 7)) (arr star (var 1) (hl s_form 1 1 Ecore2 (ids 1))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Core(Y)'s own entries, by (gen): ι : Core(Y) → Y, and k, k′ : C × I → C ⊗ I at C := Core(Y)
   with k ; can ≡ 1 and η ; can ; k′ ≡ η, can taken at C. So Core(Y) carries the entries of
   its own signature. Only these entries are checked here; that Core(Y) is a groupoid, and the
   old core, is the argument on paper of notes/signature-places.md §3 (Corollary), which is why
   the grpd_k datum on a last carrier is gone (Core/StructuresGrpd.v, `no_last_data`). *)
Definition CoreC := hl s_form 1 1 Ecore2 (ids 1).
Definition cgen j := hl s_gen 1 j Ecore2 (ids 1).
Definition canC := subst_tm can (subs [CoreC]).
Definition CI := prodAt CoreC D1.
Definition CtI := tenAt CoreC D1.
Definition Cl := former (m_mm (mm_list 0)) d_nil (subs [CoreC; D1]).
Definition etaC := hd s_gen 2 3 Eten (subs [CoreC; D1]).
Example core_entries :
  (checks (ctx [star]) (cgen 2) (arr star CoreC (var 0)),
   checks (ctx [star]) (cgen 3) (arr star CI CtI),
   checks (ctx [star]) (cgen 4) (arr star CI CtI),
   checks (ctx [star]) (cgen 5) (eqv (arr star CI CI) (comp CI CtI (cgen 3) CI canC) (one CI)),
   checks (ctx [star]) (cgen 6) (eqv (arr star Cl CtI) (comp Cl CtI etaC CtI (comp CtI CI canC CtI (cgen 4))) etaC))
  = (true, true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
