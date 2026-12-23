(* Checks of Core/MultimapStructures.v: the tensor U ⊗ V and the free objects
   ⟦D¹⟧, ⟦D²⟧ as first structures whose operations are multimaps; (shape)
   with inputs beside the shape (Core/ShapeInputs.v); points put into the
   inputs of a multimap. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.MultimapStructures Core.Kernel.
Import ListNotations.

Local Abbreviation K := mhead.
Local Abbreviation T := mtable.
Definition checks G t A := Typing.checks K T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx K T G * ok_tm K T G t A.
Proof. apply checks_sound. Qed.
Definition ctx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition subs (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Abbreviation comp := (@comp K).
Definition lst vs : Tm K := objlist m_mm vs.
Definition mh vs z : Ty K := arr star (lst vs) (var z).
Definition hd k q i E s : Tm K := former (m_st (mk_st k true q i)) (d_ctx E [] d_nil) s.
Definition one (a : Tm K) : Tm K := unit_ star a.

(* ---- U ⊗ V := μ(X; m : (U, V ▸ X)), over Γ = (U, V) ---- *)
Definition Eten := ctx [star; star; star; mh [0; 1] 2].
Definition G2 := ctx [star; star].
Definition UV := lst [0; 1].
Definition ten := hd s_form 2 2 Eten (ids 2).
Definition eta := hd s_gen 2 3 Eten (ids 2).
Example tensor_formed : checks G2 ten star = true.
Proof. vm_compute. reflexivity. Qed.
(* the universal multimap m : (U, V ▸ U ⊗ V) *)
Example eta_typed : checks G2 eta (arr star UV ten) = true.
Proof. vm_compute. reflexivity. Qed.
(* At a multimap σ : (U, V ▸ A) (context U, V, A, σ): rec_σ : U ⊗ V → A and m ; rec_σ ≡ σ *)
Definition rec := hd s_lift 2 2 Eten (ids 4).
Example rec_typed : checks Eten rec (arr star ten (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example rec_cell : checks Eten (usual_lift_cell m_st m_rule bare_same true 2 3 (d_ctx Eten [] d_nil))
  (eqv (arr star UV (var 2)) (comp UV ten eta (var 2) rec) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): rec at the universal multimap is the identity *)
Example tensor_unit : checks G2 (usual_unit m_st m_rule bare_same true 2 2 (d_ctx Eten [] d_nil))
  (eqv (arr star ten ten) (hd s_lift 2 2 Eten (subs [var 0; var 1; ten; eta])) (one ten)) = true.
Proof. vm_compute. reflexivity. Qed.
(* A multimap with a carrier among several sources is not in the fragment: (X, X ▸ X) *)
Definition Emon := ctx [star; mh [0; 0] 0].
(* nor the multimap with its inputs swapped, (V, U ▸ X) *)
Example eta_swapped_refused : checks G2 eta (arr star (lst [1; 0]) ten) = false.
Proof. vm_compute. reflexivity. Qed.
Example monoid_refused : checks empty (hd s_form 0 0 Emon sub_empty) star = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- ⟦D¹⟧ := μ(X; a, b : ( ▸ X); f : a → b) ---- *)
Definition nil_ := lst [].
Definition ED1 := ctx [star; mh [] 0; mh [] 0; arr (mh [] 0) (var 1) (var 2)].
Definition D1 := hd s_form 0 0 ED1 sub_empty.
Definition src1 := hd s_gen 0 1 ED1 sub_empty.
Definition tgt1 := hd s_gen 0 2 ED1 sub_empty.
Example disk1_formed : checks empty D1 star = true.
Proof. vm_compute. reflexivity. Qed.
(* its points are nullary multimaps and its generic arrow is an arrow between them *)
Example disk1_cell : checks empty (hd s_gen 0 3 ED1 sub_empty) (arr (arr star nil_ D1) src1 tgt1) = true.
Proof. vm_compute. reflexivity. Qed.
(* (shape) with no other inputs: an arrow α : a → b between ( ▸ A) is a map ⟦D¹⟧ → A,
   with [α]|_{D¹} ≡ α, here at the arrow (context A, a, b, α = 0 … 3) *)
Definition shape1 := hd s_lift 0 0 ED1 (ids 4).
Example shape1_typed : checks ED1 shape1 (arr star D1 (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example shape1_ends : checks ED1 (usual_lift_cell m_st m_rule bare_same true 0 1 (d_ctx ED1 [] d_nil))
  (eqv (arr star nil_ (var 0)) (comp nil_ D1 src1 (var 0) shape1) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* not the other end: the cell at a is not one at b *)
Example shape1_wrong_end_refused : checks ED1 (hd s_lift_cell 0 1 ED1 (ids 4))
  (eqv (arr star nil_ (var 0)) (comp nil_ D1 tgt1 (var 0) shape1) (var 1)) = false.
Proof. vm_compute. reflexivity. Qed.
Example disk1_unit : checks empty (usual_unit m_st m_rule bare_same true 0 0 (d_ctx ED1 [] d_nil))
  (eqv (arr star D1 D1) (hd s_lift 0 0 ED1 (subs [D1; src1; tgt1; hd s_gen 0 3 ED1 sub_empty])) (one D1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- ⟦D²⟧ := μ(X; a, b : ( ▸ X); f, g : a → b; α : f → g) ---- *)
Definition ED2 := ctx [star; mh [] 0; mh [] 0; arr (mh [] 0) (var 1) (var 2); arr (mh [] 0) (var 1) (var 2);
  arr (arr (mh [] 0) (var 1) (var 2)) (var 3) (var 4)].
Definition D2 := hd s_form 0 0 ED2 sub_empty.
Example disk2_formed : checks empty D2 star = true.
Proof. vm_compute. reflexivity. Qed.
Example disk2_cell : checks empty (hd s_gen 0 5 ED2 sub_empty)
  (arr (arr (arr star nil_ D2) (hd s_gen 0 1 ED2 sub_empty) (hd s_gen 0 2 ED2 sub_empty))
       (hd s_gen 0 3 ED2 sub_empty) (hd s_gen 0 4 ED2 sub_empty)) = true.
Proof. vm_compute. reflexivity. Qed.
Example shape2_typed : checks ED2 (hd s_lift 0 0 ED2 (ids 6)) (arr star D2 (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- (shape) with inputs beside the shape (Core/ShapeInputs.v) ---- *)
Definition sh_ k a c := former (m_sh (sh_lift k a c)) d_nil (ids (len (alpha_ctx m_mm k a c))).
Definition shc k a c e := former (m_sh (sh_cell k a c e)) d_nil (ids (len (alpha_ctx m_mm k a c))).
Definition actx k a c := alpha_ctx m_mm k a c.
(* k = 0: α : (X, Y ▸ A) gives [α] : (X, ⟦D⁰⟧, Y ▸ A), with [α] ∘ ⟪X, a, Y⟫ ≡ α *)
Example shape0_lift : checks (actx 0 1 1) (sh_ 0 1 1) (fmap m_st m_mm 0 1 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example shape0_cell : checks (actx 0 1 1) (shc 0 1 1 0)
  (kappa_ty m_st m_mm m_rule 0 1 1 (sh_ 0 1 1) 0 []) = true.
Proof. vm_compute. reflexivity. Qed.
(* the type of that cell, written out: X Y A = 0 1 2, α = 3 *)
Example shape0_cell_type : kappa_ty m_st m_mm m_rule 0 1 1 (sh_ 0 1 1) 0 [] =
  eqv (arr star (lst [0; 1]) (var 2))
      (coh_ m_rule (tree_ctx m_mm 1 1 0) (restr_ty m_mm 1 1)
         (subs [var 0; disk m_st m_mm 0; var 1; var 2; sh_ 0 1 1; dgen m_st m_mm 0 1])) (var 3).
Proof. reflexivity. Qed.
(* k = 1, on both sides and with no input on the right; α and its boundary stand in
   the gap after X⃗ (ShapeInputs.gap_after), the first gap at a = 0 and a middle gap at
   a, c ≥ 1 *)
Example shape1_sides : forall a c, In (a, c) [(1, 1); (1, 0); (0, 2); (2, 1); (1, 2)] ->
  checks (actx 1 a c) (sh_ 1 a c) (fmap m_st m_mm 1 a c) = true /\
  forallb (fun e => checks (actx 1 a c) (shc 1 a c e)
                      (kappa_ty m_st m_mm m_rule 1 a c (sh_ 1 a c) e (map (shc 1 a c) (seq 0 e)))) [0; 1; 2] = true.
Proof. intros a c [e|[e|[e|[e|[e|[]]]]]]; injection e as <- <-; split; vm_compute; reflexivity. Qed.
(* α in the last gap is not an α of (shape) with an input after the disk: at c = 1 the
   lift is refused at it (the context is well formed) *)
Definition last_actx a c k : Ctx K := cx (repeat star (S (a + c)) ++ globe (mty m_mm a c) 0 (S (a + c)) k).
Example last_gap_context : forall k, In k [1; 2] -> check_ctx K T (check_premises K T 60) (last_actx 1 1 k) = true.
Proof. intros k [<-|[<-|[]]]; vm_compute; reflexivity. Qed.
Example last_gap_refused : forall k, In k [1; 2] ->
  checks (last_actx 1 1 k) (former (m_sh (sh_lift k 1 1)) d_nil (ids (len (last_actx 1 1 k)))) (fmap m_st m_mm k 1 1) = false.
Proof. intros k [<-|[<-|[]]]; vm_compute; reflexivity. Qed.
(* k = 2: every cell of the globe, moved along the cells at its boundary *)
Example shape2_cells : forall a c, In (a, c) [(1, 0); (2, 0)] ->
  checks (actx 2 a c) (sh_ 2 a c) (fmap m_st m_mm 2 a c) = true /\
  forallb (fun e => checks (actx 2 a c) (shc 2 a c e)
                      (kappa_ty m_st m_mm m_rule 2 a c (sh_ 2 a c) e (map (shc 2 a c) (seq 0 e)))) (seq 0 5) = true.
Proof. intros a c [e|[e|[]]]; injection e as <- <-; split; vm_compute; reflexivity. Qed.
(* In another gap (c ≥ 1) the cells below the top are accepted, and the top cell is
   refused: its move, at level 2 over maps with an input after the gap, is a coherence
   over cells of type ≡ in that gap, which neither contraction (last gap only) nor the
   input word (it does not read a coherence with cells inside a type) accepts yet
   (open-issues S127) *)
Example shape2_other_gap : forall a c, In (a, c) [(1, 1); (0, 1)] ->
  checks (actx 2 a c) (sh_ 2 a c) (fmap m_st m_mm 2 a c) = true /\
  map (fun e => checks (actx 2 a c) (shc 2 a c e)
                      (kappa_ty m_st m_mm m_rule 2 a c (sh_ 2 a c) e (map (shc 2 a c) (seq 0 e)))) (seq 0 5) = [true; true; true; true; false].
Proof. intros a c [e|[e|[]]]; injection e as <- <-; split; vm_compute; reflexivity. Qed.
(* k = 3 waits on Structures.v: the globe of dimension 3 in ( ▸ X) has a cell of
   dimension 4, which its signature fragment does not have, so ⟦D³⟧ is not formed *)
Example disk3_not_formed_yet : checks empty (disk m_st m_mm 3) star = false.
Proof. vm_compute. reflexivity. Qed.
(* There is no cell past the last one *)
Example shape1_no_fourth : checks (actx 1 1 1) (shc 1 1 1 3) star = false.
Proof. vm_compute. reflexivity. Qed.
(* At k = 2 the top cell's κ is not the one at a lower cell: the move is checked *)
Example shape2_wrong_move_refused : checks (actx 2 1 0) (shc 2 1 0 4)
  (kappa_ty m_st m_mm m_rule 2 1 0 (sh_ 2 1 0) 4 (map (shc 2 1 0) [1; 0; 3; 2])) = false.
Proof. vm_compute. reflexivity. Qed.
(* (unit) at k = 1, a = c = 1, with C := f ≡ [α]: any f with cells κ is ≡ [α],
   from refl at [α]. The context: X Y A u v α (0 … 5), f (6), κ (7, 8, 9). *)
Definition uctx := unit_ctx m_st m_mm m_rule 1 1 1.
Definition Cu : Ty K := eqv (fmap m_st m_mm 1 1 1) (var 6) (sh_ 1 1 1).
Definition Cu1 := subst_ty Cu (lift_sub m_mm m_sh 1 1 1).
Example unit_ctx_ok : check_ctx K T (check_premises K T 60) uctx = true.
Proof. vm_compute. reflexivity. Qed.
Example unique_lift : checks (extend uctx Cu1) (former (m_sh (sh_unit 1 1 1)) (d_ty Cu d_nil) (ids 11)) Cu = true.
Proof. vm_compute. reflexivity. Qed.
Example unique_lift_refl : checks (actx 1 1 1)
  (former (m_sh (sh_unit 1 1 1)) (d_ty Cu d_nil) (sub_extend (lift_sub m_mm m_sh 1 1 1) (refl_ m_rule (fmap m_st m_mm 1 1 1) (sh_ 1 1 1)))) 
  (subst_ty Cu (lift_sub m_mm m_sh 1 1 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit-β) *)
Example unit_beta_typed : checks (extend (actx 1 1 1) Cu1) (former (m_sh (sh_unit_beta 1 1 1)) (d_ty Cu d_nil) (ids 7))
  (eqv Cu1 (former (m_sh (sh_unit 1 1 1)) (d_ty Cu d_nil) (sub_extend (lift_sub m_mm m_sh 1 1 1) (var 6))) (var 6)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit) at a C that is not a type over the context is refused *)
Example unit_bad_C_refused : checks (extend uctx Cu1) (former (m_sh (sh_unit 1 1 1)) (d_ty (eqv star (var 6) (var 0)) d_nil) (ids 11)) (eqv star (var 6) (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- Points put into the inputs of a multimap: m[a, b] : ( ▸ T) ----
   The coherence over the tree with m : (x, y ▸ T) at the root and the nullary
   a : ( ▸ x), b : ( ▸ y) as leaves, at x = y = ⟦D¹⟧ and a = the source point,
   b = the target point. Context: T (0), m : (⟦D¹⟧, ⟦D¹⟧ ▸ T) (1). *)
Definition Pm : Ctx K := ctx [star; star; star; mh [0; 1] 2; mh [] 0; mh [] 1].
Definition Gm : Ctx K := ctx [star; arr star (former (m_mm (mm_list 0)) d_nil (subs [D1; D1])) (var 0)].
Definition m_ab : Tm K := coh_ m_rule Pm (mh [] 2) (subs [D1; D1; var 0; var 1; src1; tgt1]).
Example points_into_inputs : checks Gm m_ab (arr star nil_ (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
(* with both inputs filled, an input left in the type is refused *)
Example points_wrong_type_refused : checks Gm m_ab (arr star (lst [0]) (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.

(* (unit) and (unit-β) at k = 0 and k = 2, at C := f ≡ [α]; k = 2 with no input after
   the disk (in another gap its top κ is refused, above) *)
Definition Cuk k a c : Ty K := eqv (fmap m_st m_mm k a c) (var (len (actx k a c))) (sh_ k a c).
Example unique_lift_k : forallb (fun '(k, a, c) =>
  let U := unit_ctx m_st m_mm m_rule k a c in let C1 := subst_ty (Cuk k a c) (lift_sub m_mm m_sh k a c) in
  checks (extend U C1) (former (m_sh (sh_unit k a c)) (d_ty (Cuk k a c) d_nil) (ids (S (len U)))) (Cuk k a c) &&
  checks (extend (actx k a c) C1) (former (m_sh (sh_unit_beta k a c)) (d_ty (Cuk k a c) d_nil) (ids (S (len (actx k a c)))))
    (eqv C1 (former (m_sh (sh_unit k a c)) (d_ty (Cuk k a c) d_nil) (sub_extend (lift_sub m_mm m_sh k a c) (var (len (actx k a c))))) (var (len (actx k a c))))) [(0, 1, 1); (2, 1, 0)] = true.
Proof. vm_compute. reflexivity. Qed.
