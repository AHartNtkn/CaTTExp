(* Checks of Core/MultimapStructures.v: the tensor U ⊗ V and the free objects
   ⟦D¹⟧, ⟦D²⟧ as first structures whose operations are multimaps. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.MultimapStructures.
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
Example rec_cell : checks Eten (hd s_lift_cell 2 3 Eten (ids 4))
  (eqv (arr star UV (var 2)) (comp UV ten eta (var 2) rec) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): rec at the universal multimap is the identity *)
Example tensor_unit : checks G2 (hd s_unit 2 2 Eten (ids 2))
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
Example shape1_ends : checks ED1 (hd s_lift_cell 0 1 ED1 (ids 4))
  (eqv (arr star nil_ (var 0)) (comp nil_ D1 src1 (var 0) shape1) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* not the other end: the cell at a is not one at b *)
Example shape1_wrong_end_refused : checks ED1 (hd s_lift_cell 0 1 ED1 (ids 4))
  (eqv (arr star nil_ (var 0)) (comp nil_ D1 tgt1 (var 0) shape1) (var 1)) = false.
Proof. vm_compute. reflexivity. Qed.
Example disk1_unit : checks empty (hd s_unit 0 0 ED1 sub_empty)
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
