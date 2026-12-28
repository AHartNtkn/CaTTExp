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
Example rec_cell : checks Eten (usual_lift_cell m_st m_rule bare_same Kernel.multimap true 2 3 (d_ctx Eten [] d_nil))
  (eqv (arr star UV (var 2)) (comp UV ten eta (var 2) rec) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): rec at the universal multimap is the identity *)
Example tensor_unit : checks G2 (usual_unit m_st m_rule bare_same Kernel.multimap true 2 2 (d_ctx Eten [] d_nil))
  (eqv (arr star ten ten) (hd s_lift 2 2 Eten (subs [var 0; var 1; ten; eta])) (one ten)) = true.
Proof. vm_compute. reflexivity. Qed.
(* the multimap with its inputs swapped, (V, U ▸ X), is not η *)
Example eta_swapped_refused : checks G2 eta (arr star (lst [1; 0]) ten) = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- A carrier among several sources: μ(X; m : (X, X ▸ X)) ----
   The list source ⟪X, X⟫ is read place by place (Structures.v, [list_parts]). *)
Definition Emon := ctx [star; mh [0; 0] 0].
Definition Mon := hd s_form 0 0 Emon sub_empty.
Definition mon_m := hd s_gen 0 1 Emon sub_empty.
Definition MM := former (m_mm (mm_list 0)) d_nil (subs [Mon; Mon]).
Example monoid_formed : checks empty Mon star = true.
Proof. vm_compute. reflexivity. Qed.
Example monoid_m_typed : checks empty mon_m (arr star MM Mon) = true.
Proof. vm_compute. reflexivity. Qed.
(* at σ : (A, A ▸ A) (context A, σ): rec_σ : μ → A *)
Definition mrec := hd s_lift 0 0 Emon (ids 2).
Example monoid_rec_typed : checks Emon mrec (arr star Mon (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
(* The cell of (lift) at m, (S(1) ; m)⟨rec⟩ ≡ S(rec) ; σ. Its right end is σ ∘ (rec, rec):
   rec put by planar substitution (mm_psub) into the first place of σ and then into the
   second. [monoid_cell_end] checks that the row's type has that end. *)
Definition psub2 i cur Z f g := psub_at m_mm i 2 cur [Mon; Mon] Z f g.
Definition rec_rec := psub2 1 [Mon; var 0] (var 0) (psub2 0 [var 0; var 0] (var 0) (var 1) mrec) mrec.
Definition mcell_row := st_rows m_st m_rule bare_same Kernel.multimap (mk_st s_lift_cell true 0 1) (d_ctx Emon [] d_nil).
Example monoid_cell_end : match mcell_row with
  | Some r => match result r with eqv B _ b => eqb_ty K bare_same B (arr star MM (var 0)) && eqb_tm K bare_same b rec_rec | _ => false end
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
(* The cell in its usual form, m ; rec ≡ (rec, rec) ; σ, derived at the list source: S(1) ; m
   is m with 1 in both places, ≡ m by a planar coherence (Structures.v, [list_unit]). It is
   not the raw cell of (lift), so the planar substitutions are typed in a cell that is not
   the row's *)
Definition mcell := usual_lift_cell m_st m_rule bare_same Kernel.multimap true 0 1 (d_ctx Emon [] d_nil).
Definition musual a := eqv (arr star MM (var 0)) (comp MM Mon mon_m (var 0) mrec) a.
Example monoid_cell : checks Emon mcell (musual rec_rec) = true.
Proof. vm_compute. reflexivity. Qed.
Example monoid_cell_not_raw : match mcell_row with
  | Some r => checks Emon mcell (result r) | None => true end = false.
Proof. vm_compute. reflexivity. Qed.
(* Controls. With rec put into the first place only, the right end is not even a map of the
   type. With rec put into the second place first and then into the first, it is (a type),
   but not the cell's: the right end is the composite in the order of [lpre] *)
Example monoid_one_place_refused : checks Emon mcell (musual (psub2 0 [var 0; var 0] (var 0) (var 1) mrec)) = false.
Proof. vm_compute. reflexivity. Qed.
Definition rec_rec_back := psub2 0 [var 0; Mon] (var 0) (psub2 1 [var 0; var 0] (var 0) (var 1) mrec) mrec.
Example monoid_other_order_refused :
  check_ty K T (check_premises K T 60) Emon (musual rec_rec_back) = true /\ checks Emon mcell (musual rec_rec_back) = false.
Proof. split; vm_compute; reflexivity. Qed.
(* (unit): rec at m is the identity *)
Example monoid_unit : checks empty (usual_unit m_st m_rule bare_same Kernel.multimap true 0 0 (d_ctx Emon [] d_nil))
  (eqv (arr star Mon Mon) (hd s_lift 0 0 Emon (subs [Mon; mon_m])) (one Mon)) = true.
Proof. vm_compute. reflexivity. Qed.

(* The cell of (lift) at the entry i, and the context it is over *)
Definition uc f q i E := usual_lift_cell m_st m_rule bare_same Kernel.multimap f q i (d_ctx E [] d_nil).
Definition ar f q i E := match st_rows m_st m_rule bare_same Kernel.multimap (mk_st s_lift_cell f q i) (d_ctx E [] d_nil) with Some r => arity r | None => empty end.

(* ---- A last entry from a list: ν(X; m : (X, I ▸ X)) over I ----
   For a last signature the list has one carrier and fixed objects elsewhere *)
Definition hl k q i E s : Tm K := former (m_st (mk_st k false q i)) (d_ctx E [] d_nil) s.
Definition Eact := ctx [star; star; mh [1; 0] 1].
Definition Act := hl s_form 1 1 Eact (ids 1).
Example act_formed : checks (ctx [star]) Act star = true.
Proof. vm_compute. reflexivity. Qed.
Example act_m_typed : checks (ctx [star]) (hl s_gen 1 2 Eact (ids 1))
  (arr star (former (m_mm (mm_list 0)) d_nil (subs [Act; var 0])) Act) = true.
Proof. vm_compute. reflexivity. Qed.
Example act_lift_typed : checks Eact (hl s_lift 1 1 Eact (ids 3)) (arr star (var 1) Act) = true.
Proof. vm_compute. reflexivity. Qed.
(* Its cell of (lift) in the usual form σ ; [σ] ≡ [σ]⟪I⟫ ; m_ν, with [σ] put into the first place
   of m_ν by planar substitution: at the list source ⟪X, I⟫, S(1) ; σ ≡ σ by [list_unit] *)
Definition XIa := former (m_mm (mm_list 0)) d_nil (subs [var 1; var 0]).
Definition alift := hl s_lift 1 1 Eact (ids 3).
Definition act_m := hl s_gen 1 2 Eact (ids 1).
Definition act_usual b := eqv (arr star XIa Act) (comp XIa (var 1) (var 2) Act alift) b.
Example act_cell : checks (ar false 1 2 Eact) (uc false 1 2 Eact) (act_usual (psub_at m_mm 0 2 [Act; var 0] [var 1; var 0] Act act_m alift)) = true.
Proof. vm_compute. reflexivity. Qed.
Example act_cell_not_raw : match st_rows m_st m_rule bare_same Kernel.multimap (mk_st s_lift_cell false 1 2) (d_ctx Eact [] d_nil) with
  | Some r => checks (arity r) (uc false 1 2 Eact) (result r) | None => true end = false.
Proof. vm_compute. reflexivity. Qed.
(* the carrier on the other side, (I, X ▸ X), is a last entry too *)
Example act_left_formed : checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; mh [0; 1] 1]) (ids 1)) star = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused: two carriers in a last entry's list; a list as a target, first or last *)
Example last_two_carriers_refused : checks empty (hl s_form 0 0 Emon sub_empty) star = false.
Proof. vm_compute. reflexivity. Qed.
Definition Eco := ctx [star; arr star (var 0) (lst [0; 0])].
Example list_target_refused : checks empty (hd s_form 0 0 Eco sub_empty) star = false /\ checks empty (hl s_form 0 0 Eco sub_empty) star = false.
Proof. split; vm_compute; reflexivity. Qed.

(* ---- Formers applied to carriers (spec/kernel-summary.md §6, F ::= μΔ′ | ∀Δ′) ----
   A last entry c : X → X ⊗ V, whose target is the tensor former at the carrier X in its open
   place U and the parameter V in the other: ν(X; c : X → X ⊗ V) over V *)
Definition tenAt (u v : Tm K) : Tm K := hd s_form 2 2 Eten (subs [u; v]).
Definition Ecoal := ctx [star; star; arr star (var 1) (tenAt (var 1) (var 0))].
Definition Coal := hl s_form 1 1 Ecoal (ids 1).
Example coal_formed : checks (ctx [star]) Coal star = true.
Proof. vm_compute. reflexivity. Qed.
Example coal_c_typed : checks (ctx [star]) (hl s_gen 1 2 Ecoal (ids 1)) (arr star Coal (tenAt Coal (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
(* at σ : X → X ⊗ V (context V, X, σ): [σ] : X → ν *)
Example coal_lift_typed : checks Ecoal (hl s_lift 1 1 Ecoal (ids 3)) (arr star (var 1) Coal) = true.
Proof. vm_compute. reflexivity. Qed.
(* The cell of (lift) in its usual form, σ_c ; T([σ]) ≡ [σ] ; c_ν, with T([σ]) = [σ] ⊗ V := 1⟨[σ]⟩
   by (nat) at the target X ⊗ V ([shat]), derived from the cell of (lift) by (nat-β) at T's index *)
Definition th f q E (src tgt : Sub K) (t : Tm K) := match shat m_st bare_same Kernel.multimap q E src tgt
  (fun k => former (m_st (mk_st s_lift f q k)) (d_ctx E [] d_nil) (ids (len E))) (fun d => former (m_st (mk_st s_lift_cell f q d)) (d_ctx E [] d_nil) (ids (len E))) t
  with Some h => h | None => var 0 end.
Definition coalT := th false 1 Ecoal (ids 3) (gen_sub m_st false 1 (d_ctx Ecoal [] d_nil) Ecoal) (tenAt (var 1) (var 0)).
Definition clift := hl s_lift 1 1 Ecoal (ids 3).
Example coal_cell_not_raw : match st_rows m_st m_rule bare_same Kernel.multimap (mk_st s_lift_cell false 1 2) (d_ctx Ecoal [] d_nil) with
  | Some r => checks (arity r) (uc false 1 2 Ecoal) (result r) | None => true end = false.
Proof. vm_compute. reflexivity. Qed.
Example coalT_typed : checks (ar false 1 2 Ecoal) coalT (arr star (tenAt (var 1) (var 0)) (tenAt Coal (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Example coal_cell : checks (ar false 1 2 Ecoal) (uc false 1 2 Ecoal) (eqv (arr star (var 1) (tenAt Coal (var 0)))
  (comp (var 1) (tenAt (var 1) (var 0)) (var 2) (tenAt Coal (var 0)) coalT) (comp (var 1) Coal clift (tenAt Coal (var 0)) (hl s_gen 1 2 Ecoal (ids 1)))) = true.
Proof. vm_compute. reflexivity. Qed.
(* The context of morphisms σ → τ is well formed: h_X : X → B and h_c, whose type is built
   with (nat) at C := (X ▸ B ⊗ V) (comp_ty), so T(h) = 1⟨h⟩ is not a new rule *)
Example coal_morphisms : checks (ncx m_st m_rule bare_same Kernel.multimap 1 Ecoal 3) (unit_ star (var 0)) (arr star (var 0) (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
(* both places of the tensor are open: ν(X; c : X → X ⊗ X) *)
Example comonoid_formed : checks empty (hl s_form 0 0 (ctx [star; arr star (var 0) (tenAt (var 0) (var 0))]) sub_empty) star = true.
Proof. vm_compute. reflexivity. Qed.
(* A first entry may start from such a former: μ(X; a : X ⊗ V → X). S(h) there is 1⟨h⟩, by
   (nat) over the entries up to X *)
Definition Ealg := ctx [star; star; arr star (tenAt (var 1) (var 0)) (var 1)].
Example alg_formed : checks (ctx [star]) (hd s_form 1 1 Ealg (ids 1)) star = true.
Proof. vm_compute. reflexivity. Qed.
Example alg_lift_typed : checks Ealg (hd s_lift 1 1 Ealg (ids 3)) (arr star (hd s_form 1 1 Ealg (subs [var 0])) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* its cell of (lift) in the usual form a_μ ; [σ] ≡ S([σ]) ; σ_a, with S([σ]) = [σ] ⊗ V := 1⟨[σ]⟩ *)
Definition algS := th true 1 Ealg (gen_sub m_st true 1 (d_ctx Ealg [] d_nil) Ealg) (ids 3) (tenAt (var 1) (var 0)).
Definition Alg := hd s_form 1 1 Ealg (ids 1).
Example algS_typed : checks (ar true 1 2 Ealg) algS (arr star (tenAt Alg (var 0)) (tenAt (var 1) (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Example alg_cell : checks (ar true 1 2 Ealg) (uc true 1 2 Ealg) (eqv (arr star (tenAt Alg (var 0)) (var 1))
  (comp (tenAt Alg (var 0)) Alg (hd s_gen 1 2 Ealg (ids 1)) (var 1) (hd s_lift 1 1 Ealg (ids 3)))
  (comp (tenAt Alg (var 0)) (tenAt (var 1) (var 0)) algS (var 1) (var 2))) = true.
Proof. vm_compute. reflexivity. Qed.
Example alg_morphisms : checks (ncx m_st m_rule bare_same Kernel.multimap 1 Ealg 3) (unit_ star (var 0)) (arr star (var 0) (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
(* A list source with a former applied to carriers in one place and the carrier in the other:
   μ(X; a : (X ⊗ V, X ▸ X)) over V. Its cell of (lift) in the usual form a_μ ; [σ] ≡ S([σ]) ; σ_a,
   where S([σ]) puts [σ] ⊗ V := 1⟨[σ]⟩ into the first place and [σ] into the second. S(1) ; σ_a
   puts 1⟨1_σ⟩ into the first place, moved to 1 by (nat-β) and then to the identity of the
   planar coherence ([list_unit], [kcell]) *)
Definition Ltv := former (m_mm (mm_list 0)) d_nil (subs [tenAt (var 1) (var 0); var 1]).
Definition Eal := ctx [star; star; arr star Ltv (var 1)].
Definition Al := hd s_form 1 1 Eal (ids 1).
Definition al_lift := hd s_lift 1 1 Eal (ids 3).
Definition alS := th true 1 Eal (gen_sub m_st true 1 (d_ctx Eal [] d_nil) Eal) (ids 3) (tenAt (var 1) (var 0)).
Definition Lal := former (m_mm (mm_list 0)) d_nil (subs [tenAt Al (var 0); Al]).
Definition al_right := psub_at m_mm 1 2 [tenAt Al (var 0); var 1] [tenAt Al (var 0); Al] (var 1)
  (psub_at m_mm 0 2 [tenAt (var 1) (var 0); var 1] [tenAt Al (var 0); Al] (var 1) (var 2) alS) al_lift.
Example al_formed : checks (ctx [star]) Al star = true.
Proof. vm_compute. reflexivity. Qed.
Example al_cell : checks (ar true 1 2 Eal) (uc true 1 2 Eal)
  (eqv (arr star Lal (var 1)) (comp Lal Al (hd s_gen 1 2 Eal (ids 1)) (var 1) al_lift) al_right) = true.
Proof. vm_compute. reflexivity. Qed.
(* a fixed object between two places of the carrier: μ(X; a : (X, V, X ▸ X)) over V *)
Definition Lxvx := former (m_mm (mm_list 1)) d_nil (subs [var 1; var 0; var 1]).
Definition Exvx := ctx [star; star; arr star Lxvx (var 1)].
Definition Mx := hd s_form 1 1 Exvx (ids 1).
Definition mx_lift := hd s_lift 1 1 Exvx (ids 3).
Definition Lmx := former (m_mm (mm_list 1)) d_nil (subs [Mx; var 0; Mx]).
Definition mx_right := psub_at m_mm 2 3 [Mx; var 0; var 1] [Mx; var 0; Mx] (var 1)
  (psub_at m_mm 0 3 [var 1; var 0; var 1] [Mx; var 0; Mx] (var 1) (var 2) mx_lift) mx_lift.
Example xvx_cell : checks (ar true 1 2 Exvx) (uc true 1 2 Exvx)
  (eqv (arr star Lmx (var 1)) (comp Lmx Mx (hd s_gen 1 2 Exvx (ids 1)) (var 1) mx_lift) mx_right) = true.
Proof. vm_compute. reflexivity. Qed.
(* the right end with [σ] in the first place only is not a map of the type, so not the cell's;
   with V's place taken for the last, it is a type and not the cell's *)
Example xvx_one_place_refused : checks (ar true 1 2 Exvx) (uc true 1 2 Exvx)
  (eqv (arr star Lmx (var 1)) (comp Lmx Mx (hd s_gen 1 2 Exvx (ids 1)) (var 1) mx_lift)
     (psub_at m_mm 0 3 [var 1; var 0; var 1] [Mx; var 0; Mx] (var 1) (var 2) mx_lift)) = false.
Proof. vm_compute. reflexivity. Qed.
Definition mx_back := psub_at m_mm 0 3 [var 1; var 0; Mx] [Mx; var 0; Mx] (var 1)
  (psub_at m_mm 2 3 [var 1; var 0; var 1] [Mx; var 0; Mx] (var 1) (var 2) mx_lift) mx_lift.
Definition xvx_ty b := eqv (arr star Lmx (var 1)) (comp Lmx Mx (hd s_gen 1 2 Exvx (ids 1)) (var 1) mx_lift) b.
Example xvx_other_order_refused :
  check_ty K T (check_premises K T 60) (ar true 1 2 Exvx) (xvx_ty mx_back) = true /\ checks (ar true 1 2 Exvx) (uc true 1 2 Exvx) (xvx_ty mx_back) = false.
Proof. split; vm_compute; reflexivity. Qed.
(* Refused: the former at a parameter that is not open (I of ν(X; m : (X, I ▸ X)) is in a
   source of a last entry, so Act is contravariant in it); such a target in a first
   signature; a source of a last entry other than X × K (here X ⊗ V) *)
Example open_wrong_polarity : checks empty (hl s_form 0 0 (ctx [star; arr star (var 0) (hl s_form 1 1 Eact (subs [var 0]))]) sub_empty) star = false.
Proof. vm_compute. reflexivity. Qed.
Example open_target_first_refused : checks (ctx [star]) (hd s_form 1 1 Ecoal (ids 1)) star = false.
Proof. vm_compute. reflexivity. Qed.
Example open_last_source_refused : checks (ctx [star]) (hl s_form 1 1 Ealg (ids 1)) star = false.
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
Example shape1_ends : checks ED1 (usual_lift_cell m_st m_rule bare_same Kernel.multimap true 0 1 (d_ctx ED1 [] d_nil))
  (eqv (arr star nil_ (var 0)) (comp nil_ D1 src1 (var 0) shape1) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
(* not the other end: the cell at a is not one at b *)
Example shape1_wrong_end_refused : checks ED1 (hd s_lift_cell 0 1 ED1 (ids 4))
  (eqv (arr star nil_ (var 0)) (comp nil_ D1 tgt1 (var 0) shape1) (var 1)) = false.
Proof. vm_compute. reflexivity. Qed.
Example disk1_unit : checks empty (usual_unit m_st m_rule bare_same Kernel.multimap true 0 0 (d_ctx ED1 [] d_nil))
  (eqv (arr star D1 D1) (hd s_lift 0 0 ED1 (subs [D1; src1; tgt1; hd s_gen 0 3 ED1 sub_empty])) (one D1)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- A last entry from X × K, which is X.N of the sheet at P := ⊤: the shape of Core(Y),
   ν(X; ι : X → Y; k, k′ : X × I → X ⊗ I; e : 1 ≡ 1 on X × I) over Y, with I := ⟦D¹⟧. The
   cells k ; can ≡ 1 and can ; k′ ≡ 1 of Core need can : X ⊗ I → X × I, which is a term in
   Core/CoreCan.v, where Core(Y) with both cells is formed; the second is read on the multimap, with the list source ⟪X, I⟫, which is
   accepted (core_list_cell below). e stands for a cell over X × I here, its ends are not
   read. S(h) at X × I is 1⟨h⟩ by (nat) ---- *)
Definition Eprod := ctx [star; star; star; arr star (var 2) (var 0); arr star (var 2) (var 1)].
Definition prodAt (a b : Tm K) : Tm K := hl s_form 2 2 Eprod (subs [a; b]).
Definition XI := prodAt (var 1) D1.
Definition Ecore := ctx [star; star; arr star (var 1) (var 0); arr star XI (tenAt (var 1) D1); arr star XI (tenAt (var 1) D1);
  eqv (arr star XI XI) (one XI) (one XI)].
Definition CoreY := hl s_form 1 1 Ecore (ids 1).
Example core_formed : checks (ctx [star]) CoreY star = true.
Proof. vm_compute. reflexivity. Qed.
Example core_k_typed : checks (ctx [star]) (hl s_gen 1 3 Ecore (ids 1)) (arr star (prodAt CoreY D1) (tenAt CoreY D1)) = true.
Proof. vm_compute. reflexivity. Qed.
Example core_lift_typed : checks Ecore (hl s_lift 1 1 Ecore (ids 6)) (arr star (var 1) CoreY) = true.
Proof. vm_compute. reflexivity. Qed.
Example core_morphisms : checks (ncx m_st m_rule bare_same Kernel.multimap 1 Ecore 6) (unit_ star (var 0)) (arr star (var 0) (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
(* Refused: X × X, two carriers, as the source of a last entry *)
Example core_two_carriers_refused : checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; arr star (prodAt (var 1) (var 1)) (var 1)]) (ids 1)) star = false.
Proof. vm_compute. reflexivity. Qed.

(* ---- Cells of type ≡ between maps with a list source (Structures.v, [lwhisk]): every level
   is of type ≡, S(h) ◃ – is planar substitution at level 0 and induction on ≡ above it.
   ν(X; f, g : ⟪Y, X⟫ → Y; c : f ≡ g) over Y, with one and two levels, μ(X; m, m′ : ⟪X, X⟫ → X;
   c : m ≡ m′), and their contexts of morphisms, whose types are those of the components ---- *)
Definition Elc := ctx [star; star; mh [0; 1] 0; mh [0; 1] 0; eqv (mh [0; 1] 0) (var 2) (var 3)].
Definition Elc2 := ctx [star; star; mh [0; 1] 0; mh [0; 1] 0; eqv (mh [0; 1] 0) (var 2) (var 3); eqv (mh [0; 1] 0) (var 2) (var 3);
  eqv (eqv (mh [0; 1] 0) (var 2) (var 3)) (var 4) (var 5)].
Definition Efc := ctx [star; mh [0; 0] 0; mh [0; 0] 0; eqv (mh [0; 0] 0) (var 1) (var 2)].
Definition ncx_ok q E j := check_ctx K T (check_premises K T 60) (ncx m_st m_rule bare_same Kernel.multimap q E j).
Example list_cell_last : checks (ctx [star]) (hl s_form 1 1 Elc (ids 1)) star = true /\ ncx_ok 1 Elc 5 = true.
Proof. split; vm_compute; reflexivity. Qed.
Example list_cell_last_typed : checks (ctx [star]) (hl s_gen 1 4 Elc (ids 1))
  (eqv (arr star (former (m_mm (mm_list 0)) d_nil (subs [var 0; hl s_form 1 1 Elc (ids 1)])) (var 0)) (hl s_gen 1 2 Elc (ids 1)) (hl s_gen 1 3 Elc (ids 1))) = true.
Proof. vm_compute. reflexivity. Qed.
Example list_cell_two_levels : checks (ctx [star]) (hl s_form 1 1 Elc2 (ids 1)) star = true /\ ncx_ok 1 Elc2 7 = true.
Proof. split; vm_compute; reflexivity. Qed.
Example list_cell_first : checks empty (hd s_form 0 0 Efc sub_empty) star = true /\ ncx_ok 0 Efc 4 = true.
Proof. split; vm_compute; reflexivity. Qed.
(* the component at c: S(h) ◃ c, whose level 0 puts h into the slot of X by planar
   substitution (mm_psub 1 0 0), then induction on ≡ *)
Example list_cell_component : exists B x, mor_ty m_st m_rule bare_same Kernel.multimap 1 Elc 5 4 =
  eqv B x (lwhisk m_rule Kernel.multimap [p_const; p_sort 1] [var 0; var 1] [var 0; var 5] (hv 1 5) (var 0) [(var 6, var 7)] (var 8)).
Proof. do 2 eexists. vm_compute. reflexivity. Qed.
(* refused: a level of → over a list source, which would be a cell in the gap of a slot *)
Example list_cell_arrow_refused : checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; mh [0; 1] 0; mh [0; 1] 0; arr (mh [0; 1] 0) (var 2) (var 3)]) (ids 1)) star = false.
Proof. vm_compute. reflexivity. Qed.
(* ---- Formers applied to carriers as places of a list, in a first entry: μ(X; a : ⟪X ⊗ V, X⟫ → X)
   over V. At such a place S(h) is 1⟨h⟩ (by (nat), [lmaps]), put into its slot by planar
   substitution like h at a carrier; with a cell of type ≡ too, μ(X; a, a′ : ⟪X ⊗ V, X⟫ → X; c : a ≡ a′).
   The contexts of morphisms, whose types are built that way, are well formed ---- *)
Definition L2 (a b : Tm K) := former (m_mm (mm_list 0)) d_nil (subs [a; b]).
Definition hX (k : nat) : Tm K := var (10 + k).
Definition Elf := ctx [star; star; arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1)].
Definition Elf2 := ctx [star; star; arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1); arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1);
  eqv (arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1)) (var 2) (var 3)].
Example list_former_first : checks (ctx [star]) (hd s_form 1 1 Elf (ids 1)) star = true /\ ncx_ok 1 Elf 3 = true /\
  checks Elf (hd s_lift 1 1 Elf (ids 3)) (arr star (hd s_form 1 1 Elf (ids 1)) (var 1)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example list_former_cell : checks (ctx [star]) (hd s_form 1 1 Elf2 (ids 1)) star = true /\ ncx_ok 1 Elf2 5 = true.
Proof. split; vm_compute; reflexivity. Qed.
(* the maps of the places of a's source: (nat) at X ⊗ V, and h_X itself at X *)
Example list_former_slots : (exists D s, lmaps m_st bare_same Kernel.multimap 1 Elf (ids 3) (ids 3) hX hX [tenAt (var 1) (var 0); var 1] 0 =
    former (m_st (mk_st s_nat true 1 0)) D s) /\
  lmaps m_st bare_same Kernel.multimap 1 Elf (ids 3) (ids 3) hX hX [tenAt (var 1) (var 0); var 1] 1 = var 11.
Proof. split; [do 2 eexists|]; vm_compute; reflexivity. Qed.
(* Refused: such a place in a last entry's list (its one carrier must be a place by itself),
   ν(X; f : ⟪X, X ⊗ V⟫ → V) *)
Example list_former_last_refused : checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; arr star (L2 (var 1) (tenAt (var 1) (var 0))) (var 0)]) (ids 1)) star = false.
Proof. vm_compute. reflexivity. Qed.
(* ---- Formers applied to formers (spec/kernel-summary.md §6, "with F's in its open places"):
   an argument at an open place may itself be a former applied to carriers, to any depth.
   μ(X; a : X ⊗ (X ⊗ V) → X), ν(X; c : X → (X ⊗ V) ⊗ V), three levels, and a place of a list.
   S(h) there is 1⟨h⟩ by (nat), over the entries up to the last carrier anywhere inside, so the
   contexts of morphisms are well formed ---- *)
Definition Enest := ctx [star; star; arr star (tenAt (var 1) (tenAt (var 1) (var 0))) (var 1)].
Example nested_source : checks (ctx [star]) (hd s_form 1 1 Enest (ids 1)) star = true /\ ncx_ok 1 Enest 3 = true /\
  checks Enest (hd s_lift 1 1 Enest (ids 3)) (arr star (hd s_form 1 1 Enest (ids 1)) (var 1)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Definition Enestc := ctx [star; star; arr star (var 1) (tenAt (tenAt (var 1) (var 0)) (var 0))].
Example nested_target : checks (ctx [star]) (hl s_form 1 1 Enestc (ids 1)) star = true /\ ncx_ok 1 Enestc 3 = true /\
  checks Enestc (hl s_lift 1 1 Enestc (ids 3)) (arr star (var 1) (hl s_form 1 1 Enestc (ids 1))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Definition Enest3 := ctx [star; star; arr star (tenAt (tenAt (tenAt (var 1) (var 0)) (var 1)) (var 0)) (var 1)].
Example nested_three : checks (ctx [star]) (hd s_form 1 1 Enest3 (ids 1)) star = true /\ ncx_ok 1 Enest3 3 = true.
Proof. split; vm_compute; reflexivity. Qed.
Definition Enestl := ctx [star; star; arr star (L2 (tenAt (var 1) (tenAt (var 1) (var 0))) (var 1)) (var 1)].
Example nested_list_place : checks (ctx [star]) (hd s_form 1 1 Enestl (ids 1)) star = true /\ ncx_ok 1 Enestl 3 = true.
Proof. split; vm_compute; reflexivity. Qed.
(* Refused: X × (X ⊗ V) as a last source (its other place is not fixed), and an inner former at a
   place that is not open (the I of (X, I ▸ X) in Act) *)
Definition Enestp := ctx [star; star; arr star (hl s_form 2 2 (ctx [star; star; star; arr star (var 2) (var 0); arr star (var 2) (var 1)])
  (subs [var 1; tenAt (var 1) (var 0)])) (var 1)].
Example nested_prod_refused : checks (ctx [star]) (hl s_form 1 1 Enestp (ids 1)) star = false.
Proof. vm_compute. reflexivity. Qed.
(* A Δ′ whose own entries hold formers (the levels of Core/Structures.v, [lv]): Coal(V) :=
   ν(Y; c : Y → Y ⊗ V) is a nested signature, with V open, so ν(X; d : X → Coal(X)) is formed,
   with its lift *)
Definition Etwo := ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecoal (subs [var 1]))].
Example open_two_levels : checks (ctx [star]) (hl s_form 1 1 Etwo (ids 1)) star = true /\ ncx_ok 1 Etwo 3 = true /\
  checks Etwo (hl s_lift 1 1 Etwo (ids 3)) (arr star (var 1) (hl s_form 1 1 Etwo (ids 1))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* Formers whose signatures hold formers, to any depth:
   - ν(X; c : X → ν(Y; d : Y → Y ⊗ X)), the former inside written out;
   - first: Alg(V) := μ(X; a : X ⊗ V → X) holds X ⊗ V in a source, and V is open there, so
     μ(X; b : Alg(X) → X) is formed;
   - three levels: Coal₂(V) := ν(Z; e : Z → Coal(Z ⊗ V)), and ν(X; d : X → Coal₂(X)) *)
Example nested_inline : checks empty (hl s_form 0 0 (ctx [star; arr star (var 0) (hl s_form 1 1 Ecoal (subs [var 0]))]) sub_empty) star = true.
Proof. vm_compute. reflexivity. Qed.
Definition Ealg2 := ctx [star; arr star (hd s_form 1 1 Ealg (subs [var 0])) (var 0)].
Example nested_first_two_levels : checks empty (hd s_form 0 0 Ealg2 sub_empty) star = true /\ ncx_ok 0 Ealg2 2 = true /\
  checks Ealg2 (hd s_lift 0 0 Ealg2 (ids 2)) (arr star (hd s_form 0 0 Ealg2 sub_empty) (var 0)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Definition Ecoal2 := ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecoal (subs [tenAt (var 1) (var 0)]))].
Definition Ethree := ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecoal2 (subs [var 1]))].
Example nested_three_levels : checks (ctx [star]) (hl s_form 1 1 Ecoal2 (ids 1)) star = true /\
  checks (ctx [star]) (hl s_form 1 1 Ethree (ids 1)) star = true /\ ncx_ok 1 Ethree 3 = true /\
  checks Ethree (hl s_lift 1 1 Ethree (ids 3)) (arr star (var 1) (hl s_form 1 1 Ethree (ids 1))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* Refused at the level below: B(V) := μ(X; b : X → X ⊗ V) is not formed (a former is no
   target of a first entry), so ν(Y; d : Y → B(Y)) is not formed either; P(V) :=
   ν(Y; p : Y × V → Y) is a signature (X × K as a last source) but no nested signature, whose
   last sources are carriers; and V at the I of Act inside Coal′(V) := ν(Y; c : Y → Y ⊗ Act(V))
   is at a place that is not open *)
Definition Eb := ctx [star; star; arr star (var 1) (tenAt (var 1) (var 0))].
Example nested_inner_refused : checks (ctx [star]) (hd s_form 1 1 Eb (ids 1)) star = false /\
  checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; arr star (var 1) (hd s_form 1 1 Eb (subs [var 1]))]) (ids 1)) star = false.
Proof. split; vm_compute; reflexivity. Qed.
Definition Eprodv := ctx [star; star; arr star (hl s_form 2 2 (ctx [star; star; star; arr star (var 2) (var 0); arr star (var 2) (var 1)])
  (subs [var 1; var 0])) (var 1)].
Example nested_sig_stricter : signature m_st m_rule bare_same Kernel.multimap false 1 Eprodv = true /\
  nested_sig m_st bare_same Kernel.multimap false 1 Eprodv = false.
Proof. split; vm_compute; reflexivity. Qed.
Definition Ecact := ctx [star; star; arr star (var 1) (tenAt (var 1) (hl s_form 1 1 Eact (subs [var 0])))].
Example nested_inner_not_open : checks (ctx [star]) (hl s_form 1 1 Ecact (ids 1)) star = true /\
  checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecact (subs [var 1]))]) (ids 1)) star = false.
Proof. split; vm_compute; reflexivity. Qed.
Example nested_wrong_polarity : checks (ctx [star]) (hl s_form 1 1 (ctx [star; star; arr star (var 1) (tenAt (hl s_form 1 1 Eact (subs [var 1])) (var 0))]) (ids 1)) star = false.
Proof. vm_compute. reflexivity. Qed.
(* Core(Y) with its last cell read on the multimap: c′ : ⟪X, I⟫ → X ⊗ I, between η and η here
   (it stands for η ; can ; k′ ≡ η, which Core/CoreCan.v checks with can itself; here its ends are stand-ins) *)
Definition XIl := former (m_mm (mm_list 0)) d_nil (subs [var 1; D1]).
Definition etaX := hd s_gen 2 3 Eten (subs [var 1; D1]).
Definition Ecore' := ctx [star; star; arr star (var 1) (var 0); arr star XI (tenAt (var 1) D1); arr star XI (tenAt (var 1) D1);
  eqv (arr star XI XI) (one XI) (one XI); eqv (arr star XIl (tenAt (var 1) D1)) etaX etaX].
Example core_list_cell : checks (ctx [star]) (hl s_form 1 1 Ecore' (ids 1)) star = true /\ ncx_ok 1 Ecore' 7 = true /\
  checks Ecore' (hl s_lift 1 1 Ecore' (ids 7)) (arr star (var 1) (hl s_form 1 1 Ecore' (ids 1))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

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
(* In another gap (c ≥ 1) too: the top cell's move, at level 2 over maps with an input
   after the gap, is a coherence over cells of type ≡ in that gap. The input word reads
   it as an inner coherence whose Δ the globular rule contracts (PlanarTree.v,
   [contracted_accept]; S127 (ii)) *)
Example shape2_other_gap : forall a c, In (a, c) [(1, 1); (0, 1); (0, 2); (1, 2); (2, 1)] ->
  checks (actx 2 a c) (sh_ 2 a c) (fmap m_st m_mm 2 a c) = true /\
  forallb (fun e => checks (actx 2 a c) (shc 2 a c e)
                      (kappa_ty m_st m_mm m_rule 2 a c (sh_ 2 a c) e (map (shc 2 a c) (seq 0 e)))) (seq 0 5) = true.
Proof. intros a c [e|[e|[e|[e|[e|[]]]]]]; injection e as <- <-; split; vm_compute; reflexivity. Qed.
(* k = 3: the globe of dimension 3 in ( ▸ X) has a cell of dimension 4, which the
   entries of Core/Structures.v have at every dimension, so ⟦D³⟧ is formed *)
Example disk3_formed : checks empty (disk m_st m_mm 3) star = true.
Proof. vm_compute. reflexivity. Qed.
Example shape3_cells : checks (actx 3 0 0) (sh_ 3 0 0) (fmap m_st m_mm 3 0 0) = true /\
  forallb (fun e => checks (actx 3 0 0) (shc 3 0 0 e)
                      (kappa_ty m_st m_mm m_rule 3 0 0 (sh_ 3 0 0) e (map (shc 3 0 0) (seq 0 e)))) (seq 0 7) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* k = 3 with inputs beside the disk, before it and after it *)
Example shape3_inputs : forall a c, In (a, c) [(1, 0); (0, 1); (1, 1)] ->
  checks (actx 3 a c) (sh_ 3 a c) (fmap m_st m_mm 3 a c) = true /\
  forallb (fun e => checks (actx 3 a c) (shc 3 a c e)
                      (kappa_ty m_st m_mm m_rule 3 a c (sh_ 3 a c) e (map (shc 3 a c) (seq 0 e)))) (seq 0 7) = true.
Proof. intros a c [e|[e|[e|[]]]]; injection e as <- <-; split; vm_compute; reflexivity. Qed.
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
