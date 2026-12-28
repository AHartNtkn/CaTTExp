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
(* At a multimap σ : (U, V ▸ A) (context U, V, A, σ): rec_σ : U ⊗ V → A and m ; rec_σ ≡ σ *)
Definition rec := hd s_lift 2 2 Eten (ids 4).

(* ---- A carrier among several sources: μ(X; m : (X, X ▸ X)) ----
   The list source ⟪X, X⟫ is read place by place (Structures.v, [list_parts]). *)
Definition Emon := ctx [star; mh [0; 0] 0].
Definition Mon := hd s_form 0 0 Emon sub_empty.
Definition mon_m := hd s_gen 0 1 Emon sub_empty.
Definition MM := former (m_mm (mm_list 0)) d_nil (subs [Mon; Mon]).
(* at σ : (A, A ▸ A) (context A, σ): rec_σ : μ → A *)
Definition mrec := hd s_lift 0 0 Emon (ids 2).
(* The cell of (lift) at m, (S(1) ; m)⟨rec⟩ ≡ S(rec) ; σ. Its right end is σ ∘ (rec, rec):
   rec put by planar substitution (mm_psub) into the first place of σ and then into the
   second. [monoid_cell_end] checks that the row's type has that end. *)
Definition psub2 i cur Z f g := psub_at m_mm i 2 cur [Mon; Mon] Z f g.
Definition rec_rec := psub2 1 [Mon; var 0] (var 0) (psub2 0 [var 0; var 0] (var 0) (var 1) mrec) mrec.
Definition mcell_row := st_rows m_st m_rule bare_same Kernel.multimap (mk_st s_lift_cell true 0 1) (d_ctx Emon [] d_nil).
(* The cell in its usual form, m ; rec ≡ (rec, rec) ; σ, derived at the list source: S(1) ; m
   is m with 1 in both places, ≡ m by a planar coherence (Structures.v, [list_unit]). It is
   not the raw cell of (lift), so the planar substitutions are typed in a cell that is not
   the row's *)
Definition mcell := usual_lift_cell m_st m_rule bare_same Kernel.multimap true 0 1 (d_ctx Emon [] d_nil).
Definition musual a := eqv (arr star MM (var 0)) (comp MM Mon mon_m (var 0) mrec) a.
Definition rec_rec_back := psub2 0 [var 0; Mon] (var 0) (psub2 1 [var 0; var 0] (var 0) (var 1) mrec) mrec.

(* The cell of (lift) at the entry i, and the context it is over *)
Definition uc f q i E := usual_lift_cell m_st m_rule bare_same Kernel.multimap f q i (d_ctx E [] d_nil).
Definition ar f q i E := match st_rows m_st m_rule bare_same Kernel.multimap (mk_st s_lift_cell f q i) (d_ctx E [] d_nil) with Some r => arity r | None => empty end.

(* ---- A last entry from a list: ν(X; m : (X, I ▸ X)) over I ----
   For a last signature the list has one carrier and fixed objects elsewhere *)
Definition hl k q i E s : Tm K := former (m_st (mk_st k false q i)) (d_ctx E [] d_nil) s.
Definition Eact := ctx [star; star; mh [1; 0] 1].
Definition Act := hl s_form 1 1 Eact (ids 1).
(* Its cell of (lift) in the usual form σ ; [σ] ≡ [σ]⟪I⟫ ; m_ν, with [σ] put into the first place
   of m_ν by planar substitution: at the list source ⟪X, I⟫, S(1) ; σ ≡ σ by [list_unit] *)
Definition XIa := former (m_mm (mm_list 0)) d_nil (subs [var 1; var 0]).
Definition alift := hl s_lift 1 1 Eact (ids 3).
Definition act_m := hl s_gen 1 2 Eact (ids 1).
Definition act_usual b := eqv (arr star XIa Act) (comp XIa (var 1) (var 2) Act alift) b.

Definition Eco := ctx [star; arr star (var 0) (lst [0; 0])].

(* ---- Formers applied to carriers (spec/kernel-summary.md §6, F ::= μΔ′ | ∀Δ′) ----
   A last entry c : X → X ⊗ V, whose target is the tensor former at the carrier X in its open
   place U and the parameter V in the other: ν(X; c : X → X ⊗ V) over V *)
Definition tenAt (u v : Tm K) : Tm K := hd s_form 2 2 Eten (subs [u; v]).
Definition Ecoal := ctx [star; star; arr star (var 1) (tenAt (var 1) (var 0))].
Definition Coal := hl s_form 1 1 Ecoal (ids 1).
(* The cell of (lift) in its usual form, σ_c ; T([σ]) ≡ [σ] ; c_ν, with T([σ]) = [σ] ⊗ V := 1⟨[σ]⟩
   by (nat) at the target X ⊗ V ([shat]), derived from the cell of (lift) by (nat-β) at T's index *)
Definition th f q E (src tgt : Sub K) (t : Tm K) := match shat m_st bare_same Kernel.multimap q E src tgt
  (fun k => former (m_st (mk_st s_lift f q k)) (d_ctx E [] d_nil) (ids (len E))) (fun d => former (m_st (mk_st s_lift_cell f q d)) (d_ctx E [] d_nil) (ids (len E))) t
  with Some h => h | None => var 0 end.
Definition coalT := th false 1 Ecoal (ids 3) (gen_sub m_st false 1 (d_ctx Ecoal [] d_nil) Ecoal) (tenAt (var 1) (var 0)).
Definition clift := hl s_lift 1 1 Ecoal (ids 3).
(* A first entry may start from such a former: μ(X; a : X ⊗ V → X). S(h) there is 1⟨h⟩, by
   (nat) over the entries up to X *)
Definition Ealg := ctx [star; star; arr star (tenAt (var 1) (var 0)) (var 1)].
(* its cell of (lift) in the usual form a_μ ; [σ] ≡ S([σ]) ; σ_a, with S([σ]) = [σ] ⊗ V := 1⟨[σ]⟩ *)
Definition algS := th true 1 Ealg (gen_sub m_st true 1 (d_ctx Ealg [] d_nil) Ealg) (ids 3) (tenAt (var 1) (var 0)).
Definition Alg := hd s_form 1 1 Ealg (ids 1).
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
(* a fixed object between two places of the carrier: μ(X; a : (X, V, X ▸ X)) over V *)
Definition Lxvx := former (m_mm (mm_list 1)) d_nil (subs [var 1; var 0; var 1]).
Definition Exvx := ctx [star; star; arr star Lxvx (var 1)].
Definition Mx := hd s_form 1 1 Exvx (ids 1).
Definition mx_lift := hd s_lift 1 1 Exvx (ids 3).
Definition Lmx := former (m_mm (mm_list 1)) d_nil (subs [Mx; var 0; Mx]).
Definition mx_right := psub_at m_mm 2 3 [Mx; var 0; var 1] [Mx; var 0; Mx] (var 1)
  (psub_at m_mm 0 3 [var 1; var 0; var 1] [Mx; var 0; Mx] (var 1) (var 2) mx_lift) mx_lift.
Definition mx_back := psub_at m_mm 0 3 [var 1; var 0; Mx] [Mx; var 0; Mx] (var 1)
  (psub_at m_mm 2 3 [var 1; var 0; var 1] [Mx; var 0; Mx] (var 1) (var 2) mx_lift) mx_lift.
Definition xvx_ty b := eqv (arr star Lmx (var 1)) (comp Lmx Mx (hd s_gen 1 2 Exvx (ids 1)) (var 1) mx_lift) b.

(* ---- ⟦D¹⟧ := μ(X; a, b : ( ▸ X); f : a → b) ---- *)
Definition nil_ := lst [].
Definition ED1 := ctx [star; mh [] 0; mh [] 0; arr (mh [] 0) (var 1) (var 2)].
Definition D1 := hd s_form 0 0 ED1 sub_empty.
Definition src1 := hd s_gen 0 1 ED1 sub_empty.
Definition tgt1 := hd s_gen 0 2 ED1 sub_empty.
(* (shape) with no other inputs: an arrow α : a → b between ( ▸ A) is a map ⟦D¹⟧ → A,
   with [α]|_{D¹} ≡ α, here at the arrow (context A, a, b, α = 0 … 3) *)
Definition shape1 := hd s_lift 0 0 ED1 (ids 4).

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

(* ---- Cells of type ≡ between maps with a list source (Structures.v, [lwhisk]): every level
   is of type ≡, S(h) ◃ – is planar substitution at level 0 and induction on ≡ above it.
   ν(X; f, g : ⟪Y, X⟫ → Y; c : f ≡ g) over Y, with one and two levels, μ(X; m, m′ : ⟪X, X⟫ → X;
   c : m ≡ m′), and their contexts of morphisms, whose types are those of the components ---- *)
Definition Elc := ctx [star; star; mh [0; 1] 0; mh [0; 1] 0; eqv (mh [0; 1] 0) (var 2) (var 3)].
Definition Elc2 := ctx [star; star; mh [0; 1] 0; mh [0; 1] 0; eqv (mh [0; 1] 0) (var 2) (var 3); eqv (mh [0; 1] 0) (var 2) (var 3);
  eqv (eqv (mh [0; 1] 0) (var 2) (var 3)) (var 4) (var 5)].
Definition Efc := ctx [star; mh [0; 0] 0; mh [0; 0] 0; eqv (mh [0; 0] 0) (var 1) (var 2)].
Definition ncx_ok q E j := check_ctx K T (check_premises K T 60) (ncx m_st m_rule bare_same Kernel.multimap q E j).
(* ---- Formers applied to carriers as places of a list, in a first entry: μ(X; a : ⟪X ⊗ V, X⟫ → X)
   over V. At such a place S(h) is 1⟨h⟩ (by (nat), [lmaps]), put into its slot by planar
   substitution like h at a carrier; with a cell of type ≡ too, μ(X; a, a′ : ⟪X ⊗ V, X⟫ → X; c : a ≡ a′).
   The contexts of morphisms, whose types are built that way, are well formed ---- *)
Definition L2 (a b : Tm K) := former (m_mm (mm_list 0)) d_nil (subs [a; b]).
Definition hX (k : nat) : Tm K := var (10 + k).
Definition Elf := ctx [star; star; arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1)].
Definition Elf2 := ctx [star; star; arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1); arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1);
  eqv (arr star (L2 (tenAt (var 1) (var 0)) (var 1)) (var 1)) (var 2) (var 3)].
(* ---- Formers applied to formers (spec/kernel-summary.md §6, "with F's in its open places"):
   an argument at an open place may itself be a former applied to carriers, to any depth.
   μ(X; a : X ⊗ (X ⊗ V) → X), ν(X; c : X → (X ⊗ V) ⊗ V), three levels, and a place of a list.
   S(h) there is 1⟨h⟩ by (nat), over the entries up to the last carrier anywhere inside, so the
   contexts of morphisms are well formed ---- *)
Definition Enest := ctx [star; star; arr star (tenAt (var 1) (tenAt (var 1) (var 0))) (var 1)].
Definition Enestc := ctx [star; star; arr star (var 1) (tenAt (tenAt (var 1) (var 0)) (var 0))].
Definition Enest3 := ctx [star; star; arr star (tenAt (tenAt (tenAt (var 1) (var 0)) (var 1)) (var 0)) (var 1)].
Definition Enestl := ctx [star; star; arr star (L2 (tenAt (var 1) (tenAt (var 1) (var 0))) (var 1)) (var 1)].
(* Refused: X × (X ⊗ V) as a last source (its other place is not fixed), and an inner former at a
   place that is not open (the I of (X, I ▸ X) in Act) *)
Definition Enestp := ctx [star; star; arr star (hl s_form 2 2 (ctx [star; star; star; arr star (var 2) (var 0); arr star (var 2) (var 1)])
  (subs [var 1; tenAt (var 1) (var 0)])) (var 1)].
(* A Δ′ whose own entries hold formers (the levels of Core/Structures.v, [lv]): Coal(V) :=
   ν(Y; c : Y → Y ⊗ V) is a nested signature, with V open, so ν(X; d : X → Coal(X)) is formed,
   with its lift *)
Definition Etwo := ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecoal (subs [var 1]))].
Definition Ealg2 := ctx [star; arr star (hd s_form 1 1 Ealg (subs [var 0])) (var 0)].
Definition Ecoal2 := ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecoal (subs [tenAt (var 1) (var 0)]))].
Definition Ethree := ctx [star; star; arr star (var 1) (hl s_form 1 1 Ecoal2 (subs [var 1]))].
(* Refused at the level below: B(V) := μ(X; b : X → X ⊗ V) is not formed (a former is no
   target of a first entry), so ν(Y; d : Y → B(Y)) is not formed either; P(V) :=
   ν(Y; p : Y × V → Y) is a signature (X × K as a last source) but no nested signature, whose
   last sources are carriers; and V at the I of Act inside Coal′(V) := ν(Y; c : Y → Y ⊗ Act(V))
   is at a place that is not open *)
Definition Eb := ctx [star; star; arr star (var 1) (tenAt (var 1) (var 0))].
Definition Eprodv := ctx [star; star; arr star (hl s_form 2 2 (ctx [star; star; star; arr star (var 2) (var 0); arr star (var 2) (var 1)])
  (subs [var 1; var 0])) (var 1)].
Definition Ecact := ctx [star; star; arr star (var 1) (tenAt (var 1) (hl s_form 1 1 Eact (subs [var 0])))].
(* Core(Y) with its last cell read on the multimap: c′ : ⟪X, I⟫ → X ⊗ I, between η and η here
   (it stands for η ; can ; k′ ≡ η, which Core/CoreCan.v checks with can itself; here its ends are stand-ins) *)
Definition XIl := former (m_mm (mm_list 0)) d_nil (subs [var 1; D1]).
Definition etaX := hd s_gen 2 3 Eten (subs [var 1; D1]).
Definition Ecore' := ctx [star; star; arr star (var 1) (var 0); arr star XI (tenAt (var 1) D1); arr star XI (tenAt (var 1) D1);
  eqv (arr star XI XI) (one XI) (one XI); eqv (arr star XIl (tenAt (var 1) D1)) etaX etaX].

(* ---- ⟦D²⟧ := μ(X; a, b : ( ▸ X); f, g : a → b; α : f → g) ---- *)
Definition ED2 := ctx [star; mh [] 0; mh [] 0; arr (mh [] 0) (var 1) (var 2); arr (mh [] 0) (var 1) (var 2);
  arr (arr (mh [] 0) (var 1) (var 2)) (var 3) (var 4)].
Definition D2 := hd s_form 0 0 ED2 sub_empty.

(* ---- (shape) with inputs beside the shape (Core/ShapeInputs.v) ---- *)
Definition sh_ k a c := former (m_sh (sh_lift k a c)) d_nil (ids (len (alpha_ctx m_mm k a c))).
Definition shc k a c e := former (m_sh (sh_cell k a c e)) d_nil (ids (len (alpha_ctx m_mm k a c))).
Definition actx k a c := alpha_ctx m_mm k a c.
(* α in the last gap is not an α of (shape) with an input after the disk: at c = 1 the
   lift is refused at it (the context is well formed) *)
Definition last_actx a c k : Ctx K := cx (repeat star (S (a + c)) ++ globe (mty m_mm a c) 0 (S (a + c)) k).
(* (unit) at k = 1, a = c = 1, with C := f ≡ [α]: any f with cells κ is ≡ [α],
   from refl at [α]. The context: X Y A u v α (0 … 5), f (6), κ (7, 8, 9). *)
Definition uctx := unit_ctx m_st m_mm m_rule 1 1 1.
Definition Cu : Ty K := eqv (fmap m_st m_mm 1 1 1) (var 6) (sh_ 1 1 1).
Definition Cu1 := subst_ty Cu (lift_sub m_mm m_sh 1 1 1).
(* (unit-β) *)
Example unit_beta_typed : checks (extend (actx 1 1 1) Cu1) (former (m_sh (sh_unit_beta 1 1 1)) (d_ty Cu d_nil) (ids 7))
  (eqv Cu1 (former (m_sh (sh_unit 1 1 1)) (d_ty Cu d_nil) (sub_extend (lift_sub m_mm m_sh 1 1 1) (var 6))) (var 6)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ---- Points put into the inputs of a multimap: m[a, b] : ( ▸ T) ----
   The coherence over the tree with m : (x, y ▸ T) at the root and the nullary
   a : ( ▸ x), b : ( ▸ y) as leaves, at x = y = ⟦D¹⟧ and a = the source point,
   b = the target point. Context: T (0), m : (⟦D¹⟧, ⟦D¹⟧ ▸ T) (1). *)
Definition Pm : Ctx K := ctx [star; star; star; mh [0; 1] 2; mh [] 0; mh [] 1].
Definition Gm : Ctx K := ctx [star; arr star (former (m_mm (mm_list 0)) d_nil (subs [D1; D1])) (var 0)].
Definition m_ab : Tm K := coh_ m_rule Pm (mh [] 2) (subs [D1; D1; var 0; var 1; src1; tgt1]).

(* (unit) and (unit-β) at k = 0 and k = 2, at C := f ≡ [α]; k = 2 with no input after
   the disk (in another gap its top κ is refused, above) *)
Definition Cuk k a c : Ty K := eqv (fmap m_st m_mm k a c) (var (len (actx k a c))) (sh_ k a c).
