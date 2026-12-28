(* Examples for Core/StructuresGrpd.v, in the kernel's table (Core/Kernel.v): the free
   groupoid |W| and the truncations ‖A‖_n, first signatures with their data displayed as
   entries of the signature. A last signature carries no data: the old core
   last(W; e : W → Y; grpd_k of W) is refused at every k, and Core(Y) is now the last
   structure with plain entries ι, k, k′ and two cells of Core/CoreCan.v (`core_with_can`). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Kernel Core.CarrierData Core.StructuresGrpd.
Import ListNotations.

Abbreviation name := (head Empty_set).
Abbreviation st_ := (@structure Empty_set).
Abbreviation rl_ := (@rule Empty_set).
Definition T : table name := bare_kernel.
Definition rows := term_rows name T.
Definition checks (G : Ctx name) t A := Typing.checks name T 60 G t A.
Definition ctx_ok (G : Ctx name) := check_ctx name T (check_premises name T 60) G.
Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Definition ar (x y : nat) : Ty name := arr star (var x) (var y).

(* (Y; W; e : W → Y), then W's grpd_1 datum at levels 3, 4: the old core *)
Definition Ec := ctx [star; star; ar 1 0].
Definition Eg := with_data Ec [(1, grpd1 st_ rl_)].
(* A signature E with data displays them: dx E rest := d_ctx E₀ [] (d_ctx D [] rest),
   here always with E₀ the first three entries and D the rest *)
Fixpoint after (n : nat) (E : Ctx name) : Ctx name := match E with
  | empty => empty | extend G A => if Nat.ltb (len G) n then empty else extend (after n G) A end.
Definition dx (E : Ctx name) (rest : Data name) : Data name := d_ctx (Brep.take 3 E) [] (d_ctx (after 3 E) [] rest).
Definition Y1 := ctx [star].
Definition at_arity (k : name) (ix : Data name) : bool :=
  match rows k ix with Some r => checks (arity r) (former k ix (ids (len (arity r)))) (result r) | None => false end.

(* ---- A last signature carries no data ---- *)
(* No row of a last structure fires at an index with data: here (form), (gen) at every entry,
   (lift), (lift cell), (unit) and (unit-β) *)
Definition no_row (E : Ctx name) : bool :=
  forallb (fun '(k, i) => match rows (structure (mk_st k false 1 i)) (dx E d_nil) with None => true | Some _ => false end)
    [(s_form, 1); (s_gen, 2); (s_gen, 3); (s_gen, 4); (s_lift, 1); (s_lift_cell, 2)] &&
  forallb (fun k => match rows (structure (mk_st k false 1 0)) (dx E (d_ty star d_nil)) with None => true | Some _ => false end)
    [s_unit; s_unit_beta].
(* The old core, with the groupoid datum at k = 1, 2, 3, is refused: the new Core(Y) has
   plain entries (Core/CoreCan.v) *)
Definition E_g2 := with_data Ec [(1, grpd2 st_ rl_)].
Definition E_g3 := with_data Ec [(1, grpd_k st_ rl_ 2)].
Example grpd_last_refused : forallb no_row [Eg; E_g2; E_g3] = true.
Proof. vm_compute. reflexivity. Qed.
Example grpd_last_data : data_ok st_ rl_ (same_head (fun a : Empty_set => match a with end)) Kernel.multimap false 1 Ec (after 3 Eg) = false.
Proof. apply no_last_data. Qed.
(* The same entries with a plain index are no data: the index goes to Core/Structures.v,
   which refuses (Y; W; e; c; r) as a last signature, since c starts at C₁W, not at a carrier *)
Example plain_is_not_data : rows (structure (mk_st s_form false 1 1)) (d_ctx Eg [] d_nil) =
  Structures.st_rows st_ rl_ bare_same Kernel.multimap (mk_st s_form false 1 1) (d_ctx Eg [] d_nil).
Proof. reflexivity. Qed.
Example plain_old_core_refused : rows (structure (mk_st s_form false 1 1)) (d_ctx Eg [] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.

(* Regression: trunc n on the carrier of a last signature is refused, at every
   n here and at every row. With it, Δ := (Y; X; ι : X → Y), X trunc −2, would
   give for every point y : ⊤ → Y (⊤ has the datum) a lift [y] : ⊤ → U with
   [y] ; ι ≡ y. U is contractible, so [y₀] ≡ [y₁], and so y₀ ≡ y₁ for any two
   points of any Y: false at Y = ⊤ ⊔ ⊤. At n = −1 the same argument holds, and
   at n = 0 the circle gives a set with the circle's points. Since 2026-12-23 no grade at all
   is allowed on a last carrier, so these hold with grpd_k refused too. *)
Definition E_m2 := with_data Ec [(1, trunc_m2 st_)].
Definition E_prop := with_data Ec [(1, trunc_m1 st_)].
Definition E_set := with_data Ec [(1, trunc_0 st_)].
Definition E_t1 := with_data Ec [(1, trunc_1 st_)].
Definition E_both := with_data Ec [(1, grpd1 st_ rl_); (1, trunc_0 st_)].
Example trunc_last_refused : forallb no_row [E_m2; E_prop; E_set; E_t1; E_both] = true.
Proof. vm_compute. reflexivity. Qed.
Definition E_t2 := with_data Ec [(1, trunc_n st_ 2)].
Example trunc2_last_refused : no_row E_t2 = true. Proof. vm_compute. reflexivity. Qed.
(* Without data, (Y; W; e : W → Y) is a last signature, whose structure is Y itself *)
Example undata_is_last : checks Y1 (former (structure (mk_st s_form false 1 1)) (d_ctx Ec [] d_nil) (ids 1)) star = true. Proof. vm_compute. reflexivity. Qed.

(* First signatures with data: the free groupoid |W| and the truncations ‖A‖_n *)
Definition hf k i E s : Tm name := former (structure (mk_st k true 1 i)) (dx E d_nil) s.
(* (W; X; η : W → X), then X's grpd_1 datum *)
Definition Ef := ctx [star; star; ar 0 1].
Definition Efg := with_data Ef [(1, grpd1 st_ rl_)].
Definition FW := hf s_form 1 Efg (ids 1).
Definition eta := hf s_gen 2 Efg (ids 1).
Example free_groupoid_formed : checks Y1 FW star = true. Proof. vm_compute. reflexivity. Qed.
Example eta_typed : checks Y1 eta (arr star (var 0) FW) = true. Proof. vm_compute. reflexivity. Qed.
Example free_groupoid_datum : checks Y1 (hf s_gen 3 Efg (ids 1)) (datum_c st_ FW) = true. Proof. vm_compute. reflexivity. Qed.
(* and r : |c| ≡ u at C₁|W|, with c the entry before it *)
Definition gsubF := sub_extend (sub_extend (sub_extend (ids 1) FW) eta) (hf s_gen 3 Efg (ids 1)).
Example free_groupoid_datum_r : checks Y1 (hf s_gen 4 Efg (ids 1)) (subst_ty (datum_r st_ rl_ (var 1) 3) gsubF) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma free_groupoid_datum_wf : ok_tm name T Y1 (hf s_gen 3 Efg (ids 1)) (datum_c st_ FW).
Proof. exact (snd (checks_sound _ _ 60 _ _ _ free_groupoid_datum)). Qed.
(* The lift into a groupoid Z with f : W → Z: |W| → Z, with η ; [σ] ≡ f *)
Definition flift := hf s_lift 1 Efg (ids 5).
Example free_lift : checks Efg flift (arr star FW (var 1)) = true. Proof. vm_compute. reflexivity. Qed.
Definition gsF := gen_sub st_ true 1 (dx Efg d_nil) Efg.
Example free_lift_cell : checks Efg (usual_cell st_ rl_ bare_same Kernel.multimap 1 Ef 2 (ar 0 1) gsF (ids 3) (fun k => hf s_lift k Efg (ids 5)) (fun d => hf s_lift_cell d Efg (ids 5)))
  (eqv (arr star (var 0) (var 1)) (comp (var 0) FW eta (var 1) flift) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example free_unit : checks Y1 (usual_unit_d st_ rl_ bare_same Kernel.multimap true 1 1 Ef (after 3 Efg))
  (eqv (arr star FW FW) (hf s_lift 1 Efg (sub_extend (sub_extend (sub_extend (sub_extend (ids 1) FW) eta) (hf s_gen 3 Efg (ids 1))) (hf s_gen 4 Efg (ids 1)))) (unit_ star FW)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit) for |W|: C := [τ]_X ≡ h_X *)
Definition Cf : Ty name := eqv (arr star FW (var 1)) (hf s_lift 1 Efg (ids 5)) (var 5).
Example free_unit_row : at_arity (structure (mk_st s_unit true 1 0)) (dx Efg (d_ty Cf d_nil)) = true.
Proof. vm_compute. reflexivity. Qed.
Example free_unit_beta_row : at_arity (structure (mk_st s_unit_beta true 1 0)) (dx Efg (d_ty Cf d_nil)) = true.
Proof. vm_compute. reflexivity. Qed.
Example free_data_shown : data_ok st_ rl_ (same_head (fun a : Empty_set => match a with end)) Kernel.multimap true 1 Ef (after 3 Efg) = true.
Proof. vm_compute. reflexivity. Qed.
Example free_datum_context_ok : ctx_ok Efg = true. Proof. vm_compute. reflexivity. Qed.
(* (unit) has no component at the datum: the context is Efg, then h_X and the cell of h at η *)
Example free_unit_context : option_map (fun r => len (arity r)) (rows (structure (mk_st s_unit true 1 0)) (dx Efg (d_ty Cf d_nil))) = Some 8.
Proof. vm_compute. reflexivity. Qed.
(* over a frame (W, Q) → (W), with C := X → Q, though Q is not a parameter of the signature.
   Refused: a frame whose map is not a substitution into (W, Q) *)
Definition framed_f (y : Tm name) := dx Efg (d_ctx (extend (extend empty star) star) [] (d_sub (sub_extend sub_empty y) (d_ty (arr star (var 2) (var 1)) d_nil))).
Example free_unit_framed : at_arity (structure (mk_st s_unit true 1 0)) (framed_f (var 0)) && at_arity (structure (mk_st s_unit_beta true 1 0)) (framed_f (var 0)) = true.
Proof. vm_compute. reflexivity. Qed.
Example free_unit_framed_wrong : at_arity (structure (mk_st s_unit true 1 0)) (framed_f (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.
(* the old row's name, at a carrier with the signature as index, is gone *)
Example free_no_old_unit : rows (structure (mk_st s_unit true 1 1)) (dx Efg d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* The 2- and 3-groupoid data on a first carrier: |W|₂ and |W|₃ *)
Example free_g2 : checks Y1 (hf s_form 1 (with_data Ef [(1, grpd2 st_ rl_)]) (ids 1)) star = true. Proof. vm_compute. reflexivity. Qed.
Example free_g3 : checks Y1 (hf s_form 1 (with_data Ef [(1, grpd_k st_ rl_ 2)]) (ids 1)) star = true. Proof. vm_compute. reflexivity. Qed.
(* Refused on a first signature: *)
(* a "datum" whose c is an arrow, with c ≡ u: a well-typed context, and no grade's datum *)
Definition ab1 := arr (arr star (cot st_ (var 1)) (var 1)) (end_a st_ (var 1)) (end_b st_ (var 1)).
Definition Ef_arrow := ctx [star; star; ar 0 1; ab1; eqv ab1 (var 3) (ucell st_ (var 1))].
Example arrow_datum_context_ok : ctx_ok Ef_arrow = true. Proof. vm_compute. reflexivity. Qed.
Example arrow_datum_form_refused : rows (structure (mk_st s_form true 1 1)) (dx Ef_arrow d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* data at the parameter W, not a carrier *)
Definition E_at_param := with_data Ef [(0, grpd1 st_ rl_)].
Example data_at_parameter : rows (structure (mk_st s_form true 1 1)) (dx E_at_param d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* (Y; W; e : W → Y) is a first signature, W over the object Y, but with data at W it is not
   (Core/StructuresGrpd.v, [data_ok]) *)
Example over_object_formed : at_arity (structure (mk_st s_form true 1 1)) (d_ctx Ec [] d_nil) = true.
Proof. vm_compute. reflexivity. Qed.
Example data_on_first : rows (structure (mk_st s_form true 1 1)) (dx Eg d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* half a datum: only c, not r *)
Example half_datum : rows (structure (mk_st s_form true 1 1)) (d_ctx Ef [] (d_ctx (after 3 (Brep.take 4 Efg)) [] d_nil)) = None.
Proof. vm_compute. reflexivity. Qed.
(* labels are not read any more *)
Example label_refused : rows (structure (mk_st s_form true 1 1)) (d_ctx Ef [1] d_nil) = None.
Proof. vm_compute. reflexivity. Qed.
(* Refused: the lift into a Z that is not given as a groupoid *)
Example free_lift_needs_datum : checks Ef (hf s_lift 1 Efg (ids 3)) (arr star FW (var 1)) = false.
Proof. vm_compute. reflexivity. Qed.
(* ‖A‖₀ and ‖A‖₋₁, and the lift of ‖A‖₀ into a set *)
Definition Eset := with_data Ef [(1, trunc_0 st_)].
Definition Eprop := with_data Ef [(1, trunc_m1 st_)].
Example set_truncation : checks Y1 (hf s_form 1 Eset (ids 1)) star = true. Proof. vm_compute. reflexivity. Qed.
Example prop_truncation : checks Y1 (hf s_form 1 Eprop (ids 1)) star = true. Proof. vm_compute. reflexivity. Qed.
Example set_truncation_lift : checks Eset (hf s_lift 1 Eset (ids 5)) (arr star (hf s_form 1 Eset (ids 1)) (var 1)) = true.
Proof. vm_compute. reflexivity. Qed.
