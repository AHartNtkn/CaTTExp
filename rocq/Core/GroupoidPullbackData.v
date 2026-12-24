(* A pullback of groupoids is a retract of its free groupoid.
   The compared path through the base is extended with its unit law. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Contract Core.Cells Core.Subst Core.Equations Core.CarrierData
  Core.Desc Core.LastLifts.
From CaTTExp Require Core.PullLiftLoops Core.PullLifts.
From CaTTExp Require Import Core.FreeGroupoidMaps Core.GroupoidRetract Core.BinaryProductGroupoid.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation L := (pull st A B p R u).
Local Definition F := free_groupoid_object L.
Local Definition eta := mp L F (free_groupoid_unit L).
Local Definition left := mp L A (p_up st A B p R u).
Local Definition right := mp L R (p_down st A B p R u).
Local Definition left_leg := mp A B p.
Local Definition right_leg := mp R B u.

Definition pullback_groupoids_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1;
    datum_c st A; datum_r st cell A 5;
    datum_c st B; datum_r st cell B 7;
    datum_c st R; datum_r st cell R 9].

Local Definition left_args := subs [L; A; tm left; v 5; v 6].
Local Definition right_args := subs [L; R; tm right; v 9; v 10].
Local Definition left_factor := mp F A (free_groupoid_factor left_args).
Local Definition right_factor := mp F R (free_groupoid_factor right_args).
Local Definition left_factor_law :=
  eqn L A (tm (cmp eta left_factor)) (tm left)
    (subst_tm free_groupoid_factor_comparison left_args).
Local Definition right_factor_law :=
  eqn L R (tm (cmp eta right_factor)) (tm right)
    (subst_tm free_groupoid_factor_comparison right_args).
Local Definition left_edge := post_ cell (turn cell left_factor_law) left_leg.
Local Definition right_edge := post_ cell (turn cell right_factor_law) right_leg.
Local Definition middle_left := assoc cell eta left_factor left_leg.
Local Definition middle_right := assoc cell eta right_factor right_leg.
Local Definition cone :=
  eqn L B (tm (cmp left left_leg)) (tm (cmp right right_leg)) (p_cell st A B p R u).
Local Definition comparison_over_L :=
  path cell (turn cell middle_left) [turn cell left_edge; cone; right_edge; middle_right].
Local Definition over_args :=
  subs [L; B; v 7; v 8; tm (cmp left_factor left_leg); tm (cmp right_factor right_leg); pf comparison_over_L].
Local Definition comparison_over_F :=
  eqn F B (tm (cmp left_factor left_leg)) (tm (cmp right_factor right_leg))
    (subst_tm free_groupoid_maps_path over_args).
Local Definition comparison_pre := pre_ cell eta comparison_over_F.

Local Definition cone_compatibility (a b c d e f : eq_ (K := K)) law :=
  let step x y i := eqn (v 0) (v 1) (v x) (v y) (v i) in
  let a0 := step 2 3 8 in
  let b0 := step 3 4 9 in
  let c0 := step 2 5 10 in
  let d0 := step 5 6 11 in
  let e0 := step 6 7 12 in
  let f0 := step 4 7 13 in
  let solution := path cell (turn cell b0) [turn cell a0; c0; d0; e0] in
  let comparison := path cell a0 [b0; f0; turn cell e0; turn cell d0] in
  FibData.under cell
    [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; ob 0 1; ob 0 1;
      eq_ty a0; eq_ty b0; eq_ty c0; eq_ty d0; eq_ty e0; eq_ty f0;
      eqv (eq_ty f0) (pf f0) (pf solution)]
    (eq_ty c0) (pf c0) (pf comparison)
    [from a; to a; lhs a; rhs a; rhs b; rhs c; rhs d; rhs e;
      pf a; pf b; pf c; pf d; pf e; pf f; law].

Local Definition fusion_law :=
  cone_compatibility left_edge middle_left cone right_edge middle_right comparison_pre
    (subst_tm free_groupoid_maps_path_over over_args).
Local Definition fusion_arguments :=
  subs [A; B; p; R; u; L; tm left; tm right; pf cone;
    F; tm left_factor; tm right_factor; pf comparison_over_F;
    tm eta; pf (turn cell left_factor_law); pf (turn cell right_factor_law); fusion_law].
Local Definition from_reflection :=
  mp F L (pair_ st A B p R u F (tm left_factor) (tm right_factor) (pf comparison_over_F)).
Local Definition round_trip := cmp eta from_reflection.
Local Definition canonical_lift := pair_ st A B p R u L (tm left) (tm right) (pf cone).
Local Definition fusion :=
  eqn L L (tm round_trip) canonical_lift (subst_tm PullLiftLoops.PFs fusion_arguments).
Local Definition unit :=
  eqn L L canonical_lift (tm (id_ L))
    (last_unit st cell bare_same (@multimap Empty_set) 5 pull_sig [A; B; p; R; u]).

Definition pullback_reflection_retraction := pf (thn cell fusion unit).

Theorem pullback_reflection_retraction_ok :
  ok_tm K bare_kernel pullback_groupoids_context pullback_reflection_retraction
    (eqv (hom L L) (tm round_trip) (tm (id_ L))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition retract_arguments :=
  subs [L; F; tm eta; tm from_reflection; pullback_reflection_retraction;
    free_groupoid_comparison L; free_groupoid_arrow_law L].
Local Lemma retract_arguments_ok :
  ok_sub K bare_kernel pullback_groupoids_context retract_arguments groupoid_retract_context.
Proof.
  apply ok_snoc; [|].
  2: { refine (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60) _ _ _ _). vm_compute. reflexivity. }
  apply ok_snoc; [|].
  2: { refine (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60) _ _ _ _). vm_compute. reflexivity. }
  apply ok_snoc; [|exact pullback_reflection_retraction_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition pullback_groupoid_comparison := subst_tm groupoid_retract_path retract_arguments.
Definition pullback_groupoid_arrow_law := subst_tm groupoid_retract_beta retract_arguments.

Theorem pullback_groupoid_data :
  (ok_tm K bare_kernel pullback_groupoids_context pullback_groupoid_comparison (datum_c st L) *
   ok_tm K bare_kernel pullback_groupoids_context pullback_groupoid_arrow_law
     (subst_ty (datum_r st cell L 11) (sub_extend (ids 11) pullback_groupoid_comparison)))%type.
Proof.
  destruct groupoid_retract_data as [path beta]. split.
  - exact (tm_subst K bare_kernel _ _ _ retract_arguments_ok eq_refl _ _ path).
  - exact (tm_subst K bare_kernel _ _ _ retract_arguments_ok eq_refl _ _ beta).
Qed.

Print Assumptions pullback_reflection_retraction_ok.
Print Assumptions pullback_groupoid_data.


Local Lemma pullback_groupoid_object_ok : ok_tm K bare_kernel pullback_groupoids_context L star.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition groupoid_pullback_at D (a b r : groupoid_at D) p u
    (typed_p : ok_tm K bare_kernel D p (hom (groupoid_object a) (groupoid_object b)))
    (typed_u : ok_tm K bare_kernel D u (hom (groupoid_object r) (groupoid_object b))) :
    groupoid_at D.
Proof.
  set (args := subs [groupoid_object a; groupoid_object b; p; groupoid_object r; u;
    groupoid_comparison a; groupoid_arrow_law a; groupoid_comparison b; groupoid_arrow_law b;
    groupoid_comparison r; groupoid_arrow_law r]).
  assert (typed : ok_sub K bare_kernel D args pullback_groupoids_context).
  { unfold args. apply ok_snoc; [|exact (groupoid_arrow_law_ok _ r)].
    apply ok_snoc; [|exact (groupoid_comparison_ok _ r)].
    apply ok_snoc; [|exact (groupoid_arrow_law_ok _ b)].
    apply ok_snoc; [|exact (groupoid_comparison_ok _ b)].
    apply ok_snoc; [|exact (groupoid_arrow_law_ok _ a)].
    apply ok_snoc; [|exact (groupoid_comparison_ok _ a)].
    apply ok_snoc; [|exact typed_u].
    apply ok_snoc; [|exact (groupoid_object_ok _ r)].
    apply ok_snoc; [|exact typed_p].
    apply ok_snoc; [|exact (groupoid_object_ok _ b)].
    apply ok_snoc; [constructor|exact (groupoid_object_ok _ a)]. }
  destruct pullback_groupoid_data as [comparison comparison_law].
  refine {| groupoid_object := subst_tm L args;
            groupoid_comparison := subst_tm pullback_groupoid_comparison args;
            groupoid_arrow_law := subst_tm pullback_groupoid_arrow_law args |}.
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ pullback_groupoid_object_ok).
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ comparison).
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ comparison_law).
Defined.

Print Assumptions groupoid_pullback_at.
