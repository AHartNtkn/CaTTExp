(* The pullback-to-comma comparison followed by comma-to-pullback
   is the identity on the pullback. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Cells Core.Desc Core.LastLifts Core.Subst
  Core.Structures Core.StructureNames Core.GroupoidPullback Core.GroupoidFibrations.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops.
From CaTTExp Require Import Core.CommaLiftComparison Core.CommaPullbackFusion.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation G := groupoid_span_context.
Local Definition span := [A; B; f; R; u].
Local Definition P := pull st A B f R u.
Local Definition E := ext_head st true A B f R u.
Local Definition e := p_up st A B f R u.
Local Definition r := p_down st A B f R u.
Local Definition rho := p_cell st A B f R u.
Local Definition left_end := comp P A e B f.
Local Definition right_end := comp P R r B u.
Local Definition cone_type := eqv (hom P B) left_end right_end.
Local Definition directed_rho := arrow_of cell (hom P B) left_end right_end rho.
Local Definition comma_args := subs (span ++ [P; e; r; directed_rho; v 5; v 6]).
Local Definition roundtrip_args := subs [B; v 5; v 6; P; left_end; right_end; rho].
Local Definition q := mp P E pullback_to_comma.
Local Definition p := mp E P comma_to_pullback.
Local Definition left_cmp := subst_tm groupoid_comma_lift_left comma_args.
Local Definition right_cmp := subst_tm groupoid_comma_lift_right comma_args.
Local Definition comma_index := sig_ix (ext_sig true (K := K)).
Local Definition comma_entry i := at_head st s_gen false 5 i comma_index (subs span).
Local Definition E_left := comp E A (comma_entry 6) B f.
Local Definition E_right := comp E R (comma_entry 7) B u.
Local Definition E_converted := subst_tm phi_bar
  (subs [B; v 5; v 6; E; E_left; E_right; comma_entry 8]).
Local Definition fusion_prefix :=
  subs (span ++ [P; e; r; rho; E; comma_entry 6; comma_entry 7; E_converted;
    tm q; left_cmp; right_cmp]).

Local Lemma comma_args_ok : ok_sub K bare_kernel G comma_args groupoid_comma_lift_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma roundtrip_args_ok : ok_sub K bare_kernel G roundtrip_args groupoid_path_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.
Local Lemma fusion_prefix_ok : ok_sub K bare_kernel G fusion_prefix comma_pullback_fusion_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition compatibility_context :=
  let T := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; T; T; T; T;
    eqv T (v 5) (v 4); eqv T (v 6) (v 5); eqv T (v 6) (v 7)].
Local Definition compatibility_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 7).
Local Definition compatibility :=
  coh_ cell compatibility_context compatibility_type (ids 11).
Local Lemma compatibility_ok : ok_tm K bare_kernel compatibility_context compatibility compatibility_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition compatibility_prefix :=
  subs [P; B; left_end; right_end; rho; subst_tm groupoid_path_round_trip roundtrip_args;
    subst_tm groupoid_comma_lift_carried_path comma_args; subst_tm (pf PullLiftLoops.Fsol) fusion_prefix].
Local Definition fusion_type := subst_ty compatibility_type compatibility_prefix.
Local Lemma compatibility_prefix_ok :
  ok_sub K bare_kernel G compatibility_prefix (Brep.take 8 compatibility_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma compatible : { c : Tm K & ok_tm K bare_kernel G c fusion_type }.
Proof.
  destruct groupoid_path_round_trip_ok as [roundtrip typed_roundtrip].
  destruct groupoid_comma_lift_comparison as [comma typed_comma].
  pose (at_roundtrip := subst_tm roundtrip roundtrip_args).
  pose (at_comma := subst_tm comma comma_args).
  pose (at_normalized := subst_tm comma_carried_cone_normalization fusion_prefix).
  pose proof (tm_subst K bare_kernel _ _ _ roundtrip_args_ok eq_refl _ _ typed_roundtrip) as roundtrip_ok.
  pose proof (tm_subst K bare_kernel _ _ _ comma_args_ok eq_refl _ _ typed_comma) as comma_ok.
  pose proof (tm_subst K bare_kernel _ _ _ fusion_prefix_ok eq_refl _ _
    comma_carried_cone_normalization_ok) as normalized_ok.
  assert (args : ok_sub K bare_kernel G
    (sub_extend (sub_extend (sub_extend compatibility_prefix at_roundtrip) at_comma) at_normalized)
    compatibility_context).
  { apply ok_snoc; [apply ok_snoc; [apply ok_snoc|exact comma_ok]|exact normalized_ok].
    - exact compatibility_prefix_ok.
    - exact roundtrip_ok. }
  exists (subst_tm compatibility
    (sub_extend (sub_extend (sub_extend compatibility_prefix at_roundtrip) at_comma) at_normalized)).
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ compatibility_ok).
Qed.

Local Definition universal_lift := pair_ st A B f R u P e r rho.
Local Definition fusion_context := ctx_of PullLiftLoops.Ms.
Local Definition fusion_rule_type :=
  let Z := pull st (v 0) (v 1) (v 2) (v 3) (v 4) in
  eqv (hom (v 5) Z)
    (comp (v 5) (v 9) (v 13) Z (pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) (v 9) (v 10) (v 11) (v 12)))
    (pair_ st (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).
Local Lemma fusion_rule_ok : ok_tm K bare_kernel fusion_context PullLiftLoops.PFs fusion_rule_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition universal_unit :=
  last_unit st cell bare_same (@multimap Empty_set) 5 PullLifts.PS span.
Local Lemma universal_unit_ok : ok_tm K bare_kernel G universal_unit
  (eqv (hom P P) universal_lift (unit_ star P)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition join_context :=
  let H := ob 0 0 in ctx_of [star; H; H; eqv H (v 1) (v 2); eqv H (v 2) (unit_ star (v 0))].
Local Definition join_type := eqv (ob 0 0) (v 1) (unit_ star (v 0)).
Local Definition join := coh_ cell join_context join_type (ids 5).
Local Lemma join_ok : ok_tm K bare_kernel join_context join join_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Definition join_prefix := subs [P; tm (cmp q p); universal_lift].
Local Lemma join_prefix_ok : ok_sub K bare_kernel G join_prefix (Brep.take 3 join_context).
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60) (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Theorem pullback_comma_round_trip :
  { c : Tm K & ok_tm K bare_kernel G c (eqv (hom P P) (tm (cmp q p)) (unit_ star P)) }.
Proof.
  destruct compatible as [w typed].
  assert (args : ok_sub K bare_kernel G (sub_extend fusion_prefix w) fusion_context).
  { apply ok_snoc; [exact fusion_prefix_ok|exact typed]. }
  pose proof (tm_subst K bare_kernel _ _ _ args eq_refl _ _ fusion_rule_ok) as fused.
  pose (fusion := subst_tm PullLiftLoops.PFs (sub_extend fusion_prefix w)).
  assert (join_args : ok_sub K bare_kernel G (sub_extend (sub_extend join_prefix fusion) universal_unit) join_context).
  { apply ok_snoc; [apply ok_snoc; [exact join_prefix_ok|exact fused]|exact universal_unit_ok]. }
  exact (existT _ _ (tm_subst K bare_kernel _ _ _ join_args eq_refl _ _ join_ok)).
Qed.

Print Assumptions pullback_comma_round_trip.
