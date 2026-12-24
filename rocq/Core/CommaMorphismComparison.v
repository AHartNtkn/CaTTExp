(* Display the three comparisons of a morphism of ordinary comma cones. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Structures Core.StructureNames
  Core.Subst Core.FamilySections Core.CarrierData Core.GroupoidFibrations
  Core.GroupoidArrowWhiskering.
From CaTTExp Require Import Core.GroupoidArrowBoundary.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition signature := ext_sig true (K := K).

Definition comma_morphism_context :=
  ncx st cell bare_same (@multimap Empty_set) 5 signature 9.

Local Definition params := map v (seq 0 5).
Local Definition source := map v (seq 5 4).
Local Definition target := map v (seq 9 4).
Local Definition morphism := map v (seq 13 4).

Definition comma_left_leg_comparison := enX 1 source target morphism params.
Definition comma_right_leg_comparison := enX 2 source target morphism params.
Definition comma_arrow_comparison := cellX source target morphism params.

Definition comma_leg_comparison_type i :=
  eqv (hom (v 5) (v (tgX i))) (v (5 + i))
    (comp (v 5) (v 9) (v 13) (v (tgX i)) (v (9 + i))).

Theorem comma_left_leg_comparison_ok :
  ok_tm K bare_kernel comma_morphism_context comma_left_leg_comparison (comma_leg_comparison_type 1).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem comma_right_leg_comparison_ok :
  ok_tm K bare_kernel comma_morphism_context comma_right_leg_comparison (comma_leg_comparison_type 2).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem comma_arrow_comparison_ok :
  ok_tm K bare_kernel comma_morphism_context comma_arrow_comparison CmX.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions comma_left_leg_comparison_ok.
Print Assumptions comma_right_leg_comparison_ok.
Print Assumptions comma_arrow_comparison_ok.

Definition groupoid_comma_morphism_context :=
  extend (extend comma_morphism_context (datum_c st (v 1))) (datum_r st cell (v 1) 17).

Local Definition boundary_arguments :=
  subs [v 1; v 17; v 18; v 5; legX 1 source params;
    comp (v 5) (v 9) (v 13) (v 1) (legX 1 target params);
    comp (v 5) (v 9) (v 13) (v 1) (legX 2 target params);
    legX 2 source params;
    acX 1 source target (v 13) comma_left_leg_comparison params;
    lwhisker (v 5) (v 9) (v 13) (v 1) (legX 1 target params) (legX 2 target params) (v 12);
    acX 2 source target (v 13) comma_right_leg_comparison params;
    v 8; comma_arrow_comparison].

Local Lemma boundary_arguments_ok :
  ok_sub K bare_kernel groupoid_comma_morphism_context boundary_arguments
    groupoid_arrow_boundary_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition comma_morphism_carried_path := subst_tm groupoid_moved_path boundary_arguments.
Definition comma_morphism_converted_path := subst_tm groupoid_converted_boundary boundary_arguments.

Theorem comma_morphism_path_comparison :
  { p : Tm K & ok_tm K bare_kernel groupoid_comma_morphism_context p
      (eqv (eqv (hom (v 5) (v 1)) (legX 1 source params) (legX 2 source params))
        comma_morphism_carried_path comma_morphism_converted_path) }.
Proof.
  destruct groupoid_arrow_boundary_ok as [p checked].
  exists (subst_tm p boundary_arguments).
  exact (tm_subst K bare_kernel _ _ _ boundary_arguments_ok eq_refl _ _ checked).
Qed.

Print Assumptions comma_morphism_path_comparison.

(* First convert the target cone arrow and then precompose it with the
   carrier map. This gives the same path as converting its whisker. *)
Local Definition whiskering_arguments :=
  subs [v 1; v 17; v 18; v 9; legX 1 target params; legX 2 target params;
    v 12; v 5; v 13].

Local Lemma whiskering_arguments_ok :
  ok_sub K bare_kernel groupoid_comma_morphism_context whiskering_arguments
    Precomposition.groupoid_arrow_precomposition_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition leg i cone := legX i cone params.
Local Definition source_end i := leg i source.
Local Definition target_end i := comp (v 5) (v 9) (v 13) (v 1) (leg i target).
Local Definition source_boundary := eqv (hom (v 5) (v 1)) (source_end 1) (source_end 2).
Local Definition target_boundary := eqv (hom (v 5) (v 1)) (target_end 1) (target_end 2).

Local Definition left_change := acX 1 source target (v 13) comma_left_leg_comparison params.
Local Definition right_change := acX 2 source target (v 13) comma_right_leg_comparison params.
Local Definition carry_path p :=
  path_with_endpoint_changes (v 5) (v 1) (source_end 1) (target_end 1)
    (target_end 2) (source_end 2) left_change p right_change.
Local Definition converted_target :=
  subst_tm phi_bar (subs [v 1; v 17; v 18; v 9; leg 1 target; leg 2 target; v 12]).
Local Definition precomposed :=
  pf (pre_ cell (mp (v 5) (v 9) (v 13))
    (eqn (v 9) (v 1) (leg 1 target) (leg 2 target) converted_target)).
Local Definition converted_whisker :=
  subst_tm phi_bar (subs [v 1; v 17; v 18; v 5; target_end 1; target_end 2;
    lwhisker (v 5) (v 9) (v 13) (v 1) (leg 1 target) (leg 2 target) (v 12)]).

Local Definition endpoint_change_context :=
  ctx_of [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1;
    eqv (ob 0 1) (v 2) (v 3); eqv (ob 0 1) (v 5) (v 4);
    eqv (ob 0 1) (v 3) (v 4); eqv (ob 0 1) (v 3) (v 4);
    eqv (eqv (ob 0 1) (v 3) (v 4)) (v 8) (v 9)].
Local Definition carry_generic p :=
  path_with_endpoint_changes (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) p (v 7).
Local Definition change_middle :=
  coh_ cell endpoint_change_context (eqv (eqv (ob 0 1) (v 2) (v 5))
    (carry_generic (v 8)) (carry_generic (v 9))) (ids 11).
Local Lemma change_middle_ok :
  ok_tm K bare_kernel endpoint_change_context change_middle
    (eqv (eqv (ob 0 1) (v 2) (v 5)) (carry_generic (v 8)) (carry_generic (v 9))).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition change_middle_arguments p :=
  subs [v 5; v 1; source_end 1; target_end 1; target_end 2; source_end 2;
    left_change; right_change; precomposed; converted_whisker; p].
Local Lemma change_middle_arguments_ok p :
  ok_tm K bare_kernel groupoid_comma_morphism_context p
    (eqv target_boundary precomposed converted_whisker) ->
  ok_sub K bare_kernel groupoid_comma_morphism_context (change_middle_arguments p)
    endpoint_change_context.
Proof.
  intros compared.
  apply ok_snoc; [|exact compared].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.


Local Definition compare_three_paths_context :=
  let P := eqv (ob 0 1) (v 2) (v 3) in
  ctx_of [star; star; ob 0 1; ob 0 1; P; P; P; eqv P (v 4) (v 5); eqv P (v 5) (v 6)].
Local Definition compare_three_paths_type := eqv (eqv (ob 0 1) (v 2) (v 3)) (v 4) (v 6).
Local Definition compare_three_paths :=
  coh_ cell compare_three_paths_context compare_three_paths_type (ids 9).
Local Lemma compare_three_paths_ok :
  ok_tm K bare_kernel compare_three_paths_context compare_three_paths compare_three_paths_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition comma_morphism_precomposed_path := carry_path precomposed.

Theorem comma_morphism_precomposed_path_comparison :
  { p : Tm K & ok_tm K bare_kernel groupoid_comma_morphism_context p
      (eqv source_boundary comma_morphism_precomposed_path comma_morphism_converted_path) }.
Proof.
  destruct Precomposition.groupoid_arrow_precomposition_ok as [whiskering typed_whiskering].
  pose proof (tm_subst K bare_kernel _ _ _ whiskering_arguments_ok eq_refl _ _ typed_whiskering)
    as whiskered.
  pose proof (tm_subst K bare_kernel _ _ _ (change_middle_arguments_ok _ whiskered)
    eq_refl _ _ change_middle_ok) as carried.
  destruct comma_morphism_path_comparison as [compared typed_compared].
  pose (prefix := subs [v 5; v 1; source_end 1; source_end 2;
    comma_morphism_precomposed_path; comma_morphism_carried_path; comma_morphism_converted_path]).
  assert (typed_prefix : ok_sub K bare_kernel groupoid_comma_morphism_context prefix
     (Brep.take 7 compare_three_paths_context)).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (typed_args : ok_sub K bare_kernel groupoid_comma_morphism_context
    (sub_extend (sub_extend prefix (subst_tm change_middle
      (change_middle_arguments (subst_tm whiskering whiskering_arguments)))) compared) compare_three_paths_context).
  { apply ok_snoc; [apply ok_snoc; [exact typed_prefix|exact carried]|exact typed_compared]. }
  exact (existT _ _ (tm_subst K bare_kernel _ _ _ typed_args eq_refl _ _ compare_three_paths_ok)).
Qed.

Print Assumptions comma_morphism_precomposed_path_comparison.
