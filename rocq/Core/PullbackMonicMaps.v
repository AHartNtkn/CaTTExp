(* A pullback of a monic map has the ordinary diagonal and its
   prescribed comparison over the new base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells
  Core.PointMorphisms Core.PullbackMonic.
From CaTTExp Require Core.CoverPoints Core.PullLifts.
From CaTTExp Require Import Core.PullbackReconstruction.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation path := (path cell).
Local Abbreviation thn := (thn cell).
Local Abbreviation post_ := (post_ cell).
Local Abbreviation turn := (turn cell).
Local Definition nt (l : list (Tm K)) i := nth i l (v 0).

Section Whisker.
Context (a b c : eq_ (K := K)) (m : map_ (K := K)).
Local Definition a0 := eqvv 0 1 (v 2) (v 3) 4.
Local Definition b0 := eqvv 0 1 (v 3) (v 5) 6.
Local Definition c0 := eqvv 0 1 (v 7) (v 5) 8.
Local Definition m0 := mpv 1 9 10.
Local Definition lhs0 := post_ (path a0 [b0; turn c0]) m0.
Local Definition rhs0 := path (post_ a0 m0) [post_ b0 m0; turn (post_ c0 m0)].
Definition project_join :=
  FibData.under cell
    [star; star; ob 0 1; ob 0 1; eq_ty a0; ob 0 1; eq_ty b0;
      ob 0 1; eq_ty c0; star; ob 1 9]
    (eq_ty lhs0) (pf lhs0) (pf rhs0)
    [from a; to a; lhs a; rhs a; pf a; rhs b; pf b; lhs c; pf c; cod_ m; tm m].
End Whisker.

Local Abbreviation E := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).
Local Abbreviation M := (pull st E B p R u).
Local Abbreviation D := (pull st E B p E p).
Local Definition out := mp M R (p_down st E B p R u).
Local Definition g1 := mp W M (v 6).
Local Definition g2 := mp W M (v 7).
Local Definition over_base := eqn W R (tm (cmp g1 out)) (tm (cmp g2 out)) (v 8).
Local Definition diagonal := eqn D E (p_up st E B p E p) (p_down st E B p E p) (v 9).
Local Definition projected_diagonal := post_ diagonal (mp E B p).

Definition monic_pullback_maps_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; hom W M; hom W M;
    eq_ty over_base; eq_ty diagonal;
    eqv (eq_ty projected_diagonal) (pf projected_diagonal) (p_cell st E B p E p)].

Local Definition parameters g := subs [E; B; p; R; u; W; tm g].
Local Definition cone g :=
  let s := parameters g in
  [W; subst_tm reconstructed_left s; subst_tm reconstructed_right s;
    subst_tm reconstructed_cell s].
Local Definition bridge g :=
  let s := parameters g in
  eqn W M (tm g) (subst_tm reconstructed_map s) (subst_tm pullback_reconstruction s).
Local Definition base_span := [E; B; p; R; u].
Local Definition at_base g := lk 5 PullLifts.PS base_span (cone g) 7 R.

Local Definition b1 := bridge g1.
Local Definition b2 := bridge g2.
Local Definition k1 := at_base g1.
Local Definition k2 := at_base g2.
Local Definition t1 := post_ b1 out.
Local Definition t2 := post_ b2 out.
Local Definition beta := path k1 [turn t1; over_base; t2; turn k2].
Local Definition compare_args :=
  subs [E; B; p; R; u; W; nt (cone g1) 1; nt (cone g1) 2;
    nt (cone g2) 1; nt (cone g2) 2; nt (cone g2) 3; nt (cone g1) 3;
    pf beta; pf diagonal; v 10].
Local Definition lifted_comparison :=
  eqn W M (rhs b1) (rhs b2) (subst_tm monic_pullback_cones_comparison compare_args).

Definition monic_pullback_maps_comparison :=
  pf (path b1 [lifted_comparison; turn b2]).

Local Definition lifted_projection := post_ lifted_comparison out.

Local Definition reconstructed_join_projection
    (b1 b2 c k1 k2 lift : eq_ (K := K)) (p : map_ (K := K)) (law : Tm K) :=
  let t1 := post_ b1 p in
  let t2 := post_ b2 p in
  let beta := path k1 [turn t1; c; t2; turn k2] in
  let middle := post_ lift p in
  let normalized :=
    CoverPoints.calc [(0, false, k1); (0, false, t1); (2, true, c);
        (3, true, t2); (4, false, k2)]
      [(1, 5, beta, (fun g _ => path (g 0) [turn (g 1); g 2; g 3; turn (g 4)]),
          refl_ cell (eq_ty beta) (pf beta));
       (0, 4, middle, (fun g s => path (turn (g 0)) [s 0; g 4]), law)]
      (fun _ s => s 1) (fun g _ => path (turn (g 1)) [g 2; g 3]) in
  let projected := post_ (path b1 [lift; turn b2]) p in
  CoverPoints.calc [(0, true, t1); (0, true, c); (2, true, t2)]
    [(1, 3, middle, (fun g _ => path (turn (g 0)) [g 1; g 2]), normalized);
     (0, 2, projected, (fun g s => path (g 0) [s 0; turn (g 2)]), project_join b1 lift b2 p)]
    (fun _ s => s 1) (fun g _ => g 1).

Local Definition projected :=
  post_ (eqn W M (tm g1) (tm g2) monic_pullback_maps_comparison) out.
Local Lemma compare_args_ok :
  ok_sub K bare_kernel monic_pullback_maps_context compare_args monic_pullback_cones_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma bridge1_args_ok :
  ok_sub K bare_kernel monic_pullback_maps_context (parameters g1) pullback_reconstruction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Lemma bridge2_args_ok :
  ok_sub K bare_kernel monic_pullback_maps_context (parameters g2) pullback_reconstruction_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Local Definition joining_context : Ctx K :=
  ctx_of [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3);
    ob 0 1; eqv (ob 0 1) (v 3) (v 5); ob 0 1; eqv (ob 0 1) (v 7) (v 5)].
Local Definition join_arrows :=
  pf (path (eqvv 0 1 (v 2) (v 3) 4)
    [eqvv 0 1 (v 3) (v 5) 6; turn (eqvv 0 1 (v 7) (v 5) 8)]).
Local Lemma join_arrows_ok :
  ok_tm K bare_kernel joining_context join_arrows (eqv (ob 0 1) (v 2) (v 7)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem monic_pullback_maps_comparison_ok :
  ok_tm K bare_kernel monic_pullback_maps_context monic_pullback_maps_comparison
    (eqv (hom W M) (tm g1) (tm g2)).
Proof.
  assert (scope_reconstruct : ctx_in pullback_reconstruction_context = true)
    by (vm_compute; reflexivity).
  assert (scope_cones : ctx_in monic_pullback_cones_context = true)
    by (vm_compute; reflexivity).
  assert (scope_join : ctx_in joining_context = true)
    by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ bridge1_args_ok scope_reconstruct
    _ _ pullback_reconstruction_ok) as left_typed.
  pose proof (tm_subst K bare_kernel _ _ _ bridge2_args_ok scope_reconstruct
    _ _ pullback_reconstruction_ok) as right_typed.
  pose proof (tm_subst K bare_kernel _ _ _ compare_args_ok scope_cones
    _ _ monic_pullback_cones_comparison_ok) as comparison_typed.
  assert (args : ok_sub K bare_kernel monic_pullback_maps_context
    (subs [W; M; tm g1; rhs b1; pf b1; rhs b2; pf lifted_comparison; tm g2; pf b2])
    joining_context).
  { apply ok_snoc; [|exact right_typed].
    apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [|exact comparison_typed].
    apply ok_snoc; [|].
    2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
           (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
    apply ok_snoc; [|exact left_typed].
    apply ok_snoc; [|].
    2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
           (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
    apply ok_snoc; [|now apply ok_var].
    apply ok_snoc; [|].
    2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
           (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
    apply ok_snoc; [constructor|now apply ok_var]. }
  exact (tm_subst K bare_kernel _ _ _ args scope_join _ _ join_arrows_ok).
Qed.

Local Definition template_out := mpv 1 2 3.
Local Definition template_bridge1 := eqvv 0 1 (v 4) (v 6) 8.
Local Definition template_bridge2 := eqvv 0 1 (v 5) (v 7) 9.
Local Definition template_lift := eqvv 0 1 (v 6) (v 7) 10.
Local Definition template_c :=
  let t1 := post_ template_bridge1 template_out in
  let t2 := post_ template_bridge2 template_out in
  eqvv 0 2 (lhs t1) (lhs t2) 11.
Local Definition template_k1 :=
  let t := post_ template_bridge1 template_out in eqvv 0 2 (lhs t) (rhs t) 12.
Local Definition template_k2 :=
  let t := post_ template_bridge2 template_out in eqvv 0 2 (lhs t) (rhs t) 13.
Local Definition template_beta := path template_k1
  [turn (post_ template_bridge1 template_out); template_c;
    post_ template_bridge2 template_out; turn template_k2].
Local Definition template_projected :=
  post_ (path template_bridge1 [template_lift; turn template_bridge2]) template_out.
Local Definition projected_join_context :=
  ctx_of [star; star; star; ob 1 2; ob 0 1; ob 0 1; ob 0 1; ob 0 1;
    eq_ty template_bridge1; eq_ty template_bridge2; eq_ty template_lift;
    eq_ty template_c; eq_ty template_k1; eq_ty template_k2;
    eqv (eq_ty (post_ template_lift template_out)) (pf (post_ template_lift template_out))
      (pf (path (turn template_k1) [template_beta; template_k2]))].
Local Definition projected_join :=
  reconstructed_join_projection template_bridge1 template_bridge2 template_c
    template_k1 template_k2 template_lift template_out (v 14).
Local Lemma projected_join_ok :
  ok_tm K bare_kernel projected_join_context projected_join
    (eqv (eq_ty template_c) (pf template_projected) (pf template_c)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition projection_args :=
  subs [W; M; R; tm out; tm g1; tm g2; rhs b1; rhs b2; pf b1; pf b2;
    pf lifted_comparison; pf over_base; pf k1; pf k2].
Local Lemma projection_args_ok :
  ok_sub K bare_kernel monic_pullback_maps_context projection_args (Brep.take 14 projected_join_context).
Proof.
  assert (scope_reconstruct : ctx_in pullback_reconstruction_context = true)
    by (vm_compute; reflexivity).
  assert (scope_cones : ctx_in monic_pullback_cones_context = true)
    by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ bridge1_args_ok scope_reconstruct
    _ _ pullback_reconstruction_ok) as left_typed.
  pose proof (tm_subst K bare_kernel _ _ _ bridge2_args_ok scope_reconstruct
    _ _ pullback_reconstruction_ok) as right_typed.
  pose proof (tm_subst K bare_kernel _ _ _ compare_args_ok scope_cones
    _ _ monic_pullback_cones_comparison_ok) as comparison_typed.
  apply ok_snoc; [|].
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  apply ok_snoc; [|].
  2: { apply (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60)). vm_compute; reflexivity. }
  apply ok_snoc; [|now apply ok_var].
  apply ok_snoc; [|exact comparison_typed].
  apply ok_snoc; [|exact right_typed].
  apply ok_snoc; [|exact left_typed].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition monic_pullback_maps_at_base :=
  subst_tm projected_join (sub_extend projection_args (subst_tm monic_pullback_cones_at_base compare_args)).

Theorem monic_pullback_maps_at_base_ok :
  ok_tm K bare_kernel monic_pullback_maps_context monic_pullback_maps_at_base
    (eqv (eq_ty over_base) (pf projected) (pf over_base)).
Proof.
  assert (scope_cones : ctx_in monic_pullback_cones_context = true)
    by (vm_compute; reflexivity).
  assert (scope : ctx_in projected_join_context = true) by (vm_compute; reflexivity).
  pose proof (tm_subst K bare_kernel _ _ _ compare_args_ok scope_cones
    _ _ monic_pullback_cones_at_base_ok) as comparison_typed.
  assert (args : ok_sub K bare_kernel monic_pullback_maps_context
    (sub_extend projection_args (subst_tm monic_pullback_cones_at_base compare_args))
    projected_join_context).
  { constructor; [exact projection_args_ok|exact comparison_typed]. }
  exact (tm_subst K bare_kernel _ _ _ args scope _ _ projected_join_ok).
Qed.

Print Assumptions monic_pullback_maps_at_base_ok.

(* Take the two tested maps to be the legs of the self-pullback. *)
Definition monic_base_change_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1;
    eq_ty (eqn D E (lhs diagonal) (rhs diagonal) (v 5));
    eqv (eq_ty projected_diagonal)
      (pf (post_ (eqn D E (lhs diagonal) (rhs diagonal) (v 5)) (mp E B p)))
      (p_cell st E B p E p)].

Local Definition M_pair := pull st M R (tm out) M (tm out).
Local Definition M_left := p_up st M R (tm out) M (tm out).
Local Definition M_right := p_down st M R (tm out) M (tm out).
Local Definition M_cell := p_cell st M R (tm out) M (tm out).
Local Definition diagonal_test :=
  subs [E; B; p; R; u; M_pair; M_left; M_right; M_cell; v 5; v 6].

Lemma diagonal_test_ok :
  ok_sub K bare_kernel monic_base_change_context diagonal_test monic_pullback_maps_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition monic_base_change_diagonal :=
  subst_tm monic_pullback_maps_comparison diagonal_test.

Definition monic_base_change_comparison :=
  subst_tm monic_pullback_maps_at_base diagonal_test.

Theorem monic_base_change_ok :
  let d := eqn M_pair M M_left M_right monic_base_change_diagonal in
  let over := post_ d out in
  (ok_tm K bare_kernel monic_base_change_context (pf d) (eq_ty d) *
   ok_tm K bare_kernel monic_base_change_context monic_base_change_comparison
     (eqv (eq_ty over) (pf over) M_cell))%type.
Proof.
  assert (scope : ctx_in monic_pullback_maps_context = true) by (vm_compute; reflexivity).
  split.
  - exact (tm_subst K bare_kernel _ _ _ diagonal_test_ok scope
      _ _ monic_pullback_maps_comparison_ok).
  - exact (tm_subst K bare_kernel _ _ _ diagonal_test_ok scope
      _ _ monic_pullback_maps_at_base_ok).
Qed.

Print Assumptions monic_base_change_ok.
