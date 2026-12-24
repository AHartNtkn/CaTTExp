(* Ordinary monic maps compose, including the projected diagonal law. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst
  Core.PointMorphisms Core.MonicCancellation.
From CaTTExp Require Core.CoverPoints.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation x := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation path := (path cell).
Local Abbreviation turn := (turn cell).
Local Abbreviation post_ := (post_ cell).
Local Abbreviation assoc := (assoc cell).

Local Definition eq_post (e e' : eq_ (K := K)) (p : map_ (K := K)) comparison :=
  let p0 := mpv 1 6 7 in
  let e0 := eqvv 0 1 (x 2) (x 3) 4 in
  let e1 := eqvv 0 1 (x 2) (x 3) 5 in
  FibData.under cell
    [star; star; ob 0 1; ob 0 1; eq_ty e0; eq_ty e0; star; ob 1 6;
      eqv (eq_ty e0) (pf e0) (pf e1)]
    (eq_ty (post_ e0 p0)) (pf (post_ e0 p0)) (pf (post_ e1 p0))
    [from e; to e; lhs e; rhs e; pf e; pf e'; cod_ p; tm p; comparison].

Local Definition mono_diagonal (m : map_ (K := K)) d :=
  let Q := pull st (dom m) (cod_ m) (tm m) (dom m) (tm m) in
  let l := p_up st (dom m) (cod_ m) (tm m) (dom m) (tm m) in
  let r := p_down st (dom m) (cod_ m) (tm m) (dom m) (tm m) in
  eqn Q (dom m) l r d.
Local Definition mono_diagonal_law (m : map_ (K := K)) d :=
  let diag := post_ (mono_diagonal m d) m in
  eqv (eq_ty diag) (pf diag) (p_cell st (dom m) (cod_ m) (tm m) (dom m) (tm m)).

Local Abbreviation A := (x 0).
Local Abbreviation B := (x 1).
Local Abbreviation C := (x 2).
Local Definition f := mp A B (x 3).
Local Definition g := mp B C (x 4).
Local Definition h := cmp f g.
Definition monic_composition_context : Ctx K :=
  ctx_of [star; star; star; ob 0 1; ob 1 2; eq_ty (mono_diagonal f (x 5));
    mono_diagonal_law f (x 5); eq_ty (mono_diagonal g (x 7)); mono_diagonal_law g (x 7)].

Local Abbreviation W := (x 9).
Local Definition e := mp W A (x 10).
Local Definition r := mp W A (x 11).
Local Definition c :=
  eqn W C (tm (cmp e h)) (tm (cmp r h)) (x 12).
Definition monic_composition_test_context : Ctx K :=
  extend (extend (extend (extend monic_composition_context star) (hom W A)) (hom W A)) (eq_ty c).
Local Definition c_g := path (assoc e f g) [c; turn (assoc r f g)].
Local Definition args_g := subs [B; C; tm g; W; tm (cmp e f); tm (cmp r f); pf c_g; x 7; x 8].
Local Definition d_g := eqn W B (tm (cmp e f)) (tm (cmp r f))
  (subst_tm monic_cancellation_path args_g).
Local Definition args_f := subs [A; B; tm f; W; tm e; tm r; pf d_g; x 5; x 6].
Local Definition d_f := eqn W A (tm e) (tm r) (subst_tm monic_cancellation_path args_f).

Definition monic_composition_path : Tm K := pf d_f.

Local Definition projected := post_ d_f h.
Local Definition projection_law
    (e r f g : map_ (K := K)) (c d_f d_g : eq_ (K := K)) law_f law_g :=
  let lifted := post_ (post_ d_f f) g in
  let projected := post_ d_f (cmp f g) in
  CoverPoints.calc [(0, true, assoc e f g); (1, true, c); (2, false, assoc r f g)]
    [(0, 3, post_ d_g g, (fun g _ => path (g 0) [g 1; turn (g 2)]), law_g);
     (0, 3, lifted, (fun _ s => s 0), eq_post (post_ d_f f) d_g g law_f);
     (1, 2, projected, (fun g s => path (turn (g 0)) [s 1; g 2]), CoverPoints.s2 d_f f g)]
    (fun _ s => s 2) (fun g _ => g 1).

Local Definition template_e := mpv 0 1 6.
Local Definition template_r := mpv 0 1 7.
Local Definition template_f := mpv 1 2 4.
Local Definition template_g := mpv 2 3 5.
Local Definition template_h := cmp template_f template_g.
Local Definition template_c := eqvv 0 3 (tm (cmp template_e template_h)) (tm (cmp template_r template_h)) 8.
Local Definition template_f_cell := eqvv 0 1 (x 6) (x 7) 9.
Local Definition template_g_cell := eqvv 0 2
  (tm (cmp template_e template_f)) (tm (cmp template_r template_f)) 10.
Local Definition template_f_law :=
  eqv (eq_ty template_g_cell) (pf (post_ template_f_cell template_f)) (pf template_g_cell).
Local Definition template_g_law :=
  eqv (eq_ty (post_ template_g_cell template_g)) (pf (post_ template_g_cell template_g))
    (pf (path (assoc template_e template_f template_g)
      [template_c; turn (assoc template_r template_f template_g)])).
Local Definition projection_context := ctx_of
  [star; star; star; star; ob 1 2; ob 2 3; ob 0 1; ob 0 1; eq_ty template_c;
    eq_ty template_f_cell; eq_ty template_g_cell; template_f_law; template_g_law].
Local Definition projection_comparison :=
  projection_law template_e template_r template_f template_g template_c
    template_f_cell template_g_cell (x 11) (x 12).
Local Lemma projection_comparison_ok :
  ok_tm K bare_kernel projection_context projection_comparison
    (eqv (eq_ty template_c) (pf (post_ template_f_cell template_h)) (pf template_c)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition projection_prefix := subs [W; A; B; C; tm f; tm g; tm e; tm r; pf c].
Local Definition projection_args :=
  sub_extend (sub_extend (sub_extend (sub_extend projection_prefix (pf d_f)) (pf d_g))
    (subst_tm monic_cancellation_over_base args_f))
    (subst_tm monic_cancellation_over_base args_g).

Definition monic_composition_path_comparison : Tm K :=
  subst_tm projection_comparison projection_args.

Theorem monic_composition_path_ok :
  ok_tm K bare_kernel monic_composition_test_context monic_composition_path (eqv (hom W A) (tm e) (tm r)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem monic_composition_path_comparison_ok :
  ok_tm K bare_kernel monic_composition_test_context monic_composition_path_comparison
    (eqv (eq_ty c) (pf projected) (pf c)).
Proof.
  assert (scope : ctx_in projection_context = true) by (vm_compute; reflexivity).
  assert (args_f_ok :
    ok_sub K bare_kernel monic_composition_test_context args_f monic_cancellation_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  assert (args_g_ok :
    ok_sub K bare_kernel monic_composition_test_context args_g monic_cancellation_context).
  { apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
     (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  destruct (monic_cancellation_at _ _ args_f_ok) as [f_typed f_law].
  destruct (monic_cancellation_at _ _ args_g_ok) as [g_typed g_law].
  assert (args : ok_sub K bare_kernel monic_composition_test_context projection_args projection_context).
  { apply ok_snoc; [|exact g_law].
    apply ok_snoc; [|exact f_law].
    apply ok_snoc; [|exact g_typed].
    apply ok_snoc; [|exact f_typed].
    apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
      (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args scope _ _ projection_comparison_ok).
Qed.

Local Definition Q := pull st A C (tm h) A (tm h).
Local Definition compose_test :=
  subs (map x (seq 0 9) ++ [Q; p_up st A C (tm h) A (tm h);
    p_down st A C (tm h) A (tm h); p_cell st A C (tm h) A (tm h)]).

Lemma compose_test_ok :
  ok_sub K bare_kernel monic_composition_context compose_test monic_composition_test_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition monic_composition_diagonal := subst_tm monic_composition_path compose_test.
Definition monic_composition_diagonal_comparison :=
  subst_tm monic_composition_path_comparison compose_test.

Theorem monic_composition_ok :
  (ok_tm K bare_kernel monic_composition_context monic_composition_diagonal
    (eq_ty (mono_diagonal h monic_composition_diagonal)) *
   ok_tm K bare_kernel monic_composition_context monic_composition_diagonal_comparison
    (mono_diagonal_law h monic_composition_diagonal))%type.
Proof.
  assert (scope : ctx_in monic_composition_test_context = true) by (vm_compute; reflexivity).
  split.
  - exact (tm_subst K bare_kernel _ _ _ compose_test_ok scope _ _ monic_composition_path_ok).
  - exact (tm_subst K bare_kernel _ _ _ compose_test_ok scope _ _ monic_composition_path_comparison_ok).
Qed.

Print Assumptions monic_composition_ok.
