(* The identity is monic, with a prescribed comparison after projection.
   A pullback of the identity has ordinary inverse data over its base. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.FibData Core.Equations Core.Desc Core.Subst Core.PullbackMonicMaps Core.MonicSection.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).

Local Definition unitor_naturality (d : eq_ (K := K)) :=
  let a := mp (v 0) (v 1) (v 2) in
  let b := mp (v 0) (v 1) (v 3) in
  let p := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let left := thn cell (post_ cell p (id_ (v 1))) (one_r cell b) in
  let right := thn cell (one_r cell a) p in
  FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty p]
    (eq_ty left) (pf left) (pf right) [from d; to d; lhs d; rhs d; pf d].

Local Definition cancel_conjugate (a b c : eq_ (K := K)) : Tm K :=
  let eta := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let initial := eqn (v 0) (v 1) (v 2) (v 5) (v 6) in
  let epsilon := eqn (v 0) (v 1) (v 5) (v 7) (v 8) in
  let whiskered x := thn cell x (turn cell epsilon) in
  let carried := path cell eta [path cell (turn cell eta) [initial; epsilon]; turn cell epsilon] in
    FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty eta; ob 0 1; eq_ty initial;
      ob 0 1; eq_ty epsilon] (eq_ty initial) (pf carried) (pf initial)
      [from a; to a; lhs a; rhs a; pf a; lhs b; pf c; rhs b; pf b].

Local Definition cancel_right (d b : eq_ (K := K)) : Tm K :=
  let edge := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let tail := eqn (v 0) (v 1) (v 3) (v 5) (v 6) in
  let round_trip x y := path cell x [y; turn cell y] in
    FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty edge; ob 0 1; eq_ty tail]
      (eq_ty edge) (pf edge) (pf (round_trip edge tail))
      [from d; to d; lhs d; rhs d; pf d; rhs b; pf b].

Local Definition append_comparison (a b c d : eq_ (K := K)) (law : Tm K) : Tm K :=
  let f := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let g := eqn (v 0) (v 1) (v 2) (v 3) (v 5) in
  let back := eqn (v 0) (v 1) (v 3) (v 7) (v 8) in
  let left := thn cell f back in
  let right := thn cell g back in
    FibData.under cell [star; star; ob 0 1; ob 0 1; eq_ty f; eq_ty g;
      eqv (eq_ty f) (pf f) (pf g); ob 0 1; eq_ty back] (eq_ty left) (pf left) (pf right)
      [from d; to d; lhs d; rhs b; pf (thn cell d b);
       pf (thn cell a (path cell (turn cell a) [c; b])); law; lhs b; pf (turn cell b)].

Local Definition comparison_by_cancel (a b c d : eq_ (K := K)) (law : Tm K) : Tm K :=
  let first := path cell d [b; turn cell b] in
  let second := thn cell (thn cell a (path cell (turn cell a) [c; b])) (turn cell b) in
  let H := eqv (ob 0 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; H; H; H;
    eqv H (v 4) (v 5); eqv H (v 5) (v 6); eqv H (v 6) (v 7)] H (v 4) (v 7)
      [from d; to d; lhs d; rhs d; pf d; pf first; pf second; pf c; cancel_right d b;
       append_comparison a b c d law; cancel_conjugate a b c].

Local Abbreviation A := (v 0).
Local Definition identity := id_ A.
Local Definition P := pull st A A (tm identity) A (tm identity).
Local Definition left := mp P A (p_up st A A (tm identity) A (tm identity)).
Local Definition right := mp P A (p_down st A A (tm identity) A (tm identity)).
Local Definition cone := eqn P A (tm (cmp left identity)) (tm (cmp right identity))
  (p_cell st A A (tm identity) A (tm identity)).
Local Definition eta := one_r cell left.
Local Definition epsilon := one_r cell right.
Local Definition diagonal := path cell (turn cell eta) [cone; epsilon].
Local Definition projected := post_ cell diagonal identity.

Definition identity_monic_context : Ctx K := ctx_of [star].
Definition identity_monic_diagonal := pf diagonal.
Definition identity_monic_comparison :=
  comparison_by_cancel eta epsilon cone projected (unitor_naturality diagonal).

Theorem identity_monic_diagonal_ok :
  ok_tm K bare_kernel identity_monic_context identity_monic_diagonal (eq_ty diagonal).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem identity_monic_comparison_ok :
  ok_tm K bare_kernel identity_monic_context identity_monic_comparison
    (eqv (eq_ty cone) (pf projected) (pf cone)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions identity_monic_diagonal_ok.
Print Assumptions identity_monic_comparison_ok.

(* Restrict the identity along an arbitrary map to its object. The
   projection has a section given by the original map and the identity. *)
Local Abbreviation R := (v 1).
Local Definition u := mp R A (v 2).
Local Definition U := pull st A A (tm identity) R (tm u).
Local Definition projection := p_down st A A (tm identity) R (tm u).
Definition identity_pullback_context : Ctx K := ctx_of [star; star; ob 1 0].

Local Definition inherited_args :=
  subs [A; A; tm identity; R; tm u; identity_monic_diagonal; identity_monic_comparison].
Local Lemma inherited_args_ok :
  ok_sub K bare_kernel identity_pullback_context inherited_args monic_base_change_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Local Definition section_cone := thn cell (one_r cell u) (turn cell (one_l cell u)).
Local Definition section := pair_ st A A (tm identity) R (tm u)
  R (tm u) (tm (id_ R)) (pf section_cone).
Local Definition section_law :=
  turn cell (eqn R R (tm (id_ R)) (comp R U section R projection)
    (pair_down st cell A A (tm identity) R (tm u)
      R (tm u) (tm (id_ R)) (pf section_cone))).

Local Definition section_prefix := subs [U; R; projection].
Local Definition inherited_diagonal := subst_tm monic_base_change_diagonal inherited_args.
Local Definition inherited_comparison := subst_tm monic_base_change_comparison inherited_args.
Local Definition section_args :=
  sub_extend (sub_extend
    (sub_extend (sub_extend section_prefix inherited_diagonal) inherited_comparison) section)
    (pf section_law).

Local Lemma section_ok :
  ok_tm K bare_kernel identity_pullback_context section (hom R U).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Local Lemma section_law_ok :
  ok_tm K bare_kernel identity_pullback_context (pf section_law) (eq_ty section_law).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Lemma section_args_ok :
  ok_sub K bare_kernel identity_pullback_context section_args monic_section_context.
Proof.
  assert (scope : ctx_in monic_base_change_context = true) by (vm_compute; reflexivity).
  destruct monic_base_change_ok as [diagonal law].
  pose proof (tm_subst K bare_kernel _ _ _ inherited_args_ok scope _ _ diagonal) as diag.
  pose proof (tm_subst K bare_kernel _ _ _ inherited_args_ok scope _ _ law) as compares.
  unfold section_args.
  apply ok_snoc; [|exact section_law_ok].
  apply ok_snoc; [|exact section_ok].
  apply ok_snoc; [|exact compares].
  apply ok_snoc; [|exact diag].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition identity_pullback_inverse := subst_tm monic_section_inverse section_args.
Definition identity_pullback_inverse_arrow := subst_tm monic_section_inverse_arrow section_args.
Theorem identity_pullback_inverse_ok :
  (ok_tm K bare_kernel identity_pullback_context identity_pullback_inverse (eqv star U R) *
   ok_tm K bare_kernel identity_pullback_context identity_pullback_inverse_arrow
     (eqv (hom U R) (arrow_of cell star U R identity_pullback_inverse) projection))%type.
Proof. exact (monic_section_inverse_at _ _ section_args_ok). Qed.

Print Assumptions identity_pullback_inverse_ok.
