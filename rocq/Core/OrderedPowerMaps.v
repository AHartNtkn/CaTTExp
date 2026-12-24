(* Maps of ordered powers and naturality of the ordered diagonal. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.BinaryProductGroupoid.
From CaTTExp Require Core.OrderedProductDiagonals Core.TopGroupoid.
From CaTTExp Require Import Core.LabelledTensorMaps Core.ProductDiagonalMaps.
Import ListNotations.
Module Product := OrderedProductDiagonals.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation pow := Product.ordered_power.
Local Abbreviation diag := Product.ordered_diagonal.

Section Parameters.
Context (G : Ctx K) (base target : groupoid_at G).
Local Abbreviation X := (groupoid_object base).
Local Abbreviation Y := (groupoid_object target).
Context (u : Tm K).

Fixpoint ordered_power_map n : Tm K :=
  match n with
  | 0 => unit_ star TopGroupoid.top_
  | 1 => u
  | S (S _ as m) => label_product_map X (pow base m) Y (pow target m) u (ordered_power_map m)
  end.

Local Definition power_ok (a : groupoid_at G) n :
  ok_tm K bare_kernel G (pow a n) star :=
  groupoid_object_ok _ (finite_groupoid_product G (repeat a n)).

Context (du : ok_tm K bare_kernel G u (hom X Y)).

Theorem ordered_power_map_ok n :
  ok_tm K bare_kernel G (ordered_power_map n) (hom (pow base n) (pow target n)).
Proof.
  induction n as [|[|n] tail].
  - exact (snd (good_id G _ (power_ok base 0))).
  - exact du.
  - assert (args : ok_sub K bare_kernel G
      (subs [X; pow base (S n); Y; pow target (S n); u; ordered_power_map (S n)])
      label_product_map_context).
    { apply ok_snoc; [|exact tail]. apply ok_snoc; [|exact du].
      apply ok_snoc; [|exact (power_ok target (S n))].
      apply ok_snoc; [|exact (groupoid_object_ok _ target)].
      apply ok_snoc; [|exact (power_ok base (S n))].
      apply ok_snoc; [constructor|exact (groupoid_object_ok _ base)]. }
    cbn [ordered_power_map]. rewrite !(Product.ordered_power_succ G).
    exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ label_product_map_ok).
Qed.

Local Definition diagonal_map_type n :=
  eqv (hom X (pow target n))
    (comp X (pow base n) (diag base n) (pow target n) (ordered_power_map n))
    (comp X Y u (pow target n) (diag target n)).

Local Definition nullary_context : Ctx K := ctx_of [star; star; ob 0 1].
Local Definition terminal_first :=
  comp (v 0) TopGroupoid.top_ (TopGroupoid.bang_ (v 0)) TopGroupoid.top_ (unit_ star TopGroupoid.top_).
Local Definition terminal_second :=
  comp (v 0) (v 1) (v 2) TopGroupoid.top_ (TopGroupoid.bang_ (v 1)).
Local Definition nullary_diagonal :=
  pf (thn cell
    (eqn (v 0) TopGroupoid.top_ terminal_first (TopGroupoid.bang_ (v 0))
      (TopGroupoid.top_eq (v 0) terminal_first))
    (turn cell (eqn (v 0) TopGroupoid.top_ terminal_second (TopGroupoid.bang_ (v 0))
      (TopGroupoid.top_eq (v 0) terminal_second)))).

Local Lemma nullary_diagonal_ok :
  ok_tm K bare_kernel nullary_context nullary_diagonal
    (eqv (hom (v 0) TopGroupoid.top_) terminal_first terminal_second).
Proof. refine (snd (checks_sound K bare_kernel 55 _ _ _ _)); vm_compute; reflexivity. Qed.

Context (wf : ok_ctx K bare_kernel G).

Definition ordered_diagonal_map n : {p : Tm K & ok_tm K bare_kernel G p (diagonal_map_type n)}.
Proof.
  induction n as [|[|n] [tail d_tail]].
  - assert (args : ok_sub K bare_kernel G (subs [X; Y; u]) nullary_context).
    { apply ok_snoc; [|exact du]. apply ok_snoc; [|exact (groupoid_object_ok _ target)].
      apply ok_snoc; [constructor|exact (groupoid_object_ok _ base)]. }
    exists (subst_tm nullary_diagonal (subs [X; Y; u])).
    exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ nullary_diagonal_ok).
  - pose (m := mp X Y u).
    destruct (good_one_l G m ((groupoid_object_ok _ base, groupoid_object_ok _ target), du))
      as [[left right] _].
    exists (pf (thn cell (one_l cell m) (turn cell (one_r cell m)))).
    exact (good_thn G wf _ _ left (good_turn G wf _ right) eq_refl eq_refl eq_refl).
  - pose (parameters := subs [X; pow base (S n); Y; pow target (S n); u;
      ordered_power_map (S n); diag base (S n); diag target (S n); tail]).
    assert (args : ok_sub K bare_kernel G parameters product_diagonal_map_context).
    { apply ok_snoc; [|exact d_tail].
      apply ok_snoc; [|exact (Product.ordered_diagonal_ok G target (S n))].
      apply ok_snoc; [|exact (Product.ordered_diagonal_ok G base (S n))].
      apply ok_snoc; [|exact (ordered_power_map_ok (S n))].
      apply ok_snoc; [|exact du].
      apply ok_snoc; [|exact (power_ok target (S n))].
      apply ok_snoc; [|exact (groupoid_object_ok _ target)].
      apply ok_snoc; [|exact (power_ok base (S n))].
      apply ok_snoc; [constructor|exact (groupoid_object_ok _ base)]. }
    exists (subst_tm product_diagonal_map parameters).
    unfold diagonal_map_type. cbn [ordered_power_map Product.ordered_diagonal].
    rewrite !(Product.ordered_power_succ G).
    exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ product_diagonal_map_ok).
Defined.
End Parameters.
Print Assumptions ordered_power_map_ok.
Print Assumptions ordered_diagonal_map.
