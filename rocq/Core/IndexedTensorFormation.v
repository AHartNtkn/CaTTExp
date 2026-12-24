(* Form an ordered tensor over a groupoid by pulling the independent
   labels back along the diagonal. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.Subst Core.Equations
  Core.BinaryProductGroupoid.
From CaTTExp Require Import Core.OrderedProductDiagonals Core.TensorLabelProjection.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation pair := OrderedProductDiagonals.pair.

Record family_over (G : Ctx K) (S : Tm K) := {
  family_total : Tm K;
  family_projection : Tm K;
  family_total_ok : ok_tm K bare_kernel G family_total star;
  family_projection_ok : ok_tm K bare_kernel G family_projection (hom family_total S)
}.
Arguments family_total {G S}.
Arguments family_projection {G S}.
Arguments family_total_ok {G S}.
Arguments family_projection_ok {G S}.

Local Definition identity_family G X (object : ok_tm K bare_kernel G X star) : family_over G X :=
  {| family_total := X; family_projection := unit_ star X;
     family_total_ok := object; family_projection_ok := snd (good_id G X object) |}.

Local Definition independent_label_pair G (base : groupoid_at G) n
    (a : family_over G (groupoid_object base))
    (b : family_over G (ordered_power base (S n))) :
    family_over G (ordered_power base (S (S n))).
Proof.
  set (S := groupoid_object base).
  set (P := ordered_power base (Datatypes.S n)).
  set (A := family_total a).
  set (B := family_total b).
  set (T := binary_tensor A B).
  set (f := mp A S (family_projection a)).
  set (g := mp B P (family_projection b)).
  set (left := mp T A (binary_tensor_projection true A B)).
  set (right := mp T B (binary_tensor_projection false A B)).
  pose proof (binary_tensor_at _ _ _ (family_total_ok a) (family_total_ok b)) as tensor.
  pose proof (fst (fst tensor)) as t.
  pose proof (snd (fst tensor)) as l.
  pose proof (snd tensor) as r.
  pose proof (groupoid_object_ok _ base) as s.
  pose proof (groupoid_object_ok _ (finite_groupoid_product G (repeat base (Datatypes.S n)))) as p.
  pose proof (good_cmp G left f ((t, family_total_ok a), l)
    ((family_total_ok a, s), family_projection_ok a) eq_refl) as l'.
  pose proof (good_cmp G right g ((t, family_total_ok b), r)
    ((family_total_ok b, p), family_projection_ok b) eq_refl) as r'.
  refine {| family_total := T;
            family_projection := pair S P T (tm (cmp left f)) (tm (cmp right g));
            family_total_ok := t |}.
  rewrite OrderedProductDiagonals.ordered_power_succ.
  exact (fst (fst (OrderedProductDiagonals.product_cone_at _ _ _ _ _ _ s p t (snd l') (snd r')))).
Defined.

Fixpoint independently_labelled_tensor G (base : groupoid_at G)
    (families : list (family_over G (groupoid_object base))) {struct families} :
    family_over G (ordered_power base (length families)) :=
  match families as fs return family_over G (ordered_power base (length fs)) with
  | [] => identity_family G _ (groupoid_object_ok _ (terminal_groupoid_at G))
  | a :: tail =>
      (match tail as ts return
          family_over G (ordered_power base (length ts)) ->
          family_over G (ordered_power base (S (length ts))) with
       | [] => fun _ => a
       | _ :: rest => fun labelled_tail => independent_label_pair G base (length rest) a labelled_tail
       end) (independently_labelled_tensor G base tail)
  end.

Local Definition pullback_parameters : Ctx K := ctx_of [star; star; ob 0 1; star; ob 3 1].
Local Definition P := pull st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition r := p_down st (v 0) (v 1) (v 2) (v 3) (v 4).
Local Lemma typed_pullback_projection :
  (ok_tm K bare_kernel pullback_parameters P star *
   ok_tm K bare_kernel pullback_parameters r (hom P (v 3)))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 30 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition pullback_family G X B u (base : ok_tm K bare_kernel G B star)
    (source : ok_tm K bare_kernel G X star) (map : ok_tm K bare_kernel G u (hom X B))
    (family : family_over G B) : family_over G X.
Proof.
  pose (A := family_total family). pose (f := family_projection family).
  assert (args : ok_sub K bare_kernel G (subs [A; B; f; X; u]) pullback_parameters).
  { apply ok_snoc; [|exact map]. apply ok_snoc; [|exact source].
    apply ok_snoc; [|exact (family_projection_ok family)].
    apply ok_snoc; [|exact base]. apply ok_snoc; [constructor|exact (family_total_ok family)]. }
  refine {| family_total := pull st A B f X u;
            family_projection := p_down st A B f X u |}.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (fst typed_pullback_projection)).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (snd typed_pullback_projection)).
Defined.

Definition tensor_over_groupoid G (base : groupoid_at G)
    (families : list (family_over G (groupoid_object base))) :
    family_over G (groupoid_object base) :=
  match families with
  | [] => identity_family G _ (groupoid_object_ok _ base)
  | [a] => a
  | _ =>
      let n := length families in
      pullback_family G _ _ _
        (groupoid_object_ok _ (finite_groupoid_product G (repeat base n)))
        (groupoid_object_ok _ base) (ordered_diagonal_ok G base n)
        (independently_labelled_tensor G base families)
  end.

Print Assumptions independently_labelled_tensor.
Print Assumptions pullback_family.
Print Assumptions tensor_over_groupoid.
