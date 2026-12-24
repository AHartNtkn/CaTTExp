(* The canonical map from the indexed tensor of restricted families
   into the restriction of the indexed tensor. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.Desc Core.FibData Core.Subst Core.Equations Core.BinaryProductGroupoid
  Core.IndexedTensorFormation.
From CaTTExp Require Import Core.IndependentTensorMaps Core.IndexedTensorMaps.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation Y := (v 1).
Local Abbreviation X := (v 2).
Local Abbreviation W := (v 3).
Local Definition a := mp A Y (v 4).
Local Definition u := mp X Y (v 5).
Local Definition w := mp W X (v 6).
Local Definition h := mp W A (v 7).
Local Definition H := pull st A Y (tm a) X (tm u).
Local Definition l := p_up st A Y (tm a) X (tm u).
Local Definition r := p_down st A Y (tm a) X (tm u).
Local Definition C := hom W Y.
Local Definition cone_context :=
  ctx_of [star; star; star; star; ob 0 1; ob 2 1; ob 3 2; ob 3 0;
    eqv C (tm (cmp h a)) (tm (cmp w u))].
Local Definition lift := pair_ st A Y (tm a) X (tm u) W (tm h) (tm w) (v 8).
Local Definition lift_left := pair_up st cell A Y (tm a) X (tm u) W (tm h) (tm w) (v 8).
Local Definition lift_right := pair_down st cell A Y (tm a) X (tm u) W (tm h) (tm w) (v 8).
Local Lemma lift_ok :
  (ok_tm K bare_kernel cone_context lift (hom W H) *
   ok_tm K bare_kernel cone_context lift_left (eqv (hom W A) (tm h) (comp W H lift A l)) *
   ok_tm K bare_kernel cone_context lift_right (eqv (hom W X) (tm w) (comp W H lift X r)))%type.
Proof. repeat split; refine (snd (checks_sound K bare_kernel 55 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition projection_context : Ctx K := ctx_of [star; star; star; ob 0 1; ob 2 1].
Local Definition projection := p_up st A Y (v 3) X (v 4).
Local Definition projection_type := hom (pull st A Y (v 3) X (v 4)) A.
Local Definition projection_triangle := p_cell st A Y (v 3) X (v 4).
Local Definition projection_triangle_type :=
  let P := pull st A Y (v 3) X (v 4) in
  eqv (hom P Y) (comp P A projection Y (v 3))
    (comp P X (p_down st A Y (v 3) X (v 4)) Y (v 4)).
Local Lemma projection_ok :
  (ok_tm K bare_kernel projection_context projection projection_type *
   ok_tm K bare_kernel projection_context projection_triangle projection_triangle_type)%type.
Proof. split; refine (snd (checks_sound K bare_kernel 55 _ _ _ _)); vm_compute; reflexivity. Qed.

Section Restriction.
Context (G : Ctx K) (wf : ok_ctx K bare_kernel G) (base target : groupoid_at G) (map : Tm K).
Local Abbreviation S0 := (groupoid_object base).
Local Abbreviation R := (groupoid_object target).
Context (du : ok_tm K bare_kernel G map (hom S0 R)).
Local Definition restrict_family :=
  pullback_family G S0 R map (groupoid_object_ok _ target) (groupoid_object_ok _ base) du.

Local Definition restricted_family_projection (a : family_over G R) : family_map_over map (restrict_family a) a.
Proof.
  pose (parameters := subs [family_total a; R; S0; family_projection a; map]).
  assert (args : ok_sub K bare_kernel G parameters projection_context).
  { apply ok_snoc; [|exact du]. apply ok_snoc; [|exact (family_projection_ok a)].
    apply ok_snoc; [|exact (groupoid_object_ok _ base)].
    apply ok_snoc; [|exact (groupoid_object_ok _ target)].
    apply ok_snoc; [constructor|exact (family_total_ok a)]. }
  refine {| family_map := subst_tm projection parameters;
            family_map_triangle := subst_tm projection_triangle parameters |}.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (fst projection_ok)).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (snd projection_ok)).
Defined.

Local Definition forward_family_map (a : family_over G S0) (b : family_over G R)
    (f : family_map_over map a b) :
  { j : family_map_over (unit_ star S0) a (restrict_family b) &
    ok_tm K bare_kernel G (subst_tm lift_left
      (subs [family_total b; R; S0; family_total a; family_projection b; map;
        family_projection a; family_map f; family_map_triangle f]))
      (eqv (hom (family_total a) (family_total b)) (family_map f)
        (comp (family_total a) (family_total (restrict_family b)) (family_map j)
          (family_total b) (family_map (restricted_family_projection b)))) }.
Proof.
  destruct f as [f e df de].
  pose (W := family_total a). pose (B := family_total b).
  pose (parameters := subs [B; R; S0; W; family_projection b; map; family_projection a; f; e]).
  assert (args : ok_sub K bare_kernel G parameters cone_context).
  { apply ok_snoc; [|exact de]. apply ok_snoc; [|exact df].
    apply ok_snoc; [|exact (family_projection_ok a)]. apply ok_snoc; [|exact du].
    apply ok_snoc; [|exact (family_projection_ok b)]. apply ok_snoc; [|exact (family_total_ok a)].
    apply ok_snoc; [|exact (groupoid_object_ok _ base)].
    apply ok_snoc; [|exact (groupoid_object_ok _ target)].
    apply ok_snoc; [constructor|exact (family_total_ok b)]. }
  pose (j := subst_tm lift parameters).
  pose (p := mp W S0 (family_projection a)).
  pose (right_path := eqn W S0 (tm p) (comp W (family_total (restrict_family b)) j S0
    (family_projection (restrict_family b))) (subst_tm lift_right parameters)).
  pose proof (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (snd lift_ok)) as right_ok.
  destruct (good_one_l G p ((family_total_ok a, groupoid_object_ok _ base), family_projection_ok a))
    as [[_ last] _].
  unshelve refine (existT _ _ _).
  - refine {| family_map := j;
              family_map_triangle := pf (thn cell (turn cell right_path) (turn cell (one_r cell p))) |}.
    + exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (fst (fst lift_ok))).
    + exact (good_thn G wf _ _ (good_turn G wf right_path right_ok) (good_turn G wf _ last) eq_refl eq_refl eq_refl).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (snd (fst lift_ok))).
Defined.

Local Lemma map_factor (xs : list (family_over G R)) i a b :
  nth_error (List.map restrict_family xs) i = Some a -> nth_error xs i = Some b ->
  family_map_over map a b.
Proof.
  intros fa fb. rewrite nth_error_map, fb in fa. injection fa as <-.
  exact (restricted_family_projection b).
Qed.

Local Definition indexed_map_to_original (xs : list (family_over G R)) :=
  indexed_tensor_map G wf base target map du (List.map restrict_family xs) xs
    (length_map restrict_family xs) (map_factor xs).

Definition indexed_tensor_restriction (xs : list (family_over G R)) :=
  forward_family_map _ _ (indexed_map_to_original xs).
End Restriction.
Print Assumptions indexed_tensor_restriction.
