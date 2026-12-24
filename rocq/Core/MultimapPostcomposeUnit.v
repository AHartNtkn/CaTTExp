(* Unit comparisons for explicit binary multimap postcomposition. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
From CaTTExp Require Core.ConeLists Core.PlanarMultimapComparisons.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation inputs := (ConeLists.lst mm).

Definition multimap_post := PlanarMultimapComparisons.multi_post.

Local Definition identity C := coh_ cell (ctx_of [star]) (ob 0 0) (subs [C]).
Local Definition strict_unit_context : Ctx K :=
  ctx_of [star; star; star; hom (inputs [v 0; v 1]) (v 2)].
Local Definition strict_unit_type :=
  eqv (hom (inputs [v 0; v 1]) (v 2)) (multimap_post (v 0) (v 1) (v 2) (v 2) (v 3) (identity (v 2))) (v 3).
Local Definition strict_unit :=
  coh_ cell strict_unit_context strict_unit_type (ids 4).
Local Lemma strict_unit_ok : ok_tm K bare_kernel strict_unit_context strict_unit strict_unit_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Local Definition unit_path C :=
  coh_ cell (ctx_of [star]) (eqv (ob 0 0) (unit_ star (v 0)) (identity (v 0))) (subs [C]).
Local Definition change_context : Ctx K :=
  ctx_of [star; star; star; star; hom (inputs [v 0; v 1]) (v 2); ob 2 3; ob 2 3; eqv (ob 2 3) (v 5) (v 6)].
Local Definition change_type :=
  eqv (hom (inputs [v 0; v 1]) (v 3))
    (multimap_post (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
    (multimap_post (v 0) (v 1) (v 2) (v 3) (v 4) (v 6)).
Definition multimap_post_change :=
  coh_ cell change_context change_type (ids 8).
Theorem multimap_post_change_ok : ok_tm K bare_kernel change_context multimap_post_change change_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition multimap_post_unit_context := strict_unit_context.
Local Definition first := subst_tm multimap_post_change
  (subs [v 0; v 1; v 2; v 2; v 3; unit_ star (v 2); identity (v 2); unit_path (v 2)]).
Local Definition m := multimap_post (v 0) (v 1) (v 2) (v 2) (v 3).
Local Definition H := inputs [v 0; v 1].
Definition multimap_post_unit :=
  pf (thn cell
    (eqn H (v 2) (m (unit_ star (v 2))) (m (identity (v 2))) first)
    (eqn H (v 2) (m (identity (v 2))) (v 3) strict_unit)).
Theorem multimap_post_unit_ok :
  ok_tm K bare_kernel multimap_post_unit_context multimap_post_unit
    (eqv (hom H (v 2)) (m (unit_ star (v 2))) (v 3)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions multimap_post_unit_ok.
