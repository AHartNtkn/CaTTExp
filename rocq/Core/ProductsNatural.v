(* Unfolding definitions carries the rows of (prod) (Core/Products.v) to the
   rows of the unfolded index: the premise [products] of [kernel_natural]
   (Core/Kernel.v). The rows have index d_nil, arity empty and a closed result
   built from the unit, ⊤, the lift !, the head of e and a coherence |e|; these
   are fixed by the map, by ShapeNatural.v's [outer_ty_fixed]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.Multimap Core.MultimapNatural Core.StructureNames Core.Structures Core.ShapeInputs Core.Products Core.Kernel Core.ShapeNatural.
Import ListNotations.

Section Natural.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation KT := (kernel eq_name eq_sound).
Variable defs : @definitions H.
Hypothesis apart : separate KT defs.
Local Abbreviation m := (unfold KT defs).
Local Abbreviation st := (@structure N). Local Abbreviation mm := (@multimap N). Local Abbreviation cell := (@rule N). Local Abbreviation pr := (@product N).
Local Abbreviation outer_tm := (outer_tm eq_name eq_sound defs).
Local Abbreviation outer_ty := (outer_ty eq_name eq_sound defs).

Lemma fix_unit_sig : map_ctx m (unit_sig mm) = unit_sig mm.
Proof. unfold unit_sig. change (extend (extend empty star) (map_ty m (hom mm [] 0)) = extend (extend empty star) (hom mm [] 0)). now rewrite (fix_hom eq_name eq_sound defs apart). Qed.
Lemma outer_unit : outer_tm (unit_obj st mm).
Proof. split; [right; split; [change (d_ctx (map_ctx m (unit_sig mm)) [] d_nil = d_ctx (unit_sig mm) [] d_nil); now rewrite fix_unit_sig|discriminate]|exact I]. Qed.
Lemma outer_top : outer_tm (top_obj st).
Proof. split; [right; split; [reflexivity|discriminate]|exact I]. Qed.
Lemma outer_bang : outer_tm (to_top st mm).
Proof. split; [right; split; [reflexivity|discriminate]|split; [exact I|exact outer_unit]]. Qed.
Lemma outer_e : outer_tm (a1_eqv pr).
Proof.
  split; [right; split; [reflexivity|intros _]|exact I].
  apply (proj1 apart _ d_nil {| premises := []; arity := empty; result := eqv star (unit_obj st mm) (top_obj st) |}). reflexivity.
Qed.
Lemma outer_arrow : outer_tm (arrow_of cell star (unit_obj st mm) (top_obj st) (a1_eqv pr)).
Proof.
  apply (outer_coh eq_name eq_sound defs).
  exact (conj (conj (conj I outer_unit) outer_top) outer_e).
Qed.
End Natural.

Theorem product_natural {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true) p :
  family_natural eq_name eq_sound (product p).
Proof.
  intros defs apart ix r found all. cbn [kernel_rows] in found |- *.
  destruct p as [[|n]|[|n]]; destruct ix; cbn [prod_rows] in found; try discriminate found;
    injection found as <-; inversion all as [|? ? one _]; subst; inversion one as [|? ? wc wt| |]; subst;
    unfold map_row; cbn [premises arity result map map_data map_ctx prod_rows].
  - rewrite (outer_ty_fixed eq_name eq_sound eq_refl_ defs apart _ _ wt); [reflexivity|].
    split; [exact I|split; [apply outer_unit|apply outer_top]]; assumption.
  - rewrite (outer_ty_fixed eq_name eq_sound eq_refl_ defs apart _ _ wt); [reflexivity|].
    split; [split; [exact I|split; [apply outer_unit|apply outer_top]]; assumption|split; [apply outer_arrow|apply outer_bang]]; assumption.
Qed.
