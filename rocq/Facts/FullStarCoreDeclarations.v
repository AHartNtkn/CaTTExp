(* The chosen filler with both Core and El comparisons (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering FullStarCoreBoundaries FullStarCoreProduct FullStarCoreFillerComparison FullStarFillerComparison.
Import ListNotations.

Definition full_star_core_chosen_filler C X p v s G chosen :=
  let X' := wk 4 X in let C' := wk 4 C in let p' := wk 4 p in
  let G' := map (wk 4) G in let F' := Fam v s G' in
  let H := gen (full_star_core_arrows C' X' p' F') in
  let Q := gen (full_star_core_fillers C' X' p' v s G') in
  let W := Q 0 in let q := Q 1 in let h := Q 2 in let r := Q 4 in
  let a := H 2 in let b := H 4 in
  let ha := thenm W (H 0) X' h a in let hb := thenm W (H 0) X' h b in
  let d := var 3 in let od := var 2 in
  let A := eqT (arrv Cocart s W X' ha hb) (pre_lift_cell Cocart s W (H 0) X' h a b d) r in
  let core_comparison := full_star_core_filler_comparison s W (H 0) X' C' h a b p'
    q (H 1) (H 3) (H 5) (Q 3) d od r (Q 5) in
  let anchor := full_star_core_anchor W (H 0) C' X' h a p' q (H 1) (H 3) (Q 3) in
  let ordinary := based (hom_of (followed A C' p')) (wk 1 core_comparison) (wk 1 q) (wk 1 anchor) in
  let next := over ordinary :: record chosen (field A []) :: chosen in
  let '(g,c) := full_star_core_classifier_value H X' F' in
  let '(target,source) := match v with Cart => (a,b) | Cocart => (b,a) end in
  let '(we,ce) := full_star_filler_comparison v s G' X' (H 0) W h target source d r
    g c (var 1) (var 0) (Q 6) (Q 7) in
  let source := hd None (map (shortest next) (inputs (view (pT (cell_transport next))))) in
  over_cell (wk 2 we) (wk 2 ce) [] source :: next.

Definition full_star_core_chosen_entries es i : option (list entry) :=
  match proj_of es i, el_of es i, full_star_core_chosen_arrow es i with
  | Some (p,C), Some (Fam v s G), Some chosen =>
      Some (full_star_core_chosen_filler C (var i) p v s G chosen)
  | _, _, _ => None
  end.

Lemma full_star_core_chosen_filler_rows C X p v s G chosen :
  exists f c r o A rs, full_star_core_chosen_filler C X p v s G chosen =
    over_cell f c [] r :: over o :: field A rs :: chosen.
Proof.
  unfold full_star_core_chosen_filler. cbv zeta.
  lazymatch goal with
  | |- context [full_star_core_classifier_value ?H ?X ?F] =>
    destruct (full_star_core_classifier_value H X F) as [g square]
  end.
  destruct v; cbv beta iota zeta;
    lazymatch goal with
    | |- context [full_star_filler_comparison ?v ?s ?G ?X ?H ?W ?h ?a ?b ?d ?r ?g ?c ?l ?lc ?k ?kc] =>
      destruct (full_star_filler_comparison v s G X H W h a b d r g c l lc k kc)
    end;
    do 6 eexists; reflexivity.
Qed.
