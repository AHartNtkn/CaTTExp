(* Thm 6 item 6. Formation for all the registered kernel symbols. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryProductFormation FillSymbolFormation
  ImageSymbolFormation SymbolApplicationFormation.

Theorem kernel_symbols_formation Σ :
  definitions_ok Σ -> forall h, h < symbol_count ->
    let D := fst (kernel_symbol h) in
    let A := snd (kernel_symbol h) in
    (derivable Σ (j_ctx D) /\ derivable Σ (j_ty D A)) /\
    (forall Γ s B ps,
      rule_tm Σ Γ (op h s) = Some (ps, B) ->
      Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B)).
Proof.
  intros checked h registered.
  assert (range : h < 4 \/ 4 <= h < 6 \/ 6 <= h < 8) by (unfold symbol_count in registered; lia).
  assert (formed : derivable Σ (j_ctx (fst (kernel_symbol h))) /\
      derivable Σ (j_ty (fst (kernel_symbol h)) (snd (kernel_symbol h)))).
  { destruct range as [range|[range|range]].
    - exact (product_symbols_formation Σ checked h range).
    - exact (image_symbols_formation Σ checked h range).
    - exact (fill_symbols_formation Σ checked h range). }
  split; [exact formed|].
  intros Γ s B ps. exact (kernel_symbol_rule_formation_from_type Σ Γ h s B ps
    checked registered (Logic.proj2 formed)).
Qed.
