(* Defs 1 and 4 (spec/kernel-summary.md §1). Literal type and term
   occurrences, before interpreting any generated types
   or unfolding symbols. A list of arguments contributes every stored term.
   The telescope computed by a contraction fixes the context of its motive. *)
From CaTTExp.Kernel Require Import Displays Judgments.

Definition literal_terms Γ ts := map (show_tm Γ) ts.

Definition literal_pairs Γ bs :=
  flat_map (fun '(t, u) => [show_tm Γ t; show_tm Γ u]) bs.

(* Def 14 (spec/kernel-summary.md §§6, 8). *)
Fixpoint literal_value_fields Γ w : list display :=
  match w with
  | pulled X t N F => [show_tm Γ X; show_tm Γ t; show_tm Γ N] ++ literal_family_fields Γ F
  | itself N F => show_tm Γ N :: literal_family_fields Γ F
  | structure Z P => [show_tm Γ Z; show_sg Γ P false]
  end
with literal_family_fields Γ F : list display :=
  match F with
  | Fam _ _ ts => literal_terms Γ ts
  | Val w => literal_value_fields Γ w
  end.

Definition literal_motive_value_fields Γ W :=
  match W with
  | motive_direct w => literal_value_fields Γ w
  | motive_after w t => show_tm Γ t :: literal_value_fields Γ w
  end.

Definition literal_natural_fields Γ D :=
  match D with
  | no_families => []
  | displayed_families sources _ F G =>
    literal_terms Γ sources ++ literal_motive_value_fields Γ F ++ literal_motive_value_fields Γ G
  end.

(* Defs 13–14 (spec/kernel-summary.md §§6, 8). *)
Definition literal_entry_fields Γ e :=
  match e with
  | carrier | el _ _ => []
  | proj B => [show_tm Γ B]
  | field A _ => [show_ty Γ A]
  | over w | over_cell_first w _ => [show_tm Γ w]
  | over_value w _ | over_value_first w _ => literal_value_fields Γ w
  | over_cell w c ins _ => show_tm Γ w :: show_tm Γ c :: literal_terms Γ ins
  | star_cell _ F G _ bs | star_cell_first F G _ bs =>
    literal_value_fields Γ F ++ literal_value_fields Γ G ++ literal_pairs Γ bs
  end.

Fixpoint literal_signature_fields Γ es :=
  match es with
  | [] => []
  | e :: es => literal_entry_fields (sg_ctx es ++ Γ) e ++ literal_signature_fields Γ es
  end.

Definition literal_arrow_fields Γ Xs Ys A bs p q r :=
  literal_terms Γ Xs ++ literal_terms Γ Ys ++ [show_tm Γ A] ++
  literal_pairs Γ bs ++ literal_terms Γ [p; q; r].

Definition literal_residual_fields Γ A C Ws t :=
  [show_tm Γ A; show_tm Γ C] ++ literal_terms Γ Ws ++ [show_tm Γ t].

(* Defs 11 and 16 (spec/kernel-summary.md §§4, 6). *)
Definition literal_telescope_fields Γ E :=
  match E with
  | ePt _ _ A u => [show_ty Γ A; show_tm Γ u]
  | eLift P s => show_sg Γ P false :: literal_terms Γ s
  | eMor P s => show_sg Γ P true :: literal_terms Γ s
  | eArr Xs Ys A bs p q r => literal_arrow_fields Γ Xs Ys A bs p q r
  | eRes _ A C Ws t => literal_residual_fields Γ A C Ws t
  end.

Definition literal_contraction_fields Γ M C p args :=
  let E := motive_tel M in
  [show_tel Γ E; show_tm Γ p] ++ literal_terms Γ args ++
  match contracts_to Γ E with
  | None => []
  | Some K =>
    let Δ := telescope K ++ Γ in
    show_ty Δ C ::
    match M with
    | ordinary_motive _ => []
    | family_motive P _ sources d F G =>
      [show_natural Δ P C (displayed_families sources d F G)]
    end
  end.

Definition literal_term_fields Γ t :=
  match t with
  | var _ => []
  | coh D A s => [show_ctx D; show_ty D A] ++ literal_terms Γ s
  | op _ s => literal_terms Γ s
  | con M C p s => literal_contraction_fields Γ M C p s
  | conb M C p => literal_contraction_fields Γ M C p []
  | inv _ _ A x y t s s' l r => show_ty Γ A :: literal_terms Γ [x; y; t; s; s'; l; r]
  | gen P _ => [show_sg Γ P false]
  | lft P s _ => show_sg Γ P false :: literal_terms Γ s
  | arr Xs Ys A bs p q r _ => literal_arrow_fields Γ Xs Ys A bs p q r
  | res _ A C Ws t _ => literal_residual_fields Γ A C Ws t
  end.

Definition literal_children (x : display) : list display :=
  match x with
  | show_ctx [] => []
  | show_ctx (A :: Γ) => [show_ctx Γ; show_ty Γ A]
  | show_ty Γ star => []
  | show_ty Γ (maps Xs Z) => show_tm Γ Z :: literal_terms Γ Xs
  | show_ty Γ (cell _ _ A t u) => [show_ty Γ A; show_tm Γ t; show_tm Γ u]
  | show_tm Γ t => literal_term_fields Γ t
  | show_args Γ s _ => literal_terms Γ s
  | show_sub Γ s D => show_ctx D :: literal_terms Γ s
  | show_tel Γ E => literal_telescope_fields Γ E
  | show_sg Γ P _ => literal_signature_fields Γ (entries P)
  (* The naturality test uses its signature and motive as parameters.
     Their literal occurrences in a contraction were recorded above. *)
  | show_natural Γ _ _ D => literal_natural_fields Γ D
  end.

Inductive literal_part : display -> display -> Prop :=
| literal_here x : literal_part x x
| literal_below x y z :
    In y (literal_children x) -> literal_part y z -> literal_part x z.
