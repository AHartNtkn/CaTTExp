(* Defs 1 and 4 (spec/kernel-summary.md §1). The syntactic parts for which
   the kernel has typing judgments. Arguments
   of an application have the type supplied by the earlier arguments. The
   arity of an operation is obtained from the registry. *)
From CaTTExp.Kernel Require Import Judgments.

Inductive display :=
| show_ctx (Γ : list ty)
| show_ty (Γ : list ty) (A : ty)
| show_tm (Γ : list ty) (t : tm)
| show_args (Γ : list ty) (args : list tm) (D : list ty)
| show_sub (Γ : list ty) (args : list tm) (D : list ty)
| show_tel (Γ : list ty) (E : tel)
| show_sg (Γ : list ty) (P : sg) (partial : bool)
| show_natural (Γ : list ty) (P : sg) (C : ty) (D : natural_data).

Definition display_derivable Σ (x : display) : Prop :=
  match x with
  | show_ctx Γ => derivable Σ (j_ctx Γ)
  | show_ty Γ A => derivable Σ (j_ty Γ A)
  | show_tm Γ t => exists A, derivable Σ (j_tm Γ t A)
  | show_args Γ args D => derivable Σ (j_args Γ args D)
  | show_sub Γ args D => derivable Σ (j_sub Γ args D)
  | show_tel Γ E => exists T δ, telescope_contracts Σ Γ E T δ
  | show_sg Γ P partial =>
      side_holds (if partial then s_any P else s_signature P) /\
      Forall (derivable Σ) (sg_ok Γ P)
  | show_natural Γ P C D => derivable Σ (j_natural Γ P C D)
  end.

(* Def 14 (spec/kernel-summary.md §§6, 8). Literal fields of values and families. Their total objects and maps are
   generated terms and may contain these fields under extra binders. *)
Fixpoint value_displays (Γ : list ty) (w : value) : list display :=
  match w with
  | pulled S_ t N F => show_tm Γ S_ :: show_tm Γ t :: show_tm Γ N :: family_displays Γ F
  | itself N F => show_tm Γ N :: family_displays Γ F
  | structure Z P => [show_tm Γ Z; show_sg Γ P false]
  end
with family_displays (Γ : list ty) (F : family) : list display :=
  match F with
  | Fam _ _ parts => map (show_tm Γ) parts
  | Val w => value_displays Γ w
  end.

Definition motive_value_displays Γ F : list display :=
  match F with
  | motive_direct w => value_displays Γ w
  | motive_after w f => show_tm Γ f :: value_displays Γ w
  end.

Definition natural_data_displays Γ D : list display :=
  match D with
  | no_families => []
  | displayed_families sources _ F G =>
      map (show_tm Γ) sources ++ motive_value_displays Γ F ++ motive_value_displays Γ G
  end.

Definition earlier_declarations Γ es count :=
  skipn count (sg_ctx es) ++ Γ.

Definition recorded_source_width es r :=
  total entry_size (firstn (match r with
    | None => length es
    | Some count => length es - count
    end) es).

Definition recorded_source_displays Γ es X r : list display :=
  match recorded_source_width es r with
  | 0 => []
  | S count => [show_tm (earlier_declarations Γ es (S count)) (unwk (S count) X)]
  end.

Definition recorded_cell_source_displays Γ es r : list display :=
  flat_map (fun X => recorded_source_displays Γ es X r)
    (inputs (view (pT (cell_transport es)))).

Definition entry_value_displays Γ es w : list display :=
  let count := from_declaration es in
  value_displays (earlier_declarations Γ es count)
    (sub_value (fun i => var (i - count)) w).

Definition entry_term_displays Γ es ts : list display :=
  let count := from_declaration es in
  map (fun t => show_tm (earlier_declarations Γ es count) (unwk count t)) ts.

(* Defs 13–14 (spec/kernel-summary.md §§6, 8). A signature records its
   sources and values with the declaration prefixes on which they depend. *)
Definition signature_entry_displays
    (Γ : list ty) (es : list entry) (e : entry) : list display :=
  let Δ := sg_ctx es ++ Γ in
  match e with
  | carrier | el _ _ => []
  | proj B => [show_tm Δ B]
  | field A _ => [show_ty Δ A]
  | over w | over_cell_first w _ => [show_tm Δ w]
  | over_value w _ | over_value_first w _ => value_displays Δ w
  | over_cell w c i _ => map (show_tm Δ) (w :: c :: i)
  | star_cell _ F G _ bs | star_cell_first F G _ bs =>
      value_displays Δ F ++ value_displays Δ G ++
      map (show_tm Δ) (flat_map (fun ab => [fst ab; snd ab]) bs)
  end.

(* Over entries and recorded sources also have views in their shorter contexts. *)
Definition earlier_entry_displays (Γ : list ty) (es : list entry) (e : entry) : list display :=
  match e with
  | carrier | el _ _ | proj _ => []
  | field A r => flat_map (fun field => recorded_source_displays Γ es (fst field) (snd field))
      (combine (fst (base_type A)) r)
  | over w => entry_term_displays Γ es [w]
  | over_value w r | over_value_first w r =>
      entry_value_displays Γ es w ++ recorded_source_displays Γ es (val_total w) r
  | over_cell w c i r => entry_term_displays Γ es (w :: c :: i) ++ recorded_cell_source_displays Γ es r
  | over_cell_first w r => entry_term_displays Γ es [w] ++ recorded_cell_source_displays Γ es r
  | star_cell _ F G r _ | star_cell_first F G r _ =>
      recorded_source_displays Γ es (val_total (fst (star_ends F G))) r
  end.

Fixpoint signature_displays
    (Γ : list ty) (es : list entry) : list display :=
  match es with
  | [] => []
  | e :: es => signature_entry_displays Γ es e ++ earlier_entry_displays Γ es e ++
      signature_displays Γ es
  end.

Definition arrow_displays Γ Xs Ys Z bs p q r : list display :=
  map (show_tm Γ) (Xs ++ Ys ++ Z :: p :: q :: r ::
    flat_map (fun ab => [fst ab; snd ab]) bs).

Definition residual_displays Γ X Z Ws t : list display :=
  map (show_tm Γ) (X :: Z :: t :: Ws).

Definition telescope_displays Γ E : list display :=
  match E with
  | ePt _ _ A u => [show_ty Γ A; show_tm Γ u]
  | eLift P s => [show_sg Γ P false; show_args Γ s (sg_ctx (entries P))]
  | eMor P s => [show_sg Γ P true; show_args Γ s (sg_ctx (entries P))]
  | eArr Xs Ys Z bs p q r => arrow_displays Γ Xs Ys Z bs p q r
  | eRes _ X Z Ws t => residual_displays Γ X Z Ws t
  end.

Definition contraction_displays Γ E C p (args : option (list tm)) : list display :=
  show_tel Γ (motive_tel E) :: show_tm Γ p ::
  match contracts_to Γ (motive_tel E) with
  | None => []
  | Some K =>
      let Δ := telescope K ++ Γ in
      show_ty Δ C ::
      (match E with
       | ordinary_motive _ => []
       | family_motive P _ sources d F G =>
         [show_natural Δ P C (displayed_families sources d F G)]
       end) ++
      (match args with None => [] | Some s => [show_args Γ s (telescope K)] end)
  end.

Definition term_displays Σ Γ t : list display :=
  match t with
  | var _ => []
  | coh D A s => [show_ty D A; show_sub Γ s D]
  | op h s => match symbol Σ h with
              | Some (D, _) => [show_sub Γ s D] | None => [] end
  | con E C p s => contraction_displays Γ E C p (Some s)
  | conb E C p => contraction_displays Γ E C p None
  | inv _ _ A x y t s s' l r => show_ty Γ A :: map (show_tm Γ) [x; y; t; s; s'; l; r]
  | gen P _ => [show_sg Γ P false]
  | lft P s _ => [show_sg Γ P false; show_args Γ s (sg_ctx (entries P))]
  | arr Xs Ys Z bs p q r _ => arrow_displays Γ Xs Ys Z bs p q r
  | res _ X Z Ws t _ => residual_displays Γ X Z Ws t
  end.

Definition judgment_displays J : list display :=
  match J with
  | j_ctx Γ => [show_ctx Γ]
  | j_ty Γ A => [show_ctx Γ; show_ty Γ A]
  | j_tm Γ t A => [show_ctx Γ; show_tm Γ t; show_ty Γ A]
  | j_args Γ s D => [show_ctx Γ; show_args Γ s D]
  | j_sub Γ s D => [show_ctx Γ; show_sub Γ s D; show_ctx D]
  | j_natural Γ P C D => [show_natural Γ P C D]
  | j_side _ => []  (* Shape tests have no ambient typing context. *)
  end.

Definition display_children Σ (x : display) : list display :=
  match x with
  | show_ctx [] => []
  | show_ctx (A :: Γ) => [show_ctx Γ; show_ty Γ A]
  | show_ty Γ star => []
  | show_ty Γ (maps Xs Z) => map (show_tm Γ) (Z :: Xs)
  | show_ty Γ (cell _ _ A t u) => [show_ty Γ A; show_tm Γ t; show_tm Γ u]
  | show_tm Γ t => term_displays Σ Γ t
  | show_args Γ (t :: s) (A :: D) => [show_tm Γ t; show_ty Γ (A[^ s]); show_args Γ s D]
  | show_args _ _ _ => []
  | show_sub Γ s D => [show_ctx D; show_args Γ s D]
  | show_tel Γ E => telescope_displays Γ E ++
      match contracts_to Γ E with
      | None => []
      | Some K => [show_ctx (telescope K ++ Γ); show_args Γ (point_ K) (telescope K)]
      end
  | show_sg Γ P _ =>
      flat_map judgment_displays (sg_ok Γ P) ++ signature_displays Γ (entries P)
  | show_natural Γ _ _ D =>
      flat_map judgment_displays (natural_data_ok Γ D) ++ natural_data_displays Γ D
  end.

Inductive displayed_part Σ : display -> display -> Prop :=
| displayed_here x : displayed_part Σ x x
| displayed_below x y z :
    In y (display_children Σ x) -> displayed_part Σ y z -> displayed_part Σ x z.
