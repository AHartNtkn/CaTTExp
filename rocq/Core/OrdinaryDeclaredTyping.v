(* Ordinary derivations are valid over every universe declaration prefix. *)
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.UniverseDeclarations
  Core.OrdinaryHeadRelabel.
From CaTTExp Require Import Core.TypingRelabel Core.OrdinaryRowRelabel
  Core.OrdinaryRuleRelabel Core.OrdinaryGradedRows.

Local Abbreviation K := (head Empty_set).
Local Abbreviation L := (head declaration_name).
Local Abbreviation label := (@ordinary_head_in declaration_name).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation rdata := (relabel_data label).

Lemma ordinary_declaration_rows fields k ix :
  declaration_rows fields (label k) (rdata ix) =
  option_map (relabel_row label) (term_rows K bare_kernel k ix).
Proof.
  destruct k; try contradiction.
  - apply kernel_coherence_rows_relabel.
  - apply multimap_row_relabel.
  - apply grpd_rows_relabel.
  - apply descent_row_relabel.
  - apply kernel_shape_rows_relabel.
  - apply product_row_relabel.
  - apply kernel_cone_list_rows_relabel.
Qed.

Section Typing.
Context (fields : registry).
Local Abbreviation target := (declaration_table fields).

Local Lemma declared_rows_ok k ix r :
  term_rows K bare_kernel k ix = Some r ->
  term_rows L target (label k) (rdata ix) = Some (relabel_row label r).
Proof.
  change (term_rows K bare_kernel k ix = Some r ->
    declaration_rows fields (label k) (rdata ix) = Some (relabel_row label r)).
  now rewrite ordinary_declaration_rows; intros ->.
Qed.

Local Abbreviation transport d :=
  (d label bare_kernel target declared_rows_ok
    (TypingRelabel.ordinary_pasting_preserved fields)
    (TypingRelabel.ordinary_coherence_preserved fields)
    (TypingRelabel.ordinary_width_preserved fields)).
Theorem ordinary_ctx_in_declarations G :
  ok_ctx K bare_kernel G -> ok_ctx L target (rctx G).
Proof. exact (transport relabel_ctx_ok G). Qed.
Theorem ordinary_ty_in_declarations G A :
  ok_ty K bare_kernel G A -> ok_ty L target (rctx G) (rty A).
Proof. exact (transport relabel_ty_ok G A). Qed.
Theorem ordinary_tm_in_declarations G t A :
  ok_tm K bare_kernel G t A -> ok_tm L target (rctx G) (rtm t) (rty A).
Proof. exact (ordinary_typing_relabel fields G t A declared_rows_ok). Qed.
Theorem ordinary_sub_in_declarations G s D :
  ok_sub K bare_kernel G s D -> ok_sub L target (rctx G) (rsub s) (rctx D).
Proof. exact (transport relabel_sub_ok G s D). Qed.
Theorem ordinary_premise_in_declarations p :
  ok_premise K bare_kernel p -> ok_premise L target (relabel_premise label p).
Proof. exact (transport relabel_premise_ok p). Qed.
Theorem ordinary_premises_in_declarations ps :
  ok_all K bare_kernel ps -> ok_all L target (List.map (relabel_premise label) ps).
Proof. exact (transport relabel_all_ok ps). Qed.
End Typing.
Print Assumptions ordinary_declaration_rows.
Print Assumptions ordinary_ctx_in_declarations.
Print Assumptions ordinary_ty_in_declarations.
Print Assumptions ordinary_tm_in_declarations.
Print Assumptions ordinary_sub_in_declarations.
Print Assumptions ordinary_premise_in_declarations.
Print Assumptions ordinary_premises_in_declarations.
