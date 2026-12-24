(* Exact relabelling of the coherence rows of the actual kernel. *)
From CaTTExp Require Import Core.Kernel Core.Contract Core.Typing Core.UniverseDeclarations
  Core.OrdinaryHeadRelabel.
From CaTTExp Require Import Core.TypingRelabel Core.OrdinaryCoherenceRowRelabel Core.OrdinaryPlanarRelabel.
Local Abbreviation label := (@ordinary_head_in declaration_name).
Lemma kernel_coherence_rows_relabel c ix :
  kernel_rows declaration_eqb (rule c) (relabel_data label ix) =
    option_map (relabel_row label)
      (kernel_rows (fun e : Empty_set => match e with end) (rule c) ix).
Proof. cbn [kernel_rows]. apply coherence_row_relabel, kernel_accept_relabel. Qed.
Print Assumptions kernel_coherence_rows_relabel.
