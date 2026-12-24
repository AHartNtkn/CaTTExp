(* Exact relabelling of the coherence, shape and cone-list rows of the kernel. *)
From CaTTExp Require Import Core.Kernel Core.Contract Core.Typing Core.UniverseDeclarations
  Core.OrdinaryHeadRelabel.
From CaTTExp Require Import Core.TypingRelabel Core.OrdinaryCoherenceRowRelabel Core.OrdinaryPlanarRelabel
  Core.OrdinaryShapeRelabel Core.OrdinaryConeListRelabel.
Local Abbreviation label := (@ordinary_head_in declaration_name).
Lemma kernel_coherence_rows_relabel c ix :
  kernel_rows declaration_eqb (rule c) (relabel_data label ix) =
    option_map (relabel_row label)
      (kernel_rows (fun e : Empty_set => match e with end) (rule c) ix).
Proof. cbn [kernel_rows]. apply coherence_row_relabel, kernel_accept_relabel. Qed.
Print Assumptions kernel_coherence_rows_relabel.

Lemma kernel_shape_rows_relabel b ix :
  kernel_rows declaration_eqb (shape b) (relabel_data label ix) =
    option_map (relabel_row label)
      (kernel_rows (fun e : Empty_set => match e with end) (shape b) ix).
Proof. apply shape_row_relabel. Qed.
Print Assumptions kernel_shape_rows_relabel.

Lemma kernel_cone_list_rows_relabel b ix :
  kernel_rows declaration_eqb (cone_list b) (relabel_data label ix) =
    option_map (relabel_row label)
      (kernel_rows (fun e : Empty_set => match e with end) (cone_list b) ix).
Proof. apply cone_list_row_relabel. Qed.
Print Assumptions kernel_cone_list_rows_relabel.
