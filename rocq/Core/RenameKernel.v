(* A renaming of declared constants preserves every judgment, indices included.

   A signature here is any table that has the kernel's rows at the kernel's heads
   and its own rows at declared constants ([with_constants]). The map rho has to
   preserve the equality test of names, and to send the row of each constant to the
   renamed row of its image.

   NOT PROVED YET: the rows of first and last structures commute with the renaming.
   This is the hypothesis [structure_rows_rename] of the theorem. The proof waits for
   the new reading of sources in Structures.v (S138 in notes/open-issues.md). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Side Core.Multimap
  Core.Relabel Core.RenameHeads Core.RelabelTyping Core.RenameRows Core.RenamePlanar
  Core.RenameCoherenceRows Core.RenameShapes Core.RenameConeLists.

Section Constants.
Context {N : Type} (eqN : N -> N -> bool) (sound : forall a b, eqN a b = true -> a = b)
  (rows : N -> Data (head N) -> option (row (head N))).
Definition with_constants : table (head N) :=
  let T := kernel eqN sound in {|
  term_rows := fun k ix => match k with defined n => rows n ix | _ => term_rows (head N) T k ix end;
  same_name := same_name (head N) T; same_name_sound := same_name_sound (head N) T;
  pasting := pasting (head N) T; coherence_case := coherence_case (head N) T;
  operation_case := operation_case (head N) T; width := width (head N) T;
  width_subst := width_subst (head N) T; width_former := width_former (head N) T |}.
End Constants.

Section Renaming.
Context {M N : Type} {eqM : M -> M -> bool} {eqN : N -> N -> bool} (rho : M -> N)
  `{same_f : respects _ _ eqM eqN rho}
  (soundM : forall a b, eqM a b = true -> a = b) (soundN : forall a b, eqN a b = true -> a = b)
  (rowsM : M -> Data (head M) -> option (row (head M))) (rowsN : N -> Data (head N) -> option (row (head N))).
Local Abbreviation K := (head M).
Local Abbreviation L := (head N).
Local Abbreviation label := (rename_head rho).
Local Abbreviation S := (with_constants eqM soundM rowsM).
Local Abbreviation T := (with_constants eqN soundN rowsN).

Hypothesis constants_rename : forall n ix r, rowsM n ix = Some r ->
  rowsN (rho n) (relabel_data label ix) = Some (relabel_row label r).
Hypothesis structure_rows_rename : forall b ix r, kernel_rows eqM (structure b) ix = Some r ->
  kernel_rows eqN (structure b) (relabel_data label ix) = Some (relabel_row label r).

Lemma rows_rename k ix r : term_rows K S k ix = Some r ->
  term_rows L T (label k) (relabel_data label ix) = Some (relabel_row label r).
Proof.
  destruct k as [c|m|b|d|b|p|b|f|n]; cbn [with_constants kernel term_rows rename_head]; intros row;
    [| |now apply structure_rows_rename| | | | | |now apply constants_rename]; cbn [kernel_rows] in *.
  - rewrite (coherence_row_relabel (rho := rho) (accept eqM) (accept eqN) kernel_accept_relabel), row. reflexivity.
  - rewrite (multimap_row_relabel (rho := rho)), row. reflexivity.
  - rewrite (descent_row_relabel (rho := rho)), row. reflexivity.
  - rewrite (shape_row_relabel (rho := rho)), row. reflexivity.
  - rewrite (product_row_relabel (rho := rho)), row. reflexivity.
  - rewrite (cone_list_row_relabel (rho := rho)), row. reflexivity.
  - rewrite (fill_row_relabel (rho := rho)), row. reflexivity.
Qed.

Lemma pasting_renames D : pasting K S D = true -> pasting L T (relabel_ctx label D) = true.
Proof.
  change (is_pasting D = true -> is_pasting (relabel_ctx label D) = true).
  unfold is_pasting. now rewrite (proj1 (proj2 (proj2 (plain_relabel label)))).
Qed.
Lemma coherence_renames D A t u :
  coherence_case K S D A t u || operation_case K S D A t u = true ->
  coherence_case L T (relabel_ctx label D) (relabel_ty label A) (relabel_tm label t) (relabel_tm label u) ||
  operation_case L T (relabel_ctx label D) (relabel_ty label A) (relabel_tm label t) (relabel_tm label u) = true.
Proof.
  change (gray_coherence D A t u || gray_operation D A t u = true ->
    gray_coherence (relabel_ctx label D) (relabel_ty label A) (relabel_tm label t) (relabel_tm label u) ||
    gray_operation (relabel_ctx label D) (relabel_ty label A) (relabel_tm label t) (relabel_tm label u) = true).
  unfold gray_coherence, gray_operation.
  destruct (plain_relabel label) as [ty [tm [ctx _]]].
  now rewrite ctx, ty, !tm.
Qed.
Lemma width_renames t : width L T (relabel_tm label t) = width K S t.
Proof. destruct t as [| |k ix s]; [reflexivity..|]. destruct k, ix; reflexivity. Qed.

Theorem ctx_renames G : ok_ctx K S G -> ok_ctx L T (relabel_ctx label G).
Proof. exact (relabel_ctx_ok label S T rows_rename pasting_renames coherence_renames width_renames G). Qed.
Theorem ty_renames G A : ok_ty K S G A -> ok_ty L T (relabel_ctx label G) (relabel_ty label A).
Proof. exact (relabel_ty_ok label S T rows_rename pasting_renames coherence_renames width_renames G A). Qed.
Theorem tm_renames G t A : ok_tm K S G t A ->
  ok_tm L T (relabel_ctx label G) (relabel_tm label t) (relabel_ty label A).
Proof. exact (relabel_tm_ok label S T rows_rename pasting_renames coherence_renames width_renames G t A). Qed.
Theorem sub_renames G s D : ok_sub K S G s D ->
  ok_sub L T (relabel_ctx label G) (relabel_sub label s) (relabel_ctx label D).
Proof. exact (relabel_sub_ok label S T rows_rename pasting_renames coherence_renames width_renames G s D). Qed.
End Renaming.
Print Assumptions rows_rename.
Print Assumptions ctx_renames.
Print Assumptions ty_renames.
Print Assumptions tm_renames.
Print Assumptions sub_renames.
