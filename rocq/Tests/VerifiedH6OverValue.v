(* Exact family over-values from H.6. *)
From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Facts Require Import KernelDecidable.

Local Definition twice_terminal := gen (sum_sg top top) 0.
Local Definition terminal_family_context W :=
  sub_ctx (at_ [bang W; W; top]) (firstn 6 (sg_ctx [el Cocart After; carrier])).
Local Definition terminal_family_at k W :=
  itself top (Fam Cocart After (vs k 6 ++ [bang W; W])).
Local Definition family_context :=
  terminal_family_context twice_terminal ++ terminal_family_context top.

(* a is over ⊤, while b is over ⊤ ⊔ ⊤. *)
Local Definition point_over es k W :=
  let a := fld es (maps [top] (var (total entry_size es - 1))) in
  valued a (wk_value (total entry_size a) (terminal_family_at k W)).
Local Definition point_entries :=
  point_over (point_over [el Cocart After; carrier] 6 top) 0 twice_terminal.

Local Definition value_at (k : kind) : sg :=
  let X := var (total entry_size point_entries - 1) in
  let es := fld point_entries (cell k 1 (maps [top] X) (var 9) (var 4)) in
  let '(A, _, _) := declared es in
  let B := total_of es A in
  let P := gen B 0 in
  let D := twice_terminal in
  let E := var 18 in
  let X := var 19 in
  let p := var 17 in
  let b := var 5 in
  let b_hat := var 4 in
  let i := gen (sum_sg top top) 1 in
  let q := thenm P top D (bang P) i in
  let w := thenm P D E q b_hat in
  let z := gen B 2 in
  let q_drop := thenm P D top q (bang D) in
  let b_proj := thenm D E X b_hat p in
  let b_over := thenm D top X (bang D) b in
  let steps := [thenm P E X w p; thenm P D X q b_proj; thenm P D X q b_over;
    thenm P top X q_drop b; thenm P top X z b] in
  let c := glue (H1 P X) steps
    [(1, 0, assoc P D E X q b_hat p);
     (1, 2, whisk_eq P D X q b_proj b_over (var 3));
     (2, 3, assoc P D top X q (bang D) b);
     (3, 4, term (postc (Cel (view (eqT (maps [P] top) q_drop z)) (top_eq P q_drop z)) X b))]
    0 4 in
  Sg First (valued_by w c [] es).

Local Definition directed_signature := value_at To.
Local Definition equality_signature := value_at Eq.

Example noninvertible_value_refused_for_equality :
  let J := j_side (s_signature equality_signature) in
  check_kernel [] J = side_fails J.
Proof. lazy. reflexivity. Qed.

Example noninvertible_value_has_arrow_placement :
  check_kernel [] (j_side (s_signature directed_signature)) = fine.
Proof. lazy. reflexivity. Qed.

Definition noninvertible_over_value (k : kind) : test :=
  let P := value_at k in
  let subject := j_tm family_context (gen P 0) star in
  match k with
  | To => J subject
  | Eq => refuses_at subject (j_side (s_signature P))
  end.
