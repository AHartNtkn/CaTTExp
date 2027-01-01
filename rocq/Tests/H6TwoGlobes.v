(* H.6: retain both valid endpoint arrows before testing the directed 2-cell. *)
From CaTTExp.Tests Require Import OverStar.

Local Definition I := I_.
Local Definition square := tensor_sg I I.
Local Definition D := gen square 0.
Local Definition universal := gen square 1.

Local Definition fixed_family_context W :=
  sub_ctx (at_ [bang W; W; top]) (firstn (fib_size - 2) (FC Cocart After)).
Local Definition Γ := fixed_family_context D ++ fixed_family_context I.
Local Definition point_over es k W :=
  let a := fld es (maps [top] (var (total entry_size es - 1))) in
  let F := Fam Cocart After (vs k (fib_size - 2) ++ [bang W; W]) in
  valued a (wk_value (total entry_size a) (itself top F)).
Local Definition points :=
  point_over (point_over [el Cocart After; carrier] (fib_size - 2) I) 0 D.

Local Definition arrow_type k :=
  cell To 1 (maps [top] (var (18 + k))) (var (9 + k)) (var (4 + k)).

(* Read each endpoint in the chosen representatives for the two fibres.
   The supplied equivalence for x gives P → I, and the supplied map for
   y gives D → El. Their projections agree because the intervening base
   is terminal. *)
Local Definition endpoint_arrow es k b :=
  let entries := fld es (arrow_type k) in
  let '(A, _, _) := declared entries in
  let B := total_of entries A in
  let P := gen B 0 in
  let endpoint := term (at_end (the_I 1) b (map_cel [I; I] D universal)) in
  let q := thenm P I D (back I P (var (7 + k))) endpoint in
  let E := var (18 + k) in
  let X := var (19 + k) in
  let p := var (17 + k) in
  let y := var (5 + k) in
  let y_hat := var (4 + k) in
  let w := thenm P D E q y_hat in
  let z := gen B 2 in
  let q_drop := thenm P D top q (bang D) in
  let y_proj := thenm D E X y_hat p in
  let y_over := thenm D top X (bang D) y in
  let c := glue (H1 P X)
    [thenm P E X w p; thenm P D X q y_proj; thenm P D X q y_over;
     thenm P top X q_drop y; thenm P top X z y]
    [(1, 0, assoc P D E X q y_hat p);
     (1, 2, whisk_eq P D X q y_proj y_over (var (3 + k)));
     (2, 3, assoc P D top X q (bang D) y);
     (3, 4, term (postc (Cel (view (eqT (maps [P] top) q_drop z)) (top_eq P q_drop z)) X y))]
    0 4 in
  valued_by w c [] entries.

Local Definition boundary := endpoint_arrow (endpoint_arrow points 0 false) 3 true.
(* At the raw binary multimap the projection to the base ⊤ carries the
   reflexive comparison. Signature placement must refuse the directed
   two-cell before attempting to interpret this data as a cell over ⋆. *)
Local Definition directed_two_cell :=
  let es := fld boundary (cell To 1 (arrow_type 6) (var 5) (var 2)) in
  let over_terminal := term (postc (map_cel [I; I] D universal) top (bang D)) in
  Sg First (valued_by universal (reflT (maps [I; I] top) over_terminal) [] es).

Definition two_globe_acceptances (_ : unit) : list test :=
  [J (j_tm Γ (gen (Sg First boundary) 0) star)].

Definition two_globe_refusals (_ : unit) : list test :=
  [refuses_at (j_tm Γ (gen directed_two_cell 0) star)
    (j_side (s_signature directed_two_cell))].
