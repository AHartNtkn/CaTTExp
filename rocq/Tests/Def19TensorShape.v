From CaTTExp.Tests Require Import OverStar.

Local Definition prefix := [el Cart Before; carrier].
Local Definition T_at k := var (fib_size + k).
Local Definition El_at k := fam Cart Before k.

(* The arrow classifier H for the first fullness entry. The map represented
   by its directed cell starts at the pullback along b, at this variance. *)
Definition fullness_arrows : sg :=
  let inner := [field (maps [var 1] (T_at 2)) [Some 1];
                field (maps [var 0] (T_at 1)) [Some 1]; carrier] in
  let F m := pulled (var 2) m (T_at 3) (El_at 3) in
  Sg Last (star_cell To (F (var 1)) (F (var 0)) (Some 3) [] :: inner).

Local Definition d_entries : list entry :=
  let H := gen fullness_arrows in
  fld prefix (cell To 0 (maps [H 0] (T_at 0)) (H 1) (H 2)).

Definition d_value_at k : tm * tm :=
  let H := gen (wk_sg k fullness_arrows) in
  let X := T_at k in let F := El_at k in
  let E := fam_total F in let p := fam_map F in
  let a := H 1 in let b := H 2 in
  let B := pull_sg E (H 0) X p b in
  let A := pull_sg E (H 0) X p a in
  let P := gen B 0 in let Q := gen A 0 in
  let q := gen A 1 in let qa := gen A 2 in let qb := gen B 2 in
  let g := H 3 in
  let wa := thenm P Q (H 0) g qa in
  let w := thenm P Q E g q in
  let qa_to_X := thenm Q (H 0) X qa a in
  let q_to_X := thenm Q E X q p in
  let c := glue (H1 P X)
    [thenm P E X w p; thenm P Q X g q_to_X; thenm P Q X g qa_to_X;
     thenm P (H 0) X wa a; thenm P (H 0) X qb a]
    [(1, 0, assoc P Q E X g q p);
     (1, 2, whisk_eq P Q X g q_to_X qa_to_X (gen A 3));
     (2, 3, assoc P Q (H 0) X g qa a);
     (3, 4, term (postc (Cel (view (eqT (maps [P] (H 0)) wa qb)) (H 4)) X a))]
    0 4 in
  (w, c).

Definition d_over : list entry :=
  let '(w, c) := d_value_at 1 in
  valued_by w c [] d_entries.

Local Definition tensor_slice T F :=
  let C := core T in
  let E := fam_total F in
  let p := fam_map F in
  let P := pull_sg E C T p (Core.incl T) in
  let source := wk 2 (gen P 0) in
  let es := fld [proj (wk 1 C); carrier] (maps (on_disk false source 1) (var 1)) in
  Sg First (over (wk 1 (list_proj false source 1 (wk 2 C) (wk 2 (gen P 2)))) :: es).

Local Definition terminal_family_context :=
  sub_ctx (at_ [id_ob top; top; top]) (firstn (fib_size - 2) (FC Cart Before)).

Local Definition terminal_family :=
  itself top (Fam Cart Before (vs 0 (fib_size - 2) ++ [id_ob top; top])).

Definition tensor_fixture_at es :=
  let a := fld es (maps [top] (T_at (total entry_size es - total entry_size prefix))) in
  let ea := valued a (wk_value (total entry_size a) terminal_family) in
  let k := total entry_size ea - total entry_size prefix in
  let c := fld ea (maps [core (T_at k)] (T_at k)) in
  Sg First (valued c (structure (T_at (S k)) (tensor_slice (T_at (S k)) (El_at (S k))))).
