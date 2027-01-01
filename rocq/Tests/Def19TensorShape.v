From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Kernel Require Import FullStar.

Local Definition prefix := [el Cart Before; carrier].
Local Definition T_at k := var (fib_size + k).
Local Definition El_at k := fam Cart Before k.

Definition fullness_arrows : sg := full_star_arrows (T_at 0) (El_at 0).

Definition d_value_at k : tm * tm :=
  full_star_classifier_value (wk_sg k fullness_arrows) (T_at k) (El_at k).

Definition d_over : list entry :=
  match full_star_chosen_arrow prefix fib_size with
  | Some es => es
  | None => prefix
  end.

Local Lemma chosen_arrow_lookup :
  full_star_chosen_arrow prefix fib_size = Some d_over.
Proof. reflexivity. Qed.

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
