(* The map of pullbacks used to compare the two source choices for El transport. *)
From CaTTExp.Kernel Require Import Notions.

Definition pullback_source_args E S_ X p b W h :=
  let composite := thenm W S_ X h b in
  let Q := pull_sg E W X p composite in
  let U := gen Q 0 in
  let e := gen Q 1 in let w := gen Q 2 in
  let z := thenm U W S_ w h in
  let left := thenm U E X e p in
  let center := thenm U W X w composite in
  let right := thenm U S_ X z b in
  let c := glue (H1 U X) [left; center; right]
    [(0, 1, gen Q 3); (1, 2, assoc U W S_ X w h b)] 0 2 in
  [c; z; e; U].

Definition pullback_source_map E S_ X p b W h :=
  lft (pull_sg E S_ X p b) (pullback_source_args E S_ X p b W h) 0.

Definition pullback_source_total_comparison E S_ X p b W h :=
  cone_beta (pull_sg E S_ X p b) (pullback_source_args E S_ X p b W h) 1.

Definition pullback_source_base_comparison E S_ X p b W h :=
  cone_beta (pull_sg E S_ X p b) (pullback_source_args E S_ X p b W h) 2.
