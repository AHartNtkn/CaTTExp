(* Toward S141 (notes/open-issues.md), whether the kernel's coherence rule accepts the
   whiskering S(h) ◃ c of a cell by planar substitution. On the whiskering pattern of
   height 1 the input word ([word_reading], Core/PlanarTree.v) reads the column of the
   cell alone, a disk, with the type of its top cell; at height 2 the ends of the type
   are unary coherences instead (both checked on the patterns of
   Core/PlanarWhiskerExamples.v, [reads_one], [reads_two]). Proved here: the globular
   rule accepts every disk of dimension at least 1 with the type of its top cell
   ([top_accepted]), and with any type like that one, cell by cell of the same support
   ([like_top_accepted], by WhiskerSide.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Contract Core.ContractInverse Core.ContractInduction.
From CaTTExp Require DesArity DesUnits WhiskerSide.

Section Disk.
Context {K : Type}.

Theorem top_accepted (B : Ty K) : all_arrows B = true -> 1 <= dim B -> globular_accept (disk B) (generic B) = true.
Proof.
  intros below d1.
  destruct (pure_sphere B below) as [pc pt]. destruct (deep_sphere B below) as [dc dt].
  assert (pD : pure_ctx (disk B) = true) by (unfold disk; cbn [pure_ctx]; now rewrite pc, pt).
  assert (dD : deep_ctx (disk B) = true) by (unfold disk; cbn [deep_ctx]; now rewrite dc, dt).
  destruct (unit_shape B below) as [ps _].
  destruct (plain_sphere B below) as [e [f _]].
  unfold globular_accept. rewrite pD. unfold disk at 1. rewrite ps. cbn [andb].
  unfold side. rewrite last_generic, (all_last B below). cbn [andb]. unfold side_cells.
  destruct (read_plain (K := K)) as [ty [tm [cx _]]]. rewrite (cx _ dD). unfold disk. rewrite e.
  remember (generic B) as G eqn:eG. destruct (dim B) as [|m] eqn:dm; [lia|].
  destruct G as [|C t u [|g]|C t u]; cbn [DesArity.disk_ty plain_ty] in f; try discriminate.
  cbn [deep_ty] in dt. apply andb_true_iff in dt as [d0 dt]. apply andb_true_iff in dt as [d1' d2].
  rewrite (ty _ d0), (tm _ d1'), (tm _ d2). injection f as -> -> ->.
  exact (DesUnits.disk_top_side m).
Qed.
(* The same disk with a type whose CaTT reading is like that of the top cell, cell by
   cell of the same support ([WhiskerSide.sim]): the ends may be unary coherences of
   the cells below, as the input word reads them from height 2 on. *)
Theorem like_top_accepted (B : Ty K) C t u : all_arrows B = true -> 1 <= dim B -> last_gaps C = true ->
  WhiskerSide.sim (read_ty (arr C t u)) (plain_ty (generic B)) -> globular_accept (disk B) (arr C t u) = true.
Proof.
  intros below d1 lC h.
  destruct (pure_sphere B below) as [pc pt]. destruct (deep_sphere B below) as [dc dt].
  assert (pD : pure_ctx (disk B) = true) by (unfold disk; cbn [pure_ctx]; now rewrite pc, pt).
  assert (dD : deep_ctx (disk B) = true) by (unfold disk; cbn [deep_ctx]; now rewrite dc, dt).
  destruct (unit_shape B below) as [ps _].
  destruct (plain_sphere B below) as [e [f _]].
  unfold globular_accept. rewrite pD. unfold disk at 1. rewrite ps. cbn [andb].
  unfold side. cbn [last_gaps]. rewrite lC. cbn [andb]. unfold side_cells.
  destruct (read_plain (K := K)) as [_ [_ [cx _]]]. rewrite (cx _ dD). unfold disk. rewrite e.
  rewrite f in h. destruct (dim B) as [|m]; [lia|]. exact (WhiskerSide.disk_side_sim m _ _ _ h).
Qed.

End Disk.
