(* Enumerate solutions by choosing each ordered candidate's multiplicity once. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import GeneratorEquality CellOrder PacketOptions.

Fixpoint search_candidates (cs : list candidate) (a b : list gcell) : list (list gcell) :=
  match cs with
  | [] => if perm a b then [[]] else []
  | c :: cs =>
      let left := minus a b in
      let right := minus b a in
      flat_map (fun '(count, residual) =>
        let positive := concat (repeat (candidate_positive c) count) in
        map (app (repeat (candidate_generator c) count))
          (search_candidates cs (residual ++ positive) right))
        (packet_options (candidate_negative c) left)
  end.

Definition cell_solutions (cs : list candidate) (a b : list gcell) : list (list gcell) :=
  match order_candidates cs with
  | Some ordered => search_candidates ordered a b
  | None => []
  end.
