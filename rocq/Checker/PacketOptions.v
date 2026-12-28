(* Enumerate the multiplicities supported by a residual boundary. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Checker Require Import GeneratorEquality.
Import ListNotations.

(* Remove one occurrence of every generator in a boundary packet. *)
Fixpoint remove_packet (packet left : list gcell) : option (list gcell) :=
  match packet with
  | [] => Some left
  | G :: packet => match remove1 G left with
    | Some rest => remove_packet packet rest
    | None => None end
  end.

(* Each complete nonempty packet consumes at least one generator of [left].
   The initial length bounds the number of complete packets. *)
Fixpoint packet_options_from (remaining count : nat) (packet left : list gcell) : list (nat * list gcell) :=
  (count, left) :: match remaining with
  | 0 => []
  | S remaining => match remove_packet packet left with
    | Some rest => packet_options_from remaining (S count) packet rest
    | None => [] end
  end.

Definition packet_options (packet left : list gcell) : list (nat * list gcell) :=
  packet_options_from (length left) 0 packet left.
