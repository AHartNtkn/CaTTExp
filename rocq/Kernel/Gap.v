From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax Kernel.Multimap.
Import ListNotations.

(* Chapter 8's gap mark mix(P|Q) on multimaps (spec 08 §8.1, "gap marks"),
   as a boolean judgment over a view of the multimap names, a test for the
   context's declared gap marks and a test for grpd_1 objects.

   A term t whose type is a multimap ⟪x₀ … x_{n-1}⟫ → Z (Multimap.v) has
   mix lo gap hi when, with P = inputs lo .. gap-1 and Q = inputs gap .. hi-1
   (both nonempty), one of the following holds:
   - declared: t is a variable declared with that mark;
   - source: every input of P is grpd_1, or every input of Q is (one grpd_1
     input in a longer block is not enough: [source_needs_whole_block]);
   - closure: t is planar substitution of g : Φ → X into the slot a of f, and
     f has the mark at the blocks that the slot maps to these (a cut into L or
     R shifts the blocks, a cut into P or Q enlarges that block by |Φ| - 1).
   Not here: the target clause (it needs linv_p, R7), the cells clause, and
   evidence (intro, conj, cut), which wait for the evidence layer. Nothing yet
   checks that a declared mix fits its variable's type (blocks_ok on the
   declared type); that test is needed before this file is wired in. Leaving
   clauses out only refuses marks, so the judgment stays sound. *)

Section Gap.
Context {K : Type} (view : K -> option mm_name)
  (declared : nat -> nat -> nat -> nat -> bool)   (* variable x has mix lo gap hi *)
  (grpd1 : Tm K -> bool)                          (* the object is grpd_1 *)
  (type_of : Tm K -> option (Ty K)).

Fixpoint sub_terms (s : Sub K) : list (Tm K) :=
  match s with sub_empty => [] | sub_extend r t => sub_terms r ++ [t] end.

(* The inputs and target of a multimap type *)
Definition inputs_of (A : Ty K) : option (list (Tm K) * Tm K) :=
  match A with
  | arr star src z =>
      match src with
      | former k d_nil s => match view k with Some (mm_list _) => Some (sub_terms s, z) | _ => Some ([src], z) end
      | _ => Some ([src], z)
      end
  | _ => None
  end.

Definition blocks_ok n lo gap hi := Nat.ltb lo gap && Nat.ltb gap hi && Nat.leb hi n.

Definition source_clause (ins : list (Tm K)) lo gap hi :=
  forallb grpd1 (firstn (gap - lo) (skipn lo ins)) ||
  forallb grpd1 (firstn (hi - gap) (skipn gap ins)).

(* The blocks of f that a cut of Φ (b + 1 inputs) into slot a maps to
   (lo, gap, hi): every case of the closure clause, read backwards. An empty
   cut (Φ = ⟪⟫, which needs ⊤) is not covered. *)
Definition preimages a b lo gap hi : list (nat * nat * nat) :=
  (if Nat.leb hi a then [(lo, gap, hi)] else []) ++
  (if Nat.ltb (a + b) lo then [(lo - b, gap - b, hi - b)] else []) ++
  (if Nat.leb lo a && Nat.ltb (a + b) gap then [(lo, gap - b, hi - b)] else []) ++
  (if Nat.leb gap a && Nat.ltb (a + b) hi then [(lo, gap, hi - b)] else []).

Fixpoint gap_at (fuel : nat) (t : Tm K) lo gap hi : bool :=
  match fuel with
  | 0 => false
  | S fuel =>
      match type_of t with
      | None => false
      | Some A =>
          match inputs_of A with
          | None => false
          | Some (ins, _) =>
              blocks_ok (length ins) lo gap hi &&
              (match t with var x => declared x lo gap hi | _ => false end ||
               source_clause ins lo gap hi ||
               match t with
               | former k d_nil s =>
                   match view k with
                   | Some (mm_psub a b c) =>
                       existsb (fun '(l, g, h) => gap_at fuel (sub_lookup K s (a + b + c + 3)) l g h)
                               (preimages a b lo gap hi)
                   | _ => false
                   end
               | _ => false
               end)
          end
      end
  end.

Fixpoint tm_size (t : Tm K) : nat :=
  match t with
  | var _ | cst _ => 1
  | coh _ _ s | former _ _ s => S (sub_size s)
  end
with sub_size (s : Sub K) : nat :=
  match s with sub_empty => 0 | sub_extend r t => sub_size r + tm_size t end.

Definition gap_ok t lo gap hi := gap_at (tm_size t) t lo gap hi.

End Gap.

(* Inputs (T, A, W) with only T grpd_1. The mark (T | A W)
   holds; (T A | W) is refused. With it, every interchanger would be inv. *)
Local Definition only_first (t : Tm nat) : bool := match t with var 0 => true | _ => false end.
Example source_at_singleton : source_clause only_first [var 0; var 1; var 2] 0 1 3 = true.
Proof. reflexivity. Qed.
Example source_needs_whole_block : source_clause only_first [var 0; var 1; var 2] 0 2 3 = false.
Proof. reflexivity. Qed.
