From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax Kernel.Multimap.
Import ListNotations.

(* Chapter 8's gap mark mix(P|Q) on multimaps (spec 08 §8.1, "gap marks"),
   as a boolean judgment over a view of the multimap names and a test for the
   context's declared gap marks.

   A term t whose type is a multimap ⟪x₀ … x_{n-1}⟫ → Z (Multimap.v) has
   mix lo gap hi when, with P = inputs lo .. gap-1 and Q = inputs gap .. hi-1
   (both nonempty), one of the following holds:
   - declared: t is a variable declared with that mark;
   (There is no source clause. The spec now derives it, in the repaired form
   "every input of P, or every input of Q, is grpd_1", and the earlier form
   "some input is grpd_1" is refuted: n ∘ (u, 1) would get mix(⊤ A | W).
   source_refused below checks that a grpd_1 input alone gives no mark.)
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

(* Regression test for the dropped source clause: a two-input multimap
   variable with no declared mark gets no mix mark, whatever its inputs are.
   With the same type lookup, a declared mark is found, so the first example
   does not fail for another reason. *)
Section Examples.
Definition ex_view (k : nat) : option mm_name :=
  match k with 0 => Some (mm_list 2) | _ => None end.
Definition ex_type (t : Tm nat) : option (Ty nat) :=
  Some (arr star (former 0 d_nil (sub_extend (sub_extend sub_empty (var 0)) (var 1))) (var 2)).

Example source_refused :
  gap_ok ex_view (fun _ _ _ _ => false) ex_type (var 3) 0 1 2 = false.
Proof. reflexivity. Qed.

Example declared_found :
  gap_ok ex_view (fun x lo g hi => Nat.eqb x 3 && Nat.eqb lo 0 && Nat.eqb g 1 && Nat.eqb hi 2)
    ex_type (var 3) 0 1 2 = true.
Proof. reflexivity. Qed.
End Examples.
