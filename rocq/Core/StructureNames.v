(* The names of the first-or-last rule (Core/Structures.v), and its heads at an
   index, apart from its rows, so that files that only write terms with these
   heads need not import the rows. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax.
Import ListNotations.

Inductive st_kind :=
| s_form       (* U_i, at a sort i *)
| s_gen        (* υ_d, the universal structure at an operation d *)
| s_lift       (* [σ]_i, the map of the lift at a sort i *)
| s_lift_cell  (* [σ]_d, the cell of the lift at an operation d *)
| s_unit       (* p⦃h⦄ for h between υ and τ *)
| s_nat        (* p⟨h⟩ for h out of σ *)
| s_nat_beta   (* p⟨1_σ⟩ ≡ p *)
| s_unit_beta. (* p⦃[τ]⦄ ≡ p *)

(* s_first: true for the first structure, false for the last *)
Record st_name := mk_st { s_kind : st_kind; s_first : bool; s_q : nat; s_i : nat }.

Definition st_kind_number k :=
  match k with s_form => 0 | s_gen => 1 | s_lift => 2 | s_lift_cell => 3 | s_unit => 4 | s_nat => 5 | s_nat_beta => 6 | s_unit_beta => 7 end.
Definition st_eqb a b :=
  Nat.eqb (st_kind_number (s_kind a)) (st_kind_number (s_kind b)) &&
  (Bool.eqb (s_first a) (s_first b) && (Nat.eqb (s_q a) (s_q b) && Nat.eqb (s_i a) (s_i b))).
Lemma st_eqb_sound a b : st_eqb a b = true -> a = b.
Proof.
  destruct a as [k f q i], b as [l g r j]; unfold st_eqb; cbn [s_kind s_first s_q s_i].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & e & -> & ->). apply Bool.eqb_prop in e. subst g.
  destruct k, l; try discriminate; reflexivity.
Qed.

Section Heads.
Context {K : Type} (st : st_name -> K).
Definition sig_ix (E : Ctx K) : Data K := d_ctx E [] d_nil.
(* A head at the signature given by the index ix: d_ctx E [] d_nil, or a first
   signature with its base, d_ctx E [] (d_sub t d_nil) *)
Definition at_head k first q i (ix : Data K) (s : Sub K) : Tm K := former (st (mk_st k first q i)) ix s.
End Heads.
