(* The first or last structure of a signature, with naturality
   (notes/ad-hoc-primitives.md §2.3; notes/rules-from-wanted-results.md §6.2),
   as rows of a table in the kernel without marks. One family of rows for both
   directions: the signature, the structures and the type of a morphism are
   shared, and the direction is a parameter of the name.

     (form)     U_i : ⋆ for each sort i,   υ : Σ[U]
     (lift)     σ : Σ[A]   ⟹   [σ] : υ → σ (first)   or   [σ] : σ → υ (last), a morphism
     (unit)     [υ] ≡ 1
     (nat)      c over the signature, h : σ → τ   ⟹   nat_c(h) : c[σ] ; T(h) ≡ S(h) ; c[τ]
     (nat-β)    nat_c(1_σ) ≡ the coherence cell

   Uniqueness is not a row: it is (nat) at [X] with (unit) (Lemma U there).

   A signature is an index context `d_ctx E []` whose first q entries are
   parameters, as in Core/Brep.v. Stage 1, the fragment encoded here: the
   entries after q are sorts X : ⋆ and operations d : S → T, where each of S
   and T is a sort or an object over the parameters. The first direction takes
   all of these. The last direction asks that every source be a sort, the
   linear case with one input. Not yet here: entries that are cells (of type
   → or ≡ between terms; their morphism cells need nat of their ends), sources
   and targets that are limits of sorts, multimaps, based sorts, (unit) at the
   cells, and nat at cells of every dimension. (nat) itself is stated for every
   signature of the fragment, whatever the direction, as the determination
   lemma of §2.3 needs.

   (nat-β) uses the cells of the identity morphism, which are coherence cells of
   type ≡ (Core/Contract.v).

   The type of a morphism is computed by the repaired program of
   notes/reviews/theorem-r-new-packages-check-2026-12-23.md §6: an entry d is
   moved by h_d, a term over the parameters by the identity, and only S(h),
   T(h) and other formers would use (nat). In this fragment S and T are sorts
   or terms over the parameters, so no type of a morphism uses (nat), and
   (nat) at an operation d of the signature is a row like any other c, with no
   claim nat_d(h) ≡ h_d built in. (nat) is stated only at c : S → T with S
   and T sorts or over the parameters, never at a directed cell with a source
   X ⊗ A (notes/kernel-combination-attack.md F1). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep.
Import ListNotations.

Inductive st_kind :=
| s_form       (* U_i, at a sort i *)
| s_gen        (* υ_d, the universal structure at an operation d *)
| s_lift       (* [σ]_i, the map of the lift at a sort i *)
| s_lift_cell  (* [σ]_d, the cell of the lift at an operation d *)
| s_unit       (* [υ]_i ≡ 1 *)
| s_nat        (* nat_c(h) *)
| s_nat_beta.  (* nat_c(1_σ) ≡ the coherence cell *)

(* s_first: true for the first structure, false for the last *)
Record st_name := mk_st { s_kind : st_kind; s_first : bool; s_q : nat; s_i : nat }.

Definition st_kind_number k :=
  match k with s_form => 0 | s_gen => 1 | s_lift => 2 | s_lift_cell => 3 | s_unit => 4 | s_nat => 5 | s_nat_beta => 6 end.
Definition st_eqb a b :=
  Nat.eqb (st_kind_number (s_kind a)) (st_kind_number (s_kind b)) &&
  (Bool.eqb (s_first a) (s_first b) && (Nat.eqb (s_q a) (s_q b) && Nat.eqb (s_i a) (s_i b))).
Lemma st_eqb_sound a b : st_eqb a b = true -> a = b.
Proof.
  destruct a as [k f q i], b as [l g r j]; unfold st_eqb; cbn [s_kind s_first s_q s_i].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & e & -> & ->). apply Bool.eqb_prop in e. subst g.
  destruct k, l; try discriminate; reflexivity.
Qed.

Section Structures.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).

(* A source or target of an operation: a sort, or an object over the parameters *)
Inductive part := p_sort (k : nat) | p_const.
Definition classify q (E : Ctx K) (t : Tm K) : option part :=
  match t with
  | var j => if sort_at q E j then Some (p_sort j) else if Nat.ltb j q then Some p_const else None
  | _ => if uses_from q t then None else Some p_const
  end.

Definition entry_ok (first : bool) q (E : Ctx K) (A : Ty K) : bool :=
  match A with
  | star => true
  | arr star Sr Tg =>
      match classify q E Sr, classify q E Tg with
      | Some cs, Some _ => if first then true else match cs with p_sort _ => true | p_const => false end
      | _, _ => false
      end
  | _ => false
  end.
Definition signature (first : bool) q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => entry_ok first q E A | None => false end)
                                (seq q (len E - q)).
(* (nat) is for every signature of the fragment *)
Definition any_signature q E := signature true q E.

Definition sort_entry q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
Definition op_entry q (E : Ctx K) d :=
  Nat.leb q d && match lookup E d with Some (arr star _ _) => true | _ => false end.

(* The universal structure, over the parameters *)
Definition sig_ix (E : Ctx K) : Data K := d_ctx E [] d_nil.
Definition at_head k first q i (E : Ctx K) (s : Sub K) : Tm K := former (st (mk_st k first q i)) (sig_ix E) s.
Definition gen_term first q (E : Ctx K) j : Tm K :=
  match lookup E j with
  | Some star => at_head s_form first q j E (ids q)
  | _ => at_head s_gen first q j E (ids q)
  end.
Definition gen_sub first q (E : Ctx K) : Sub K :=
  fold_left (fun s j => sub_extend s (gen_term first q E j)) (seq q (len E - q)) (ids q).

(* The cell of a morphism at an operation f : Sr → Tg (source side) and g (target side):
     f ; T(h)  ≡  S(h) ; g
   src and tgt read the signature at the two structures, and hmap k is the map at the sort k. *)
Definition pre (Sa Sb : Tm K) (hS : option (Tm K)) (Tb g : Tm K) : Tm K :=
  match hS with Some h => comp Sa Sb h Tb g | None => g end.
Definition post (Sa Ta f Tb : Tm K) (hT : option (Tm K)) : Tm K :=
  match hT with Some h => comp Sa Ta f Tb h | None => f end.
Definition hat q E (hmap : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with Some (p_sort k) => Some (hmap k) | _ => None end.
Definition mcell q E (Sr Tg : Tm K) (src tgt : Sub K) (hmap : nat -> Tm K) (f g : Tm K) : Ty K :=
  let Sa := subst_tm Sr src in let Ta := subst_tm Tg src in
  let Sb := subst_tm Sr tgt in let Tb := subst_tm Tg tgt in
  eqv (arr star Sa Tb) (post Sa Ta f Tb (hat q E hmap Tg)) (pre Sa Sb (hat q E hmap Sr) Tb g).

(* The context of (nat): the parameters, a structure σ, a structure τ, and a
   morphism h : σ → τ. With n := len E and m := n − q, σ's entry j is at level
   j, τ's at n + (j − q), and h's at n + m + (j − q). *)
Definition tau_sub q (E : Ctx K) : Sub K := extend_sub (ids q) (len E) (len E - q).
Definition h_at q (E : Ctx K) j : Tm K := var (len E + (len E - q) + (j - q)).
Definition mor_entry q (E : Ctx K) j : Ty K :=
  match lookup E j with
  | Some (arr star Sr Tg) => mcell q E Sr Tg (ids (len E)) (tau_sub q E) (h_at q E) (var j) (var (len E + (j - q)))
  | _ => arr star (var j) (var (len E + (j - q)))
  end.
Definition nat_ctx q (E : Ctx K) : Ctx K :=
  fold_left (fun G j => extend G (mor_entry q E j)) (seq q (len E - q)) (instantiate E q (ids q) E).

(* The identity morphism at the structure in E's own entries: τ := σ, h_k := 1, and at an
   operation the coherence cell f ; 1 ≡ 1 ; f (or its halves at a constant end) *)
Definition obs2 (x y : nat) : Ty K := arr star (var x) (var y).
Definition one (a : Tm K) : Tm K := unit_ star a.
Definition xyf : Ctx K := extend (extend (extend empty star) star) (obs2 0 1).
Definition cohs_at (A : Ty K) (a b f : Tm K) : Tm K :=
  coh_ cell xyf A (sub_extend (sub_extend (sub_extend sub_empty a) b) f).
Definition id_cell (Sa Ta f : Tm K) (sS sT : bool) : Tm K :=
  match sS, sT with
  | true, true => cohs_at (eqv (obs2 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1)))
                                          (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2))) Sa Ta f
  | false, true => cohs_at (eqv (obs2 0 1) (comp (var 0) (var 1) (var 2) (var 1) (one (var 1))) (var 2)) Sa Ta f
  | true, false => cohs_at (eqv (obs2 0 1) (var 2) (comp (var 0) (var 0) (one (var 0)) (var 1) (var 2))) Sa Ta f
  | false, false => refl_ cell (arr star Sa Ta) f
  end.
Definition is_sort q E t := match classify q E t with Some (p_sort _) => true | _ => false end.
Definition id_entry q (E : Ctx K) j : Tm K :=
  match lookup E j with
  | Some (arr star Sr Tg) => id_cell Sr Tg (var j) (is_sort q E Sr) (is_sort q E Tg)
  | _ => one (var j)
  end.
Definition id_args q (E : Ctx K) : Sub K :=
  fold_left (fun s j => sub_extend s (id_entry q E j)) (seq q (len E - q))
    (fold_left (fun s j => sub_extend s (var j)) (seq q (len E - q)) (ids (len E))).

Definition nat_ix (E : Ctx K) Sr Tg c : Data K := d_ctx E [] (d_tm Sr (d_tm Tg (d_tm c d_nil))).

Definition mk_row ps ar res : row K := {| premises := ps; arity := ar; result := res |}.

Definition st_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match s_kind b, ix with
  | s_form, d_ctx E [] d_nil =>
      if signature first q E && sort_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
  | s_gen, d_ctx E [] d_nil =>
      match lookup E i with
      | Some A => if signature first q E && op_entry q E i then
                    Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A (gen_sub first q E))) else None
      | None => None
      end
  | s_lift, d_ctx E [] d_nil =>
      let U := at_head s_form first q i E (ids q) in
      if signature first q E && sort_entry q E i then
        Some (mk_row [is_ctx E] E (if first then arr star U (var i) else arr star (var i) U)) else None
  | s_lift_cell, d_ctx E [] d_nil =>
      match lookup E i with
      | Some (arr star Sr Tg) =>
          let lift k := at_head s_lift first q k E (ids (len E)) in
          let gs := gen_sub first q E in
          if signature first q E && op_entry q E i then
            Some (mk_row [is_ctx E] E
                    (if first then mcell q E Sr Tg gs (ids (len E)) lift (subst_tm (var i) gs) (var i)
                     else mcell q E Sr Tg (ids (len E)) gs lift (var i) (subst_tm (var i) gs)))
          else None
      | _ => None
      end
  | s_unit, d_ctx E [] d_nil =>
      let U := at_head s_form first q i E (ids q) in
      if signature first q E && sort_entry q E i then
        Some (mk_row [is_ctx E] (Brep.take q E)
                (eqv (arr star U U) (at_head s_lift first q i E (gen_sub first q E)) (one U)))
      else None
  | s_nat, d_ctx E [] (d_tm Sr (d_tm Tg (d_tm c d_nil))) =>
      match classify q E Sr, classify q E Tg with
      | Some _, Some _ =>
          if any_signature q E && Nat.eqb i 0 then
            Some (mk_row [is_ctx E; is_tm E c (arr star Sr Tg)] (nat_ctx q E)
                    (mcell q E Sr Tg (ids (len E)) (tau_sub q E) (h_at q E) c (subst_tm c (tau_sub q E))))
          else None
      | _, _ => None
      end
  | s_nat_beta, d_ctx E [] (d_tm Sr (d_tm Tg (d_tm c d_nil))) =>
      match classify q E Sr, classify q E Tg with
      | Some _, Some _ =>
          let N := former (st (mk_st s_nat first q 0)) ix (id_args q E) in
          if any_signature q E && Nat.eqb i 0 then
            Some (mk_row [is_ctx E; is_tm E N (mcell q E Sr Tg (ids (len E)) (ids (len E)) (fun k => one (var k)) c c)] E
                    (eqv (mcell q E Sr Tg (ids (len E)) (ids (len E)) (fun k => one (var k)) c c) N
                         (id_cell Sr Tg c (is_sort q E Sr) (is_sort q E Tg))))
          else None
      | _, _ => None
      end
  | _, _ => None
  end.
End Structures.
