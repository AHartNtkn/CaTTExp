(* BREP at Φ = X_i (spec 06 and 09 §9.3) as rows of a table, in the kernel
   without marks. This is the port of Kernel/Brep.v at signatures without
   labels: the names and the index computations are the same, and nothing here
   uses ≡. The kernel's ≡ is now the coherence rule of Core/Contract.v, with
   |c| as arrow_of (Core/Contract.v); refl, ind and path are no longer
   primitive rules (ind is derived in Core/ContractInduction.v).

   A signature is an index context `d_ctx E []`, whose first q entries are
   parameters, any context, and whose other entries are a positive context Δ:
   sorts X : ⋆, operations S → X into a sort, with S a sort or free of the
   sorts, and cells of any level whose underlying 1-cell type is S → X with
   S and X as for operations (their boundaries are any terms of that type).
   No entry of Δ has a ≡ type. Not here, as they need labels or ≡: based
   sorts and their companions, operations and cells into a parameter or a
   based sort with their companions r°, the label inv and everything that
   reads it (the premise that a base part d♭ or β♭ is invertible, the
   invertibility of the generic model's operation at a labelled entry, and
   of Λα when α is), and the witness rows that say that β and the other
   comparison cells are invertible. These are left to the shared signatures,
   structures and morphisms of first and last structures
   (notes/ad-hoc-primitives.md §2.3), which take entries of type ≡ and
   replace the positivity and op_parts below.

   Substitution is admissible for every table (Core/Subst.v), so nothing here
   needs the stability proofs of Kernel/BrepNatural.v. The rows do not see
   definitions (Core/BrepNatural.v). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing.
Import ListNotations.

Inductive brep_kind :=
| b_all        (* ∀_E at the sort in entry i, over E's parameters *)
| b_leg        (* π : ∀_E → X_i at the generic model of E *)
| b_lam        (* Λc : W → ∀_E[υ] over P, for a body c over P, Δ[υ] *)
| b_beta       (* β : Λc ; π → c, at the generic model *)
| b_op         (* the generic model's operation at entry i, Λ of its own body *)
| b_op_beta    (* its β *)
| b_lam_cell   (* Λα : f → g for α : f ; π → g ; π *)
| b_beta_cell  (* the comparison Λα ▹ π → α *)
| b_lam_hi     (* Λ on cells at every level L ≥ 1 *)
| b_beta_hi.   (* its comparison *)

Record brep_name := mk_brep { b_kind : brep_kind; b_p : nat; b_q : nat; b_i : nat }.

Definition kind_number k :=
  match k with
  | b_all => 0 | b_leg => 1 | b_lam => 2 | b_beta => 3 | b_op => 4 | b_op_beta => 5
  | b_lam_cell => 6 | b_beta_cell => 7 | b_lam_hi => 8 | b_beta_hi => 9
  end.

Definition brep_eqb a b :=
  Nat.eqb (kind_number (b_kind a)) (kind_number (b_kind b)) &&
  (Nat.eqb (b_p a) (b_p b) && (Nat.eqb (b_q a) (b_q b) && Nat.eqb (b_i a) (b_i b))).
Lemma brep_eqb_sound a b : brep_eqb a b = true -> a = b.
Proof.
  destruct a as [k p q i], b as [l o r j]; unfold brep_eqb; cbn [b_kind b_p b_q b_i].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & -> & -> & ->).
  destruct k, l; try discriminate; reflexivity.
Qed.
Lemma brep_eqb_refl a : brep_eqb a a = true.
Proof. unfold brep_eqb. now rewrite !Nat.eqb_refl. Qed.

Section Brep.
Context {K : Type} (brep : brep_name -> K).

(* Coherences that the result types need, over pasting contexts of variables *)
Fixpoint disk_ty n : Ty K := match n with 0 => star | S m => arr (disk_ty m) (var (m + m)) (var (S (m + m))) end.
Fixpoint disk n : Ctx K := match n with
  | 0 => extend empty star | S m => extend (extend (disk m) (disk_ty m)) (disk_ty (S m)) end.
Definition composition_context n : Ctx K :=
  extend (extend (disk (S n)) (disk_ty n)) (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n)))).
Definition composition n bd f g alpha h beta : Tm K :=
  coh (composition_context n) (arr (disk_ty n) (var (n + n)) (var (3 + (n + n))))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd f) g) alpha) h) beta).

Definition subs (ts : list (Tm K)) := fold_left (@sub_extend K) ts sub_empty.
Definition obs (x y : nat) : Ty K := arr star (var x) (var y).
Definition comp a b f c g : Tm K := composition 0 sub_empty a b f c g.
Definition comp2 a b f g al h be : Tm K := composition 1 (subs [a; b]) f g al h be.
Definition whisker_ctx : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend empty star) star)
    (obs 0 1)) (obs 0 1)) (arr (obs 0 1) (var 2) (var 3))) star) (obs 1 5).
Definition whisker a b f g al c h : Tm K :=
  coh whisker_ctx (arr (obs 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 6))
                                 (comp (var 0) (var 1) (var 3) (var 5) (var 6)))
    (subs [a; b; f; g; al; c; h]).
Definition lwhisker_ctx : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend empty star) star)
    (obs 0 1)) star) (obs 1 3)) (obs 1 3)) (arr (obs 1 3) (var 4) (var 5)).
Definition lwhisker a b h c f g al : Tm K :=
  coh lwhisker_ctx (arr (obs 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4))
                                  (comp (var 0) (var 1) (var 2) (var 3) (var 5)))
    (subs [a; b; h; c; f; g; al]).

(* Right whiskering of an n-cell by a 1-cell h, n ≥ 1, over disk n, c, h : b → c *)
Definition wctx n : Ctx K := extend (extend (disk n) star) (arr star (var 1) (var (S (n + n)))).
Definition lift_sub m (y : Tm K) : Sub K :=
  subs (map var (seq 0 (m + m)) ++ [y; var (3 + (m + m)); var (4 + (m + m))]).
Fixpoint wty n : Ty K :=
  match n with
  | 0 | 1 => obs 0 3
  | S m => arr (subst_ty (wty m) (lift_sub m (var (m + m))))
               (coh (wctx m) (wty m) (lift_sub m (var (m + m))))
               (coh (wctx m) (wty m) (lift_sub m (var (S (m + m)))))
  end.
Fixpoint sub_app (s t : Sub K) : Sub K :=
  match t with sub_empty => s | sub_extend t' u => sub_extend (sub_app s t') u end.
Fixpoint sub_firstn n (s : Sub K) : Sub K :=
  match s with sub_empty => sub_empty | sub_extend s' _ => if Nat.leb (sub_len s) n then s else sub_firstn n s' end.

(* The type of level-m cells between maps W → U with boundary s_1, t_1, … *)
Fixpoint cell_ty (W U : Tm K) (bnds : Sub K) m : Ty K :=
  match m with
  | 0 => arr star W U
  | S m' => arr (cell_ty W U bnds m') (sub_lookup bnds (m' + m')) (sub_lookup bnds (S (m' + m')))
  end.
Fixpoint cell_premises P W U bnds m : list (premise K) :=
  match m with
  | 0 => []
  | S m' => cell_premises P W U bnds m' ++
             [is_tm P (sub_lookup bnds (m' + m')) (cell_ty W U bnds m');
              is_tm P (sub_lookup bnds (S (m' + m'))) (cell_ty W U bnds m')]
  end.
Definition whisk L W U bnds y X h : Tm K :=
  coh (wctx L) (wty L) (sub_app (sub_app (subs [W; U]) (sub_firstn (L + L - 2) bnds)) (subs [y; X; h])).
Definition whisk_ty L W U bnds y X h : Ty K :=
  subst_ty (wty L) (sub_app (sub_app (subs [W; U]) (sub_firstn (L + L - 2) bnds)) (subs [y; X; h])).

(* Substitutions and instantiation *)
Fixpoint extend_sub (s : Sub K) n m : Sub K :=
  match m with 0 => s | S m => sub_extend (extend_sub s n m) (var (n + m)) end.
(* P followed by the entries of E after its first q, instantiated along v : P → E|q *)
Fixpoint instantiate (P : Ctx K) q (v : Sub K) (E : Ctx K) : Ctx K :=
  match E with
  | empty => P
  | extend E' A =>
      if Nat.leb (len (extend E' A)) q then P
      else extend (instantiate P q v E') (subst_ty A (extend_sub v (len P) (len E' - q)))
  end.
Fixpoint take n (G : Ctx K) : Ctx K :=
  match G with empty => empty | extend G' _ => if Nat.leb (len G) n then G else take n G' end.

(* The generic model of E, and a model of E over P along v *)
Definition model (P : Ctx K) q (v : Sub K) (E : Ctx K) := extend_sub v (len P) (len E - q).

Definition forall_at E q i s : Tm K := former (brep (mk_brep b_all 0 q i)) (d_ctx E [] d_nil) s.
Definition leg_at E q i s : Tm K := former (brep (mk_brep b_leg 0 q i)) (d_ctx E [] d_nil) s.

(* Positivity. An entry of Δ is a sort X : ⋆, an operation S → X with X a
   sort and S a sort or free of the sorts, or a cell of any level whose
   underlying 1-cell type is such an S → X. *)
Fixpoint uses_from q (t : Tm K) : bool :=
  match t with
  | var i => Nat.leb q i
  | coh _ _ s | former _ _ s => sub_uses q s
  end
with sub_uses q s := match s with sub_empty => false | sub_extend s t => sub_uses q s || uses_from q t end.
Definition sort_at q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
Definition sort_var q (E : Ctx K) (t : Tm K) := match t with var i => sort_at q E i | _ => false end.
Definition source_ok q (E : Ctx K) src := sort_var q E src || negb (uses_from q src).
Fixpoint bottom (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | arr star s t => Some (s, t)
  | arr B _ _ => bottom B
  | _ => None
  end.
Definition entry_ok q (E : Ctx K) (A : Ty K) :=
  match A with
  | star => true
  | arr _ _ _ => match bottom A with Some (src, tgt) => source_ok q E src && sort_var q E tgt | None => false end
  | _ => false
  end.
Fixpoint entries_ok q (E0 : Ctx K) (E : Ctx K) : bool :=
  match E with
  | empty => true
  | extend E' A => if Nat.leb (len E) q then true else entries_ok q E0 E' && entry_ok q E0 A
  end.
Definition positive q (E : Ctx K) := Nat.leb q (len E) && entries_ok q E E.
Definition declaration q i (E : Ctx K) := positive q E && sort_at q E i.

(* The generic model's operation at entry d : S → X_k: its source, its body and k *)
Definition op_parts (P : Ctx K) q (v : Sub K) E d : option (Tm K * Tm K * nat) :=
  let p := len P in
  if negb (Nat.leb q d) then None else
  match lookup E d with
  | Some (arr star src (var k)) =>
      if negb (sort_at q E k) then None else
      match src with
      | var j =>
          if sort_at q E j then
            Some (forall_at E q j v,
                  comp (forall_at E q j v) (var (p + (j - q))) (leg_at E q j (model P q v E))
                       (var (p + (k - q))) (var (p + (d - q))), k)
          else Some (subst_tm src v, var (p + (d - q)), k)
      | _ => Some (subst_tm src v, var (p + (d - q)), k)
      end
  | _ => None
  end.

Definition mk_row ps ar res : row K := {| premises := ps; arity := ar; result := res |}.

(* The rows. Items of an index after v: in a Λ index W and the body c; in a
   cell index W, f, g and the body α. *)
Definition brep_rows (b : brep_name) (ix : Data K) : option (row K) :=
  let q := b_q b in let i := b_i b in let p := b_p b in
  match b_kind b, ix with
  | b_all, d_ctx E [] d_nil =>
      if declaration q i E then Some (mk_row [is_ctx E] (take q E) star) else None
  | b_leg, d_ctx E [] d_nil =>
      if declaration q i E then Some (mk_row [is_ctx E] E (arr star (forall_at E q i (ids q)) (var i))) else None
  | b_lam, d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_tm c d_nil)))) =>
      let D := instantiate P q v E in
      let U := forall_at E q i v in
      if declaration q i E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q then
        Some (mk_row [is_ctx P; is_tm P U star; is_tm P W star; is_tm D c (arr star W (var (p + (i - q))))]
                P (arr star W U))
      else None
  | b_beta, d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_tm c d_nil)))) =>
      let D := instantiate P q v E in
      let X := var (p + (i - q)) in
      let U := forall_at E q i v in
      let L := former (brep (mk_brep b_lam p q i)) ix (ids p) in
      if declaration q i E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q then
        Some (mk_row [is_ctx P; is_tm P L (arr star W U)] D
                (arr (arr star W X) (comp W U L X (leg_at E q i (model P q v E))) c))
      else None
  | b_op, d_ctx P [] (d_ctx E [] (d_sub v d_nil)) =>
      match op_parts P q v E i with
      | Some (W, c, k) =>
          let U := forall_at E q k v in
          if positive q E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q then
            Some (mk_row [is_ctx P; is_tm P U star; is_tm P W star] P (arr star W U))
          else None
      | None => None
      end
  | b_op_beta, d_ctx P [] (d_ctx E [] (d_sub v d_nil)) =>
      match op_parts P q v E i with
      | Some (W, c, k) =>
          let L := former (brep (mk_brep b_op p q i)) ix (ids p) in
          let U := forall_at E q k v in
          let X := var (p + (k - q)) in
          if positive q E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q then
            Some (mk_row [is_ctx P; is_tm P L (arr star W U)] (instantiate P q v E)
                    (arr (arr star W X) (comp W U L X (leg_at E q k (model P q v E))) c))
          else None
      | None => None
      end
  | b_lam_cell, d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_tm f (d_tm g (d_tm al d_nil)))))) =>
      let D := instantiate P q v E in
      let X := var (p + (i - q)) in
      let U := forall_at E q i v in
      let P1 := leg_at E q i (model P q v E) in
      if declaration q i E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q then
        Some (mk_row [is_ctx P; is_tm P U star; is_tm P W star; is_tm P f (arr star W U); is_tm P g (arr star W U);
                      is_tm D al (arr (arr star W X) (comp W U f X P1) (comp W U g X P1))] P (arr (arr star W U) f g))
      else None
  | b_beta_cell, d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_tm f (d_tm g (d_tm al d_nil)))))) =>
      let D := instantiate P q v E in
      let X := var (p + (i - q)) in
      let U := forall_at E q i v in
      let P1 := leg_at E q i (model P q v E) in
      let L := former (brep (mk_brep b_lam_cell p q i)) ix (ids p) in
      if declaration q i E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q then
        Some (mk_row [is_ctx P; is_tm P L (arr (arr star W U) f g)] D
                (arr (arr (arr star W X) (comp W U f X P1) (comp W U g X P1)) (whisker W U f g L X P1) al))
      else None
  | b_lam_hi, d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_sub bnds (d_tm al d_nil))))) =>
      let L := Nat.div2 (sub_len bnds) in
      let D := instantiate P q v E in
      let X := var (p + (i - q)) in
      let U := forall_at E q i v in
      let P1 := leg_at E q i (model P q v E) in
      let sL := sub_lookup bnds (L + L - 2) in
      let tL := sub_lookup bnds (L + L - 1) in
      if declaration q i E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q &&
         Nat.eqb (sub_len bnds) (L + L) && Nat.ltb 0 L then
        Some (mk_row ([is_ctx P; is_tm P U star; is_tm P W star] ++ cell_premises P W U bnds L ++
                      [is_tm D al (arr (whisk_ty L W U bnds sL X P1) (whisk L W U bnds sL X P1) (whisk L W U bnds tL X P1))])
                P (cell_ty W U bnds L))
      else None
  | b_beta_hi, d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_sub bnds (d_tm al d_nil))))) =>
      let L := Nat.div2 (sub_len bnds) in
      let D := instantiate P q v E in
      let X := var (p + (i - q)) in
      let U := forall_at E q i v in
      let P1 := leg_at E q i (model P q v E) in
      let sL := sub_lookup bnds (L + L - 2) in
      let tL := sub_lookup bnds (L + L - 1) in
      let Lt := former (brep (mk_brep b_lam_hi p q i)) ix (ids p) in
      if declaration q i E && Nat.eqb p (len P) && Nat.eqb (sub_len v) q &&
         Nat.eqb (sub_len bnds) (L + L) && Nat.ltb 0 L then
        Some (mk_row [is_ctx P; is_tm P Lt (cell_ty W U bnds L)] D
                (arr (arr (whisk_ty L W U bnds sL X P1) (whisk L W U bnds sL X P1) (whisk L W U bnds tL X P1))
                     (whisk (S L) W U bnds Lt X P1) al))
      else None
  | _, _ => None
  end.
End Brep.
