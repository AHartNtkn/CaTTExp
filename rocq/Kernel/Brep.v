From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Kernel.Rules DesArity DesHeads GrayMarks.
Import ListNotations.

(* BREP at Φ = X_i (spec 06 and 09 §9.3, kernel-summary §6), as closed heads
   (notes/rocq-kernel-design.md §3). A declaration is a closed context E whose
   first q entries are parameters and whose other entries are a positive
   context Δ. Every count a rule needs is stored in the name. *)

Inductive brep_kind :=
| b_all        (* ∀_E at the sort in entry i, over E's parameters *)
| b_leg        (* π : ∀_E → X_i at a model of E *)
| b_lam        (* Λc : W → ∀_E[υ] over P, for a body c over P, Δ[υ] *)
| b_beta       (* β : Λc ; π ⇒ c, at the generic model *)
| b_op         (* the generic model's operation at entry i, Λ of its own body *)
| b_op_beta    (* its β *)
| b_lam_cell   (* Λα : f ⇒ g for α : f ; π ⇒ g ; π *)
| b_beta_cell  (* the comparison Λα ▹ π ⇛ α, inv *)
| b_lam_hi     (* Λ on cells at every level L ≥ 1: Λα : s_L ⇒ t_L for a body
                  α : s_L ▹ π ⇒ t_L ▹ π, with the boundary s_1, t_1, …, s_L, t_L *)
| b_beta_hi    (* its comparison Λα ▹ π ⇛ α, inv *)
| b_op_fix     (* the generic model's operation at an entry d : X_j → T into a
                  fixed object T (a parameter), such as a structure map *)
| b_op_fix_beta. (* its β : d_∀ ≅ π_j ; d, inv *)

Record brep_name := mk_brep { b_kind : brep_kind; b_p : nat; b_q : nat; b_i : nat }.

Definition kind_number k :=
  match k with
  | b_all => 0 | b_leg => 1 | b_lam => 2 | b_beta => 3 | b_op => 4 | b_op_beta => 5
  | b_lam_cell => 6 | b_beta_cell => 7 | b_lam_hi => 8 | b_beta_hi => 9
  | b_op_fix => 10 | b_op_fix_beta => 11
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
Context {K : Type} (brep : brep_name -> K) (eqk : K -> K -> bool).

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
Definition model (P : Ctx K) q (v : Sub K) (E : Ctx K) := extend_sub v (len P) (len E - q).
Definition shift_marks p q (ms : marks) : marks :=
  map (fun '(i, m) => (p + (i - q), m)) (filter (fun '(i, _) => Nat.leb q i) ms).
Definition below q (ms : marks) : marks := filter (fun '(i, _) => Nat.ltb i q) ms.
Fixpoint take n (G : Ctx K) : Ctx K :=
  match G with empty => empty | extend G' _ => if Nat.leb (len G) n then G else take n G' end.

(* Composites that the result types need. Their contexts are pasting
   contexts with variables only. *)
Definition obs (x y : nat) : Ty K := arr star (var x) (var y).
Definition comp a b f c g : Tm K := composition 0 sub_empty a b f c g.
Definition whisker_ctx : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend empty star) star)
    (obs 0 1)) (obs 0 1)) (arr (obs 0 1) (var 2) (var 3))) star) (obs 1 5).
Definition subs (ts : list (Tm K)) := fold_left (@sub_extend K) ts sub_empty.
Definition whisker a b f g al c h : Tm K :=
  coh whisker_ctx (arr (obs 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 6))
                                 (comp (var 0) (var 1) (var 3) (var 5) (var 6)))
    (subs [a; b; f; g; al; c; h]).
(* Left whiskering h ◃ α : h ; f ⇒ h ; g, a coherence *)
Definition lwhisker_ctx : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend empty star) star)
    (obs 0 1)) star) (obs 1 3)) (obs 1 3)) (arr (obs 1 3) (var 4) (var 5)).
Definition lwhisker a b h c f g al : Tm K :=
  coh lwhisker_ctx (arr (obs 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4))
                                  (comp (var 0) (var 1) (var 2) (var 3) (var 5)))
    (subs [a; b; h; c; f; g; al]).

(* Right whiskering of an n-cell by a 1-cell h, for n ≥ 1, as a coherence
   over wctx n: disk n (objects a, b and the cells s_m, t_m, x), then c and
   h : b → c. At n = 1 it is comp, at n = 2 it is whisker. *)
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

(* Substitutions as lists of terms *)
Fixpoint sub_app (s t : Sub K) : Sub K :=
  match t with sub_empty => s | sub_extend t' u => sub_extend (sub_app s t') u end.
Fixpoint sub_firstn n (s : Sub K) : Sub K :=
  match s with
  | sub_empty => sub_empty
  | sub_extend s' _ => if Nat.leb (sub_len K s) n then s else sub_firstn n s'
  end.

(* The type of level-m cells between maps W → U with boundary s_1, t_1, … *)
Fixpoint cell_ty (W U : Tm K) (bnds : Sub K) m : Ty K :=
  match m with
  | 0 => arr star W U
  | S m' => arr (cell_ty W U bnds m') (sub_lookup K bnds (m' + m')) (sub_lookup K bnds (S (m' + m')))
  end.
Fixpoint cell_premises P ns W U bnds m : list (premise K) :=
  match m with
  | 0 => []
  | S m' => cell_premises P ns W U bnds m' ++
             [has_tm P ns (sub_lookup K bnds (m' + m')) (cell_ty W U bnds m') [];
              has_tm P ns (sub_lookup K bnds (S (m' + m'))) (cell_ty W U bnds m') []]
  end.
(* y ▹ h for an L-cell y with boundary bnds, between maps W → U, h : U → X *)
Definition whisk L W U bnds y X h : Tm K :=
  coh (wctx L) (wty L) (sub_app (sub_app (subs [W; U]) (sub_firstn (L + L - 2) bnds)) (subs [y; X; h])).
Definition whisk_ty L W U bnds y X h : Ty K :=
  subst_ty (wty L) (sub_app (sub_app (subs [W; U]) (sub_firstn (L + L - 2) bnds)) (subs [y; X; h])).

Definition forall_at E ms q i s : Tm K := former (brep (mk_brep b_all 0 q i)) (d_ctx E ms d_nil) s.
Definition leg_at E ms q i s : Tm K := former (brep (mk_brep b_leg 0 q i)) (d_ctx E ms d_nil) s.

(* Positivity, for the fragment of spec 09 §9.3 covered here. Entries after
   the q parameters are:
   - sorts (SORT). A sort X : ⋆ at level j is based over B when the next
     entry is its structure map p : X → B with B a parameter; otherwise it is
     unbased (B = ⊤). The base model sends X to B and p to 1_B. (Fixed objects
     in base positions are parameters; any object over Γ is one by
     instantiating the parameters, so this loses nothing, and it keeps the
     tests stable under unfolding.)
   - operations (OP) d : S → T, with S a sort or free of the sorts and T a
     sort or a parameter. T at the base model, T[t], is ⊤ at an unbased
     sort, B at a sort over B, and T itself when T is a parameter. Unless T[t] is ⊤
     the next entry is d's companion d° : d ; T(!) ≅ s, marked inv, where
     T(!) is p_k at a sort over B and the identity (left out) at a fixed T,
     and s := S(!) ; d♭ for a base part d♭ : S[t] → T[t] free of the sorts,
     read off d°'s type (s := d♭ when S is fixed). An unbased source into a
     target with T[t] ≠ ⊤ is not covered (it needs ⊤).
   - cells (CELL) r : u ⇒ v between parallel cells S → T, with S as for
     operations and T an unbased sort; or 2-cells r : a ⇒ b between two
     operations a, b : S → T, S free of the sorts or a based sort and T[t] ≠ ⊤
     (a based sort or a parameter). Then the next entry is r's companion r°,
     marked inv, a 3-cell (r ▹ T(!)) ∗ b° ≅ a° ∗ (S(!) ◃ β♭) for a base part
     β♭ : a♭ ⇒ b♭ (a cell of S[t] → T[t]) free of the sorts, read off r°'s
     type (S(!) ◃ β♭ := β♭ when S is fixed). That is spec §9.3's r° : r ▹ T(!) ≅ β with
     β := a° ∗ (S(!) ◃ β♭) ∗ b°⁻¹, written as a square so that no inverse is needed;
     a° and b° are inv, so the two give equivalent categories of models.
     β♭ is a term over the parameters only (the spec allows β over earlier
     entries); its type is checked by the context premise, not here.
   Marks (the §9.3 mark table, "its base part must carry the same mark"):
   inv on a cell into an unbased sort (its base part is a cell of ⊤) and on a
   companion (its base part is a unit cell, inv); inv on an operation whose
   source is a sort, when T[t] = ⊤ and S is unbased (base part ⊤ → ⊤), or when
   S is based and T[t] ≠ ⊤, with the premise that d♭ is inv (base_premises);
   inv on a 2-cell into T with T[t] ≠ ⊤, with the premise that β♭ is inv.
   Not covered yet: sources built by the acc clauses, ps and grpd marks, cells
   of higher level into based sorts or fixed objects, and the generic model's
   operation at an entry into a fixed object from a source that is not a sort. *)
Fixpoint uses_from q (t : Tm K) : bool :=
  match t with
  | var i => Nat.leb q i
  | coh _ _ s | former _ _ s => sub_uses q s
  | cst _ => false
  end
with sub_uses q s := match s with sub_empty => false | sub_extend s t => sub_uses q s || uses_from q t end.
Fixpoint ty_uses q (A : Ty K) : bool :=
  match A with star => false | arr B t u => ty_uses q B || (uses_from q t || uses_from q u) end.

Definition sort_at q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
Definition sort_var q (E : Ctx K) (t : Tm K) := match t with var i => sort_at q E i | _ => false end.

(* The base of the sort at level j, when it is based *)
Definition sort_base q (E : Ctx K) j : option (Tm K) :=
  if sort_at q E j then
    match lookup E (S j) with
    | Some (arr star (var j') (var b)) => if Nat.eqb j' j && Nat.ltb b q then Some (var b) else None
    | _ => None
    end
  else None.
(* Entry e is the structure map of the sort before it *)
Definition is_struct q (E : Ctx K) e :=
  match e with 0 => false | S j => match sort_base q E j with Some _ => true | None => false end end.

(* An object S or T of an entry at the base model: Some None for ⊤ (an
   unbased sort), Some (Some B) for B, None when not covered *)
Definition at_base q (E : Ctx K) (T : Tm K) : option (option (Tm K)) :=
  match T with
  | var k => if sort_at q E k then Some (sort_base q E k)
             else if Nat.ltb k q then Some (Some T) else None
  | _ => None
  end.
Definition source_ok q (E : Ctx K) src := sort_var q E src || negb (uses_from q src).
Definition unbased q (E : Ctx K) (T : Tm K) :=
  match at_base q E T with Some None => true | _ => false end.
(* T(!) at the base, composed after f : S → T *)
Definition after_base q (E : Ctx K) (Sx T B f : Tm K) : Tm K :=
  match T with
  | var k => if sort_at q E k then comp Sx T f B (var (S k)) else f
  | _ => f
  end.
(* s := S(!) ; d♭ *)
Definition before_base q (E : Ctx K) (Sx B db : Tm K) : Tm K :=
  match Sx with
  | var j => match sort_base q E j with Some Bj => comp Sx Bj (var (S j)) B db | None => db end
  | _ => db
  end.
(* S(!) ◃ β♭ : S(!) ; a♭ ⇒ S(!) ; b♭, for β♭ : a♭ ⇒ b♭ *)
Definition before_cell q (E : Ctx K) (Sx B ab bb beta : Tm K) : Tm K :=
  match Sx with
  | var j => match sort_base q E j with Some Bj => lwhisker Sx Bj (var (S j)) B ab bb beta | None => beta end
  | _ => beta
  end.
(* S[t]: the base of S, or S itself when it is free of the sorts *)
Definition src_base q (E : Ctx K) (Sx : Tm K) : Tm K :=
  match Sx with
  | var j => match sort_base q E j with Some Bj => Bj | None => Sx end
  | _ => Sx
  end.
(* The base part d♭ read off a companion's target s *)
Definition base_part q (E : Ctx K) (Sx s : Tm K) : Tm K :=
  match Sx, s with
  | var j, coh _ _ (sub_extend _ db) => match sort_base q E j with Some _ => db | None => s end
  | _, _ => s
  end.
Definition companion_ty q (E : Ctx K) e (Sx T B db : Tm K) : Ty K :=
  arr (arr star Sx B) (after_base q E Sx T B (var e)) (before_base q E Sx B db).


Definition marked_inv (ms : marks) d := existsb (fun '(i, m) => Nat.eqb i d && mark_eqb m inv) ms.

(* The operation at e, its source S, its target T, and T[t] ≠ ⊤, when it
   needs a companion; and d♭ read off the companion at e + 1 *)
Definition op_base q (E : Ctx K) e : option (Tm K * Tm K * Tm K * Tm K) :=
  if negb (Nat.leb q e) || is_struct q E e then None else
  match lookup E e, lookup E (S e) with
  | Some (arr star Sx T), Some (arr (arr star _ _) _ s) =>
      match at_base q E T with
      | Some (Some B) => Some (Sx, T, B, base_part q E Sx s)
      | _ => None
      end
  | _, _ => None
  end.
(* The companion at e + 1 is the one the operation at e needs, marked inv *)
Definition companion_ok q (E : Ctx K) ms e :=
  match op_base q E e, lookup E (S e) with
  | Some (Sx, T, B, db), Some C =>
      negb (uses_from q db) && eqb_ty K eqk C (companion_ty q E e Sx T B db) && marked_inv ms (S e)
  | _, _ => false
  end.
(* A 2-cell r at e between operations a, b : Sx → T, T[t] = B ≠ ⊤, Sx free of
   the sorts or a based sort, with a♭ and b♭; and β♭ read off the companion at
   e + 1 *)
Definition comp2 a b f g al h be : Tm K := composition 1 (subs [a; b]) f g al h be.
Definition last_arg (t : Tm K) : Tm K := match t with coh _ _ (sub_extend _ x) => x | _ => t end.
(* β♭ read off β = S(!) ◃ β♭ *)
Definition base_cell q (E : Ctx K) (Sx t : Tm K) : Tm K :=
  match Sx with
  | var j => match sort_base q E j with Some _ => last_arg t | None => t end
  | _ => t
  end.
Definition cell_base q (E : Ctx K) e : option (Tm K * Tm K * Tm K * nat * nat * Tm K * Tm K * Tm K) :=
  if negb (Nat.leb q e) then None else
  match lookup E e, lookup E (S e) with
  | Some (arr (arr star Sx T) (var ia) (var ib)), Some (arr _ _ s) =>
      if negb (source_ok q E Sx) || unbased q E Sx then None else
      match at_base q E T, op_base q E ia, op_base q E ib with
      | Some (Some B), Some (_, _, _, ab), Some (_, _, _, bb) => Some (Sx, T, B, ia, ib, ab, bb, base_cell q E Sx (last_arg s))
      | _, _, _ => None
      end
  | _, _ => None
  end.
(* r ▹ T(!) *)
Definition cell_after q (E : Ctx K) (Sx T B : Tm K) ia ib e : Tm K :=
  match T with
  | var k => if sort_at q E k then whisker Sx T (var ia) (var ib) (var e) B (var (S k)) else var e
  | _ => var e
  end.
Definition cell_companion_ty q (E : Ctx K) e (Sx T B : Tm K) ia ib (ab bb beta : Tm K) : Ty K :=
  let fa := after_base q E Sx T B (var ia) in
  let fb := after_base q E Sx T B (var ib) in
  let ab' := before_base q E Sx B ab in
  let bb' := before_base q E Sx B bb in
  arr (arr (arr star Sx B) fa bb')
      (comp2 Sx B fa fb (cell_after q E Sx T B ia ib e) bb' (var (S ib)))
      (comp2 Sx B fa ab' (var (S ia)) bb' (before_cell q E Sx B ab bb beta)).
Definition cell_companion_ok q (E : Ctx K) ms e :=
  match cell_base q E e, lookup E (S e) with
  | Some (Sx, T, B, ia, ib, ab, bb, beta), Some C =>
      negb (uses_from q beta) && eqb_ty K eqk C (cell_companion_ty q E e Sx T B ia ib ab bb beta)
      && marked_inv ms (S e) && companion_ok q E ms ia && companion_ok q E ms ib
  | _, _ => false
  end.
Definition is_companion q (E : Ctx K) ms e :=
  match e with 0 => false | S d => companion_ok q E ms d || cell_companion_ok q E ms d end.

(* The 1-cell under a cell type: its source and target objects *)
Fixpoint bottom (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | star => None
  | arr star s t => Some (s, t)
  | arr B _ _ => bottom B
  end.
Definition op_ok q (E : Ctx K) src tgt := source_ok q E src && sort_var q E tgt.
Definition entry_ok q (E : Ctx K) ms e (A : Ty K) :=
  if is_struct q E e || is_companion q E ms e then true else
  match A with
  | star => true
  | arr star src tgt =>
      source_ok q E src &&
      match at_base q E tgt with
      | Some None => true
      | Some (Some _) => match at_base q E src with Some None => false | _ => companion_ok q E ms e end
      | None => false
      end
  | arr (arr star src tgt) _ _ =>
      match at_base q E tgt with
      | Some None => source_ok q E src
      | Some (Some _) => cell_companion_ok q E ms e
      | None => false
      end
  | arr _ _ _ => match bottom A with Some (src, tgt) => source_ok q E src && unbased q E tgt | None => false end
  end.
Fixpoint entries_ok q (E0 : Ctx K) ms (E : Ctx K) : bool :=
  match E with
  | empty => true
  | extend E' A => if Nat.leb (len E) q then true else entries_ok q E0 ms E' && entry_ok q E0 ms (len E') A
  end.
Definition mark_ok q (E : Ctx K) i m :=
  match m, lookup E i with
  | inv, Some (arr star src tgt) =>
      negb (is_struct q E i) && sort_var q E src &&
      match at_base q E src, at_base q E tgt with
      | Some None, Some None => true
      | Some (Some _), Some (Some _) => true
      | _, _ => false
      end
  | inv, Some (arr (arr _ _ _) _ _) => true
  | _, _ => false
  end.
Definition marks_ok q (E : Ctx K) (ms : marks) :=
  forallb (fun '(i, m) => if Nat.ltb i q then true else mark_ok q E i m) ms.
Definition positive q (E : Ctx K) ms := Nat.leb q (len E) && entries_ok q E ms E && marks_ok q E ms.
Definition declaration q i (E : Ctx K) ms := positive q E ms && sort_at q E i.
(* The mark clause's premises: an inv operation with a base part has an inv
   base part d♭ : S[t] → T[t], and an inv 2-cell with a base part an inv
   β♭ : a♭ ⇒ b♭, over the parameters *)
Definition base_premises q (E : Ctx K) (ms : marks) : list (premise K) :=
  flat_map (fun '(i, m) =>
    match m, op_base q E i with
    | inv, Some (Sx, T, B, db) =>
        match at_base q E Sx with
        | Some (Some BS) => [has_tm (take q E) (below q ms) db (arr star BS B) [inv]]
        | _ => []
        end
    | _, _ => []
    end) ms ++
  flat_map (fun '(i, m) =>
    match m, cell_base q E i with
    | inv, Some (Sx, T, B, ia, ib, ab, bb, beta) =>
        [has_tm (take q E) (below q ms) beta (arr (arr star (src_base q E Sx) B) ab bb) [inv]]
    | _, _ => []
    end) ms.

(* The generic model's operation at entry d : S → X_k: its source and body. *)
Definition target_sort q (E : Ctx K) d :=
  match lookup E d with Some (arr star _ (var k)) => sort_at q E k | _ => false end.
Definition op_parts (P : Ctx K) q (v : Sub K) E ms d : option (Tm K * Tm K * nat) :=
  let p := len P in
  if negb (Nat.leb q d && target_sort q E d) then None else
  match lookup E d with
  | Some (arr star (var j) (var k)) =>
      if sort_at q E j then
        Some (forall_at E ms q j v,
              comp (forall_at E ms q j v) (var (p + (j - q))) (leg_at E ms q j (model P q v E))
                   (var (p + (k - q))) (var (p + (d - q))), k)
      else Some (subst_tm K (var j) v, var (p + (d - q)), k)
  | Some (arr star src (var k)) => Some (subst_tm K src v, var (p + (d - q)), k)
  | _ => None
  end.

(* The generic model's operation at entry d : X_j → T, X_j a sort and T a
   parameter: its source ∀_j, its body π_j ; d over the generic model, and T[v]. *)
Definition fix_parts (P : Ctx K) q (v : Sub K) E ms d : option (Tm K * Tm K * Tm K) :=
  let p := len P in
  if negb (Nat.leb q d) then None else
  match lookup E d with
  | Some (arr star (var j) (var t)) =>
      if sort_at q E j && Nat.ltb t q then
        Some (forall_at E ms q j v,
              comp (forall_at E ms q j v) (var (p + (j - q))) (leg_at E ms q j (model P q v E))
                   (sub_lookup K v t) (var (p + (d - q))),
              sub_lookup K v t)
      else None
  | _ => None
  end.

Definition no_verdict := {| jinv := false; jps := false |}.
Definition inv_verdict := {| jinv := true; jps := false |}.

(* Every rule ends with the premise that its result is well formed. That
   premise follows from the others (not proved here); it makes the result
   obligation of Kernel/Presupposition.v hold by construction. *)
Definition plain_rule p arity arity_marks result premises declared lift : rule K :=
  {| parameters := p; premises := premises ++ [has_ty arity arity_marks result];
     arity := arity; arity_marks := arity_marks;
     result := result; declared := declared; is_lift := lift; shape := None |}.

(* The rules. Items of an index are counted from 0 over its terms: in a Λ
   index W is item 0 and the body item 1; in a cell index f, g are items 1, 2
   and the body α item 3. *)
Definition brep_rule (b : brep_name) (ix : Data K) : option (rule K) :=
  let q := b_q b in let i := b_i b in let p := b_p b in
  match b_kind b, ix with
  | b_all, d_ctx E ms d_nil =>
      if declaration q i E ms then
        Some (plain_rule q (take q E) (below q ms) star (has_ctx E ms :: base_premises q E ms) no_verdict false)
      else None
  | b_leg, d_ctx E ms d_nil =>
      if declaration q i E ms then
        Some (plain_rule q E ms (arr star (forall_at E ms q i (id_sub_n K q)) (var i))
                [has_ctx E ms] no_verdict false)
      else None
  | b_lam, d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm c d_nil)))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      if declaration q i E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
        Some (plain_rule p P ns (arr star W (forall_at E ms q i v))
                [has_ctx P ns; has_tm P ns (forall_at E ms q i v) star []; has_item P ns 0 star [] false;
                 has_item D ds 1 (arr star W (var (p + (i - q)))) [] false]
                no_verdict false)
      else None
  | b_beta, d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm c d_nil)))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let L := former (brep (mk_brep b_lam p q i)) ix (id_sub_n K p) in
      if declaration q i E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
        Some (plain_rule p D ds
                (arr (arr star W X) (comp W U L X (leg_at E ms q i (model P q v E))) c)
                [has_ctx P ns; has_tm P ns L (arr star W U) []] inv_verdict false)
      else None
  | b_op, d_ctx P ns (d_ctx E ms (d_sub v d_nil)) =>
      match op_parts P q v E ms i with
      | Some (W, c, k) =>
          if positive q E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
            Some (plain_rule p P ns (arr star W (forall_at E ms q k v))
                    [has_ctx P ns; has_tm P ns (forall_at E ms q k v) star []; has_tm P ns W star []]
                    (if marked_inv ms i then inv_verdict else no_verdict) false)
          else None
      | None => None
      end
  | b_op_beta, d_ctx P ns (d_ctx E ms (d_sub v d_nil)) =>
      match op_parts P q v E ms i with
      | Some (W, c, k) =>
          let D := instantiate P q v E in
          let ds := ns ++ shift_marks p q ms in
          let L := former (brep (mk_brep b_op p q i)) ix (id_sub_n K p) in
          let U := forall_at E ms q k v in
          let X := var (p + (k - q)) in
          if positive q E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
            Some (plain_rule p D ds
                    (arr (arr star W X) (comp W U L X (leg_at E ms q k (model P q v E))) c)
                    [has_ctx P ns; has_tm P ns L (arr star W U) []] inv_verdict false)
          else None
      | None => None
      end
  | b_op_fix, d_ctx P ns (d_ctx E ms (d_sub v d_nil)) =>
      match fix_parts P q v E ms i with
      | Some (W, c, T) =>
          if positive q E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
            Some (plain_rule p P ns (arr star W T)
                    [has_ctx P ns; has_tm P ns W star []; has_tm P ns T star []]
                    (if marked_inv ms i then inv_verdict else no_verdict) false)
          else None
      | None => None
      end
  | b_op_fix_beta, d_ctx P ns (d_ctx E ms (d_sub v d_nil)) =>
      match fix_parts P q v E ms i with
      | Some (W, c, T) =>
          let D := instantiate P q v E in
          let ds := ns ++ shift_marks p q ms in
          let L := former (brep (mk_brep b_op_fix p q i)) ix (id_sub_n K p) in
          if positive q E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
            Some (plain_rule p D ds (arr (arr star W T) L c)
                    [has_ctx P ns; has_tm P ns L (arr star W T) []] inv_verdict false)
          else None
      | None => None
      end
  | b_lam_cell, d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm f (d_tm g (d_tm al d_nil)))))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let P1 := leg_at E ms q i (model P q v E) in
      if declaration q i E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
        Some (plain_rule p P ns (arr (arr star W U) f g)
                [has_ctx P ns; has_tm P ns U star []; has_item P ns 0 star [] false;
                 has_item P ns 1 (arr star W U) [] false; has_item P ns 2 (arr star W U) [] false;
                 has_item D ds 3 (arr (arr star W X) (comp W U f X P1) (comp W U g X P1)) [] true]
                no_verdict true)
      else None
  | b_beta_cell, d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_tm f (d_tm g (d_tm al d_nil)))))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let P1 := leg_at E ms q i (model P q v E) in
      let L := former (brep (mk_brep b_lam_cell p q i)) ix (id_sub_n K p) in
      if declaration q i E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q then
        Some (plain_rule p D ds
                (arr (arr (arr star W X) (comp W U f X P1) (comp W U g X P1)) (whisker W U f g L X P1) al)
                [has_ctx P ns; has_tm P ns L (arr (arr star W U) f g) []] inv_verdict false)
      else None
  | b_lam_hi, d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_sub bnds (d_tm al d_nil))))) =>
      let L := Nat.div2 (sub_len K bnds) in
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let P1 := leg_at E ms q i (model P q v E) in
      let sL := sub_lookup K bnds (L + L - 2) in
      let tL := sub_lookup K bnds (L + L - 1) in
      if declaration q i E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q &&
         Nat.eqb (sub_len K bnds) (L + L) && Nat.ltb 0 L then
        Some (plain_rule p P ns (cell_ty W U bnds L)
                ([has_ctx P ns; has_tm P ns U star []; has_item P ns 0 star [] false] ++
                 cell_premises P ns W U bnds L ++
                 [has_item D ds 1 (arr (whisk_ty L W U bnds sL X P1) (whisk L W U bnds sL X P1)
                                       (whisk L W U bnds tL X P1)) [] true])
                no_verdict true)
      else None
  | b_beta_hi, d_ctx P ns (d_ctx E ms (d_sub v (d_tm W (d_sub bnds (d_tm al d_nil))))) =>
      let L := Nat.div2 (sub_len K bnds) in
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let P1 := leg_at E ms q i (model P q v E) in
      let sL := sub_lookup K bnds (L + L - 2) in
      let tL := sub_lookup K bnds (L + L - 1) in
      let Lt := former (brep (mk_brep b_lam_hi p q i)) ix (id_sub_n K p) in
      if declaration q i E ms && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q &&
         Nat.eqb (sub_len K bnds) (L + L) && Nat.ltb 0 L then
        Some (plain_rule p D ds
                (arr (arr (whisk_ty L W U bnds sL X P1) (whisk L W U bnds sL X P1) (whisk L W U bnds tL X P1))
                     (whisk (S L) W U bnds Lt X P1) al)
                [has_ctx P ns; has_tm P ns Lt (cell_ty W U bnds L) []] inv_verdict false)
      else None
  | _, _ => None
  end.

End Brep.
