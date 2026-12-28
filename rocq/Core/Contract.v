(* The coherence rule over contexts with invertible cells, and the operation (eqv)
   (spec chapter 3 §3.2, sheet §4, notes/invertible-cells-by-coherence.md).

   A cell c : u ≡ y of a context Δ, with y a variable that u does not mention, is
   contracted by y := u, c := refl_u. What is left is a context Γ₀ and a
   substitution κ from Γ₀ to Δ. If Γ₀ is a pasting context and CaTT's condition
   accepts A[κ] over it, then coh_{Δ,A} is a term of type A over Δ. For
   A = (t ≡ u) only the coherence case counts.

   In this first form the contraction is computed, and nothing about it is chosen:
   every cell of type ≡ goes, one of the highest dimension first. This order is no
   restriction here. If some order of steps contracts Δ, this one does, with the same Γ₀ and κ
   (`accepts_iff` in Core/ContractComplete.v), and a context Δ has at most one coherence
   of each type A (`contraction_unique` in Core/ContractOrder.v).

   Only the variables written in u are looked at. The types of u's variables may
   mention y as well. κ is a substitution all the same (`kappa_typed` in
   Core/ContractTyped.v).
   What is left is found in the order of Δ. If it is a pasting context in another order,
   Γ₀ lists it in that one ([arranged]). There is at most one such order, and PasteOrder.v
   computes it (Core/ContractArrange.v). The duality D needs that, because it changes the
   order of a pasting context: with it, D sends typed terms to typed terms
   (`kernel_dual_ok` in Core/ContractDuality.v).

   It is a former. The index has Δ and A, and what is computed from them: Γ₀, A[κ], and
   the variables of Δ that are left, in the order of Γ₀. They are stored because a
   term is read by recursion on its index (`read_tm`), and the row compares them
   with the contraction. That κ is a substitution from Γ₀ to Δ is a premise of the row. It
   holds exactly when Γ₀ is a context (`premise_iff` in Core/ContractPremise.v), so
   the rule can be read without it. Substitution, the checkers
   and the certificates hold as for every table.

   The second form takes A up to a pattern: A[κ] = A₀[ρ] for (Θ, A₀) accepted by
   the first. A may then contain any former. Here Δ has a mark on each cell to
   contract, because cells of type ≡ may also stay. The marked cells go in the same
   computed order, and it is no restriction either: if some order contracts them,
   this one does, with the same κ (Core/ContractChosen.v). The comparison cell of the second form, (coh-β), says
   that at κ the term is the pattern's.

   Contraction (con), at a cell of type ≡ (sheet §4, notes/three-simplifications.md §4):

       E = (y : B, c : u ≡ y) or (y : B, c : y ≡ u), u over Γ;   C a type of cells over Γ, E
       p : C[u, refl_u]   ⟹   con_{E,C}(p) : C over Γ, E;        con_{E,C}(p)[u, refl_u] ≡ p.

   The index displays Γ, E and C, and the direction is read off E ([contractible]). p is an
   argument, so the row is over Γ, E, p : C[u, refl_u], and every p over Γ is an instance.
   That u, refl_u is a point of Γ, E is a premise, as κ is one above.
   Nothing is asked of C but that it is a type of cells: it may contain any former, and be in any gap.
   (nat) and (unit) of Core/Structures.v have the same form. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side.
From CaTTExp Require GraySupport PastingCheck PasteOrder.
Import ListNotations.
Local Notation "'do' x <- e ; f" := (match e with Datatypes.Some x => f | Datatypes.None => Datatypes.None end) (at level 200, x name, f at level 200).

(* The two forms of the rule, (eqv), and contraction (con). [co] marks the comparison cell. *)
Inductive coh_name := plain_name | via_name (co : bool) | eqv_name (co : bool) | con_name (co : bool).
Definition coh_name_eqb a b := match a, b with plain_name, plain_name => true | via_name a, via_name b | eqv_name a, eqv_name b | con_name a, con_name b => Bool.eqb a b | _, _ => false end.
Lemma coh_name_eqb_sound a b : coh_name_eqb a b = true -> a = b. Proof. destruct a as [|[]|[]|[]], b as [|[]|[]|[]]; cbn; congruence. Qed.

Abbreviation index_in := PasteOrder.index_in.

Section Contract.
Context {K : Type} (cell : coh_name -> K) (same : K -> K -> bool).
Local Notation eq_ty := (eqb_ty K same).
Local Notation eq_tm := (eqb_tm K same).
Local Notation eq_ctx := (eqb_ctx K same).
Local Notation eq_sub := (eqb_sub K same).

Fixpoint types (G : Ctx K) : list (Ty K) := match G with empty => [] | extend G A => types G ++ [A] end.
Definition context (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition arguments (ts : list (Tm K)) : Sub K := fold_left sub_extend ts sub_empty.
(* The variables of a term; indexes are closed *)
Fixpoint tm_vars (t : Tm K) : list nat := match t with var i => [i] | coh _ _ s | former _ _ s => sub_vars s end
with sub_vars (s : Sub K) : list nat := match s with sub_empty => [] | sub_extend s t => sub_vars s ++ tm_vars t end.
Fixpoint ty_vars (A : Ty K) : list nat := match A with
  | star => [] | arrg B t u _ | eqv B t u => ty_vars B ++ tm_vars t ++ tm_vars u end.
Definition is_in (i : nat) (l : list nat) := existsb (Nat.eqb i) l.

(* y := u among n variables, and y := u, c := r *)
Definition set_var (n y : nat) (u : Tm K) : Sub K := arguments (map (fun i => if Nat.eqb i y then u else var i) (seq 0 n)).
Definition put (n y c : nat) (u r : Tm K) : Sub K := arguments (map (fun i => if Nat.eqb i c then r else if Nat.eqb i y then u else var i) (seq 0 n)).
Definition level (D : Ctx K) x := match lookup D x with Some A => dim A | None => 0 end.
Definition entry (D : Ctx K) x := match lookup D x with Some A => A | None => star end.

(* A coherence, given its index *)
Definition index (D : Ctx K) (A : Ty K) (G0 : Ctx K) (A0 : Ty K) (keep : Sub K) : Data K :=
  d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil)))).
Section Steps.
(* refl_u at the type B, for the cells that are contracted, and the cells to
   contract. While contracting, variables keep their levels in Δ, and a
   substitution s from Δ to its own variables is κ so far. A variable is left
   when s sends it to itself. *)
Context (refl_ : Ty K -> Tm K -> Tm K) (chosen : nat -> bool).
Definition is_left (s : Sub K) x : bool := match sub_lookup s x with var y => Nat.eqb y x | _ => false end.
Definition to_go (D : Ctx K) (s : Sub K) c : bool := chosen c && (is_left s c && match lookup D c with Some (eqv _ _ _) => true | _ => false end).
(* The first of the cells of the highest dimension *)
Fixpoint highest (D : Ctx K) (cs : list nat) : option nat := match cs with [] => None
  | c :: cs => match highest D cs with Some d => if Nat.ltb (level D c) (level D d) then Some d else Some c | None => Some c end end.
Definition next (D : Ctx K) (s : Sub K) : option nat := highest D (filter (to_go D s) (seq 0 (len D))).
(* The end y that goes, and the other one. Of two variables it is the later one,
   but not a cell that is still to be contracted, if the other is none. *)
Definition gone_end (a b : Tm K) : option (nat * Tm K) := match a, b with
  | var x, var y => if (if Bool.eqb (chosen x) (chosen y) then Nat.ltb x y else chosen x) then Some (y, a) else Some (x, b)
  | _, var y => Some (y, a) | var x, _ => Some (x, b) | _, _ => None end.
(* The step y := u, c := refl_u *)
Definition step (n y c : nat) (B : Ty K) (u : Tm K) : Sub K := put n y c u (refl_ (subst_ty B (set_var n y u)) u).
Definition take (D : Ctx K) (s : Sub K) (c : nat) : option (Sub K) := match subst_ty (entry D c) s with
  | eqv B a b => do e <- gone_end a b; let '(y, u) := e in
      if is_in y (tm_vars u) || is_in c (ty_vars (eqv B a b)) then None else Some (compose s (step (len D) y c B u))
  | _ => None end.
Fixpoint reduce (fuel : nat) (D : Ctx K) (s : Sub K) : option (Sub K) := match next D s with
  | None => Some s
  | Some c => match fuel with 0 => None | S fuel => do s <- take D s c; reduce fuel D s end end.
(* The variables that are left, in the order of Δ *)
Definition left_over (D : Ctx K) (s : Sub K) : list nat := filter (is_left s) (seq 0 (len D)).
(* Γ₀, κ over Γ₀, and the levels in Δ of the variables that are left *)
Definition contract (D : Ctx K) : option (Ctx K * Sub K * Sub K) := do s <- reduce (len D) D (ids (len D));
  let xs := left_over D s in let k := compose s (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))) in
  Some (context (map (fun x => subst_ty (entry D x) k) xs), k, arguments (map var xs)).
End Steps.
Definition all (c : nat) : bool := true.
Definition marked (ls : labels) (c : nat) : bool := existsb (Nat.eqb c) ls.
(* The set C of the general form, as a list: increasing, and only of entries of type
   ≡. So a set has one list. *)
Definition eqv_entry (D : Ctx K) (c : nat) : bool := match lookup D c with Some (eqv _ _ _) => true | _ => false end.
Definition listed (D : Ctx K) (ls : labels) : bool := labels_eqb ls (filter (fun c => marked ls c && eqv_entry D c) (seq 0 (len D))).
(* Γ₀ in its order: that of Δ, unless what is left is a pasting context in another
   order, which PasteOrder.v computes. Then it is that one. So Δ determines the order.
   [reordering] renames the variables that are left, from their order in Δ (l) to that in Γ₀ (keep). *)
Definition reordering (l keep : Sub K) : Sub K := arguments (map (fun y => var (index_in y (sub_vars keep))) (sub_vars l)).
Definition arranged (c : Ctx K * Sub K * Sub K) : Ctx K * Sub K * Sub K := let '(G, k, l) := c in if is_pasting G || negb (pure_ctx G) then c else
  let keep := arguments (map (sub_lookup l) (PasteOrder.canonical no_name (plain_ctx G))) in let new := reordering l keep in
  let entry y := match lookup G (index_in y (sub_vars l)) with Some T => subst_ty T new | None => star end in
  (context (map entry (sub_vars keep)), compose k new, keep).
Definition coherence (refl_ : Ty K -> Tm K -> Tm K) (D : Ctx K) (A : Ty K) (s : Sub K) : Tm K := match option_map arranged (contract refl_ all D) with
  | Some (G0, k, keep) => former (cell plain_name) (index D A G0 (subst_ty A k) keep) s | None => coh empty star s end.
(* refl_u is the coherence u ≡ u over the generic cell of the shape of B. The
   contraction of that context needs refl one dimension down. *)
Fixpoint refl_at (n : nat) (B : Ty K) (u : Tm K) : Tm K := match n with 0 => var 0 | S n =>
  let G := generic B in let v := var (len (poles B)) in
  coherence (refl_at n) (extend (poles B) G) (eqv G v v) (sub_extend (boundary B) u) end.
Definition refl_ (B : Ty K) (u : Tm K) : Tm K := refl_at (S (dim B)) B u.
Definition contraction := contract refl_.
(* The contraction of the first form: every cell goes, and Γ₀ is in its order *)
Definition full_contraction (D : Ctx K) := option_map arranged (contraction all D).
Definition coh_ := coherence refl_.
(* |c| : a → b for c : a ≡_B b *)
Definition arrow_of (B : Ty K) (a b c : Tm K) : Tm K := let G := generic B in let n := len (poles B) in
  coh_ (extend (extend (extend (poles B) G) G) (eqv G (var n) (var (S n)))) (arr G (var n) (var (S n))) (sub_extend (sub_extend (sub_extend (boundary B) a) b) c).

(* Terms built from variables and coherences, of both kinds *)
Definition is_plain (k : K) := same k (cell plain_name).
(* [extra] names further heads that may occur (for planar contexts: the list
   former and planar substitution); the globular rule has none. *)
Section Mixed.
Context (extra : K -> bool).
Fixpoint mixed_tm_with (t : Tm K) : bool := match t with var _ => true | coh _ _ s => mixed_sub_with s | former k _ s => (is_plain k || extra k) && mixed_sub_with s end
with mixed_sub_with (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => mixed_sub_with s && mixed_tm_with t end.
Fixpoint mixed_ty_with (A : Ty K) : bool := match A with
  | star => true | arrg B t u _ | eqv B t u => mixed_ty_with B && (mixed_tm_with t && mixed_tm_with u) end.
Fixpoint mixed_ctx_with (G : Ctx K) : bool := match G with empty => true | extend G A => mixed_ctx_with G && mixed_ty_with A end.
End Mixed.
Fixpoint mixed_tm (t : Tm K) : bool := match t with var _ => true | coh _ _ s => mixed_sub s | former k _ s => is_plain k && mixed_sub s end
with mixed_sub (s : Sub K) : bool := match s with sub_empty => true | sub_extend s t => mixed_sub s && mixed_tm t end.
Fixpoint mixed_ty (A : Ty K) : bool := match A with
  | star => true | arrg B t u _ | eqv B t u => mixed_ty B && (mixed_tm t && mixed_tm u) end.
Fixpoint mixed_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => mixed_ctx G && mixed_ty A end.

(* The CaTT term whose value the side condition reads: a coherence over Δ is the
   coherence over Γ₀, at the arguments for the entries that are left, and ≡ is
   read as →. It is raw: its boundaries have the right values, not the literal
   form that typing asks for. *)
Fixpoint pick (keep : Sub K) (s : Old.Sub Empty_set) : Old.Sub Empty_set := match keep with
  | sub_empty => Old.sub_empty | sub_extend l t => Old.sub_extend (pick l s) (match t with var i => Old.sub_lookup _ s i | _ => Old.var 0 end) end.
Fixpoint read_ty (A : Ty K) : Old.Ty Empty_set := match A with
  | star => Old.star
  | arr B t u | eqv B t u => Old.arr (read_ty B) (read_tm t) (read_tm u)
  (* a cell in another gap than the last has no CaTT reading (S127): an object,
     which the side condition does not accept in its place *)
  | arrg _ _ _ (S _) => Old.star end
with read_tm (t : Tm K) : Old.Tm Empty_set := match t with
  | var i => Old.var i | coh D A s => Old.coh (read_ctx D) (read_ty A) (read_sub s)
  | former _ (d_ctx _ _ (d_ty _ (d_ctx G0 _ (d_ty A0 (d_sub keep _))))) s => Old.coh (read_ctx G0) (read_ty A0) (pick keep (read_sub s))
  | former _ _ _ => Old.var 0 end
with read_ctx (G : Ctx K) : Old.Ctx Empty_set := match G with
  | empty => Old.empty | extend G A => Old.extend (read_ctx G) (read_ty A) end
with read_sub (s : Sub K) : Old.Sub Empty_set := match s with
  | sub_empty => Old.sub_empty | sub_extend s t => Old.sub_extend (read_sub s) (read_tm t) end.

(* CaTT's condition on A₀ over Γ₀. GraySupport.v has no coherence case between
   objects; there the condition says that Γ₀ is a point. *)
Definition side_cells (G : Ctx K) (A : Ty K) : bool := let D := read_ctx G in match A with
  | arr B t u => GraySupport.gray_side D (read_ty B) (read_tm t) (read_tm u)
  | eqv star t u => Nat.eqb (len G) 1
  | eqv B t u => GraySupport.gray_coherence D (read_ty B) (read_tm t) (read_tm u)
  | _ => false end.
(* The globular rule knows the last gap only (S127): a type with a cell in another
   gap is refused, also inside, where read_ty cannot show it *)
Definition side (G : Ctx K) (A : Ty K) : bool := last_gaps A && side_cells G A.

(* The arity of (eqv): the poles of B, a b : B, t : a → b, s s' : b → a, l : s ; t ≡ 1_b, r : t ; s' ≡ 1_a *)
Definition inverse_ctx (G : Ty K) : Ctx K := data_ctx G.
Definition cell_ix (B : Ty K) : Data K := d_ty (generic B) d_nil.
(* The pattern (Θ, A₀), as the term coh_{Θ,A₀} at the variables of Θ *)
Definition is_pattern (P : Ctx K) (b : Tm K) : bool := match b with former c _ s => is_plain c && eq_sub s (ids (len P)) | _ => false end.
Definition via_ix D ls A G0 P B b r : Data K := d_ctx D ls (d_ty A (d_ctx G0 [] (d_ctx P [] (d_ty B (d_tm b (d_sub r d_nil)))))).
(* The first form does not compare the types of Γ₀ with those of the contraction:
   every entry of Γ₀ is the value of κ at one entry of Δ, so the premise on κ
   fixes its type. *)
(* The condition on (Γ₀, A₀) of the first form, and the heads allowed in Δ, Γ₀
   and A besides coherences. [coh_rows_with] takes both as parameters, so that a planar context can use its own (Core/PlanarRule.v, Core/PlanarTree.v);
   [coh_rows] is the globular one. *)
Definition globular_accept (G0 : Ctx K) (A0 : Ty K) : bool := pure_ctx G0 && (is_pasting G0 && side G0 A0).
(* Γ, E ▷ (u, refl_u): from Γ, y : B, c, the context Γ, the type B and the end u of c other than y *)
Definition contractible (D : Ctx K) : option (Ctx K * Ty K * Tm K) := match D with
  | extend (extend G B) (eqv B' l r) => let n := len G in
      if eq_ty B' B then if eq_tm r (var n) && tm_in n l then Some (G, B, l) else if eq_tm l (var n) && tm_in n r then Some (G, B, r) else None else None
  | _ => None end.
(* The point u, refl_u *)
Definition start (G : Ctx K) (B : Ty K) (u : Tm K) : Sub K := sub_extend (sub_extend (ids (len G)) u) (refl_ B u).
Definition con_ix (D : Ctx K) (C : Ty K) : Data K := d_ctx D [] (d_ty C d_nil).
Definition coh_rows_with (extra : K -> bool) (accept : Ctx K -> Ty K -> bool) (k : coh_name) (ix : Data K) : option (row K) := match k, ix with
  | plain_name, d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil)))) => do c <- full_contraction D; let '(G, k, l) := c in
      if eq_sub keep l && (eq_ctx G G0 && (eq_ty (subst_ty A k) A0 && (mixed_ctx_with extra D && (mixed_ctx_with extra G0 && (mixed_ty_with extra A && accept G0 A0))))) then
        Some {| premises := [is_sub G0 k D]; arity := D; result := A |} else None
  | via_name co, d_ctx D ls (d_ty A (d_ctx G0 [] (d_ctx P [] (d_ty B (d_tm b (d_sub r d_nil)))))) => do c <- contraction (marked ls) D; let '(G, k, _) := c in
      if eq_ctx G G0 && (eq_ty (subst_ty A k) (subst_ty B r) && (negb (eq_ty A star) && (listed D ls && is_pattern P b))) then
        let given := [is_ty D A; is_sub G0 k D; is_sub G0 r P; is_tm P b B] in
        Some (if co then {| premises := given; arity := G0; result := eqv (subst_ty A k) (former (cell (via_name false)) ix k) (subst_tm b r) |}
              else {| premises := given; arity := D; result := A |}) else None
  | eqv_name co, d_ty G d_nil => let n := len (poles G) in let a := var n in let b := var (n + 1) in
      if eq_ty (generic G) G && has_arrows G then
        Some {| premises := [is_ty (poles G) G]; arity := inverse_ctx G;
          result := if co then eqv (arr G a b) (arrow_of G a b (former (cell (eqv_name false)) ix (ids (n + 7)))) (var (n + 2)) else eqv G a b |}
      else None
  | con_name co, d_ctx D [] (d_ty C d_nil) => do e <- contractible D; let '(G, B, u) := e in
      if negb (eq_ty C star) then let C0 := subst_ty C (start G B u) in
        let given := [is_ty D C; is_sub G (start G B u) D] in
        Some (if co then {| premises := given; arity := extend G C0; result := eqv C0 (former (cell (con_name false)) ix (sub_extend (start G B u) (var (len G)))) (var (len G)) |}
              else {| premises := given; arity := extend D C0; result := C |}) else None
  | _, _ => None end.
(* With no extra heads, the extended check is the plain one *)
Lemma mixed_none : (forall t, mixed_tm_with (fun _ => false) t = mixed_tm t) /\ (forall s, mixed_sub_with (fun _ => false) s = mixed_sub s).
Proof.
  apply (syntax_ind K (fun _ => True) (fun t => mixed_tm_with (fun _ => false) t = mixed_tm t)
    (fun s => mixed_sub_with (fun _ => false) s = mixed_sub s)); cbn; intros; auto; try rewrite orb_false_r; congruence.
Qed.
Lemma mixed_none_ty A : mixed_ty_with (fun _ => false) A = mixed_ty A.
Proof. induction A; cbn; rewrite ?IHA, ?(proj1 mixed_none); reflexivity. Qed.
Lemma mixed_none_ctx G : mixed_ctx_with (fun _ => false) G = mixed_ctx G.
Proof. induction G; cbn; rewrite ?IHG, ?mixed_none_ty; reflexivity. Qed.
Definition coh_rows := coh_rows_with (fun _ => false) globular_accept.
(* A term of the second form. The pattern is coh_{Θ,A₀}, the marks are given. *)
Definition via (co : bool) (D : Ctx K) (ls : labels) (A : Ty K) (P : Ctx K) (B : Ty K) (r s : Sub K) : Tm K := match contraction (marked ls) D with
  | Some (G0, _, _) => former (cell (via_name co)) (via_ix D ls A G0 P B (coh_ P B (ids (len P))) r) s | None => coh empty star s end.
Definition eqv_of (B : Ty K) (s : Sub K) : Tm K := former (cell (eqv_name false)) (cell_ix B) s.
Definition eqv_arrow (B : Ty K) (s : Sub K) : Tm K := former (cell (eqv_name true)) (cell_ix B) s.
(* con_{E,C}(p) at arguments for Γ, E and p, and its comparison cell at arguments for Γ and p *)
Definition con (co : bool) (D : Ctx K) (C : Ty K) (s : Sub K) : Tm K := former (cell (con_name co)) (con_ix D C) s.
End Contract.
