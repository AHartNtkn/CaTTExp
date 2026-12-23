(* BREP at a general diagram Φ = (Θ, θ), in the kernel without marks
   (notes/port-scope.md, "Kernel without marks", part N8; the earlier kernel's
   version is Kernel/BrepPhi.v).

   Over a declaration Δ = E whose first q entries are parameters, and a diagram
   θ : Θ → E:
     ∀      lim_Φ : ⋆ over the parameters;
     leg j  the j-th entry of the universal cone, over E;
     Λ      Λc : W → lim_Φ over a parameter context P, from a cone c with
            apex W over the instance D of E (premise: c is a substitution into
            the cone context).

   Labels. The diagram Θ carries labels: an entry t of positive dimension with
   the label inv makes the cone partially lax. Its component p_t : a → b is
   then invertible, and the cone context has two more entries, at its end:
     e_t : a ≡ b,   d_t : |e_t| ≡ p_t        (Inv(p_t), kernel-without-marks.md §1.1).
   The legs at these entries are the ≡-terms of the universal cone, and Λ asks
   the given cone for them. That is the only place where labels are read: they
   are read once, when the cone context is computed. Any other label, or inv
   on an object, refuses the head (the table of allowed labels, `theta_ok`).

   Every premise is a closed judgment about the index (Core/Typing.v). The
   cone contexts are checked by is_ctx, so no theorem about cones is assumed.

   Restrictions against the spec, which only remove instances:
   - the declaration E has no labels, and its entries after the parameters
     are sorts (⋆): operations of Δ wait for Core/Brep.v, which has the
     declaration check of BREP (thread "Encode BREP β on cells and telescopes");
   - θ sends each object of Θ to a sort of E or to a term over the parameters;
   - Θ and its fillers are made of variables and coherences;
   - P has no labels.
   β and Λ on cells are the cylinder of the cone context with the components
   selected (Core/Cylinders.v, which runs Naturality/ on the earlier syntax);
   their premises check every context and substitution that they compute.
   For Θ of dimension ≥ 2 the components of the precomposite at entries of
   dimension ≥ 2 are data from the index, as in Kernel/BrepPhi.v (`hi_ok`;
   tools/brep_corrections/ generates them). Λ on cells refuses labels on Θ
   for now. β does not read them: it is a cell between the cones themselves,
   and the index's cone c has its Inv entries after the n components it uses.
   β is an arrow, as in spec §3.2; its witness `cmp` comes with the witnesses
   of formers (N2), not here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Cones Core.Cylinders.
Import ListNotations.

Inductive phi_kind := g_all | g_leg | g_lam | g_lam_cell | g_beta.
Record phi_name := mk_phi { g_kind : phi_kind; g_p : nat; g_q : nat; g_j : nat }.
Definition phi_kind_number k := match k with g_all => 0 | g_leg => 1 | g_lam => 2 | g_lam_cell => 3 | g_beta => 4 end.
Definition phi_eqb a b :=
  Nat.eqb (phi_kind_number (g_kind a)) (phi_kind_number (g_kind b)) &&
  (Nat.eqb (g_p a) (g_p b) && (Nat.eqb (g_q a) (g_q b) && Nat.eqb (g_j a) (g_j b))).
Lemma phi_eqb_sound a b : phi_eqb a b = true -> a = b.
Proof.
  destruct a as [k p q j], b as [l o r i]; unfold phi_eqb; cbn [g_kind g_p g_q g_j].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & -> & -> & ->).
  destruct k, l; try discriminate; reflexivity.
Qed.
Lemma phi_eqb_refl a : phi_eqb a a = true.
Proof. unfold phi_eqb. now rewrite !Nat.eqb_refl. Qed.

Section BrepPhi.
Context {K : Type} (phi : phi_name -> K) (cell : cell_name -> K) (eqbK : K -> K -> bool).

(* ---- Declarations, instances *)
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
Fixpoint take n (G : Ctx K) : Ctx K :=
  match G with empty => empty | extend G' _ => if Nat.leb (len G) n then G else take n G' end.

Definition is_star (A : Ty K) := match A with star => true | _ => false end.
Definition sort_at q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some A => is_star A | None => false end.
Definition sort_var q (E : Ctx K) (t : Tm K) := match t with var i => sort_at q E i | _ => false end.
(* E: q parameters, then sorts *)
Definition decl_ok q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun i => match lookup E i with Some A => is_star A | None => false end)
    (seq q (len E - q)).
Fixpoint target_ok q (E : Ctx K) (Θ : Ctx K) (θ : Sub K) : bool :=
  match Θ, θ with
  | empty, sub_empty => true
  | extend Θ' A, sub_extend θ' t =>
      target_ok q E Θ' θ' && (if is_star A then sort_var q E t || tm_in q t else true)
  | _, _ => false
  end.

(* ---- Fillers, as in Kernel/BrepPhi.v *)
Fixpoint read_fillers (d : Data K) : option (fillers (K:=K)) :=
  match d with
  | d_nil => Some []
  | d_ctx Q [] (d_ty B (d_tm Π rest)) => option_map (fun fs => (Q, B, Π) :: fs) (read_fillers rest)
  | _ => None
  end.
Definition pure_fillers (fs : fillers (K:=K)) := forallb (fun '(Q, B, Π) => pure_ctx Q && pure_ty B && pure_tm Π) fs.
Definition table_ok (Θ : Ctx K) (fs : fillers) : bool :=
  pure_fillers fs && exact_keys eqbK Θ fs &&
  forallb (fun '(Q, B, _) => pure_ctx (cone_ctx eqbK fs Q) && pure_ty (filler_ty eqbK fs Q B)) fs.
Definition entry_premises (fs : fillers) (f : Ctx K * Ty K * Tm K) : list (premise K) :=
  let '(Q, B, Π) := f in
  [is_tm Q (coh Q B (ids (len Q))) (subst_ty B (ids (len Q)));
   is_ctx (cone_ctx eqbK fs Q); is_tm (cone_ctx eqbK fs Q) Π (filler_ty eqbK fs Q B)].
Definition table_premises (fs : fillers) : list (premise K) := flat_map (entry_premises fs) fs.

(* ---- Labels on Θ, and the cone context with Inv at the labelled entries *)
Definition theta_ok (Θ : Ctx K) (tm : labels) : bool :=
  forallb (fun e => match snd e with
                    | inv => match lookup Θ (fst e) with Some (arr _ _ _) => Nat.ltb (fst e) (len Θ) | _ => false end
                    | _ => false end) tm
  && forallb (fun i => Nat.leb (count_occ Nat.eq_dec (map fst tm) i) 1) (map fst tm).
(* Inv(t) for the variable at level l of C, of type A₀ = (a →_A b): e : a ≡_A b, d : |e| ≡ t *)
Definition inv_entries (C : Ctx K) (l : nat) : list (Ty K) :=
  match lookup C l with
  | Some (arr A a b) =>
      [eqv A a b; eqv (arr A a b) (bar cell A a b (var (len C))) (var l)]
  | _ => []
  end.
Definition extend_all (C : Ctx K) (As : list (Ty K)) := fold_left (@extend K) As C.
(* Cone(Θ; c) followed by Inv(p_t) for each labelled t, in the order of the labels *)
Definition lcone_ctx (fs : fillers) (Θ : Ctx K) (tm : labels) : Ctx K :=
  fold_left (fun C e => extend_all C (inv_entries C (S (len Θ + fst e)))) tm (cone_ctx eqbK fs Θ).
(* the number of components: the entries after the apex *)
Definition ncomp (fs : fillers) (Θ : Ctx K) (tm : labels) : nat := len (lcone_ctx fs Θ tm) - S (len Θ).
Definition cone_entry fs Θ tm j : Ty K :=
  match lookup (lcone_ctx fs Θ tm) (S (len Θ + j)) with Some T => T | None => star end.

Fixpoint sub_terms (s : Sub K) : list (Tm K) := match s with sub_empty => [] | sub_extend r t => sub_terms r ++ [t] end.
Fixpoint sub_of_list (ts : list (Tm K)) (acc : Sub K) : Sub K :=
  match ts with [] => acc | t :: rest => sub_of_list rest (sub_extend acc t) end.
Definition phi_sub (θ' : Sub K) (W : Tm K) (ps : list (Tm K)) : Sub K := sub_of_list ps (sub_extend θ' W).
(* Φ(W) over D: D, then the components, with θ' : Θ → D and apex W over D *)
Fixpoint phi_ext_from fs Θ tm (θ' : Sub K) (W : Tm K) (D : Ctx K) (j fuel : nat) : Ctx K :=
  match fuel with
  | 0 => D
  | S fuel' =>
      let ps := map (fun j' => var (len D - j + j')) (seq 0 j) in
      phi_ext_from fs Θ tm θ' W (extend D (subst_ty (cone_entry fs Θ tm j) (phi_sub θ' W ps))) (S j) fuel'
  end.
Definition phi_ext fs Θ tm θ' W D := phi_ext_from fs Θ tm θ' W D 0 (ncomp fs Θ tm).

Definition phi_ok q (E : Ctx K) (ms : labels) (Θ : Ctx K) (tm : labels) (θ : Sub K) (fs : fillers) :=
  decl_ok q E && match ms with [] => true | _ => false end && Nat.eqb (sub_len θ) (len Θ) && target_ok q E Θ θ
  && pure_ctx Θ && table_ok Θ fs && pure_ctx (cone_ctx eqbK fs Θ) && theta_ok Θ tm.

(* The first j of n heads, padded: the types that use the list read only these. *)
Definition upto (j : nat) (f : nat -> Tm K) (n : nat) : list (Tm K) :=
  map (fun t => if Nat.ltb t j then f t else var 0) (seq 0 n).

Definition all_ix E ms Θ tm θ fsd : Data K := d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)).
Definition all_phi E ms Θ tm θ fsd q (s : Sub K) : Tm K := former (phi (mk_phi g_all 0 q 0)) (all_ix E ms Θ tm θ fsd) s.
Definition leg_phi E ms Θ tm θ fsd q j (s : Sub K) : Tm K := former (phi (mk_phi g_leg 0 q j)) (all_ix E ms Θ tm θ fsd) s.

Definition phi_rows (b : phi_name) (ix : Data K) : option (row K) :=
  let q := g_q b in let p := g_p b in let j := g_j b in
  match g_kind b, ix with
  | g_all, d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          if phi_ok q E ms Θ tm θ fs && Nat.eqb p 0 && Nat.eqb j 0 then
            Some {| premises := [is_ctx E; is_ctx Θ; is_sub E θ Θ;
                                 is_ctx (phi_ext fs Θ tm θ (var (len E)) (extend E star))] ++ table_premises fs;
                    arity := take q E; result := star |}
          else None
      | None => None
      end
  | g_leg, d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          let m := ncomp fs Θ tm in
          if phi_ok q E ms Θ tm θ fs && Nat.eqb p 0 && Nat.ltb j m then
            let U := all_phi E ms Θ tm θ fsd q (ids q) in
            let legs := upto j (fun j' => leg_phi E ms Θ tm θ fsd q j' (ids (len E))) m in
            Some {| premises := [is_ctx E; is_tm E U star; is_ctx (phi_ext fs Θ tm θ U E)];
                    arity := E; result := subst_ty (cone_entry fs Θ tm j) (phi_sub θ U legs) |}
          else None
      | None => None
      end
  | g_lam, d_ctx P [] (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))) =>
      match read_fillers fsd with
      | Some fs =>
          let D := instantiate P q v E in
          let θ' := compose θ (model P q v E) in
          let U := all_phi E ms Θ tm θ fsd q v in
          let F := phi_ext fs Θ tm θ' W D in
          if phi_ok q E ms Θ tm θ fs && Nat.eqb p (len P) && Nat.eqb (sub_len v) q
             && Nat.eqb (sub_len c) (ncomp fs Θ tm) && Nat.eqb j 0 then
            Some {| premises := [is_ctx P; is_tm P U star; is_tm P W star; is_ctx F;
                                 is_sub D (sub_of_list (sub_terms c) (ids (len D))) F];
                    arity := P; result := arr star W U |}
          else None
      | None => None
      end
  | _, _ => None
  end.

(* ---- β and Λ on cells *)
Definition sel_cone (n : nat) : list bool := repeat false (S n) ++ repeat true n.
Definition beta_cyl (fs : fillers) (Θ : Ctx K) : Ctx K := cylinder Θ (cone_ctx eqbK fs Θ) (sel_cone (len Θ)).
Definition cyl_entry fs Θ k : Ty K := match lookup (beta_cyl fs Θ) k with Some T => T | None => star end.

(* (g1 ∗ g2) ∗ g3 ⇐ g1 ∗ (g2 ∗ g3), over (0, 1, g1, 3, g2, 5, g3) *)
Definition assoc_ctx : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend empty star) star) (arr star (var 0) (var 1)))
    star) (arr star (var 1) (var 3))) star) (arr star (var 3) (var 5)).
Definition assoc_ty : Ty K :=
  let c01 := whisker 0 0 (arr star (var 0) (var 1)) (var 2) (arr star (var 1) (var 3)) (var 4) in
  let c12 := whisker 0 0 (arr star (var 1) (var 3)) (var 4) (arr star (var 3) (var 5)) (var 6) in
  arr (arr star (var 0) (var 5))
    (whisker 0 0 (arr star (var 0) (var 1)) (var 2) (arr star (var 1) (var 5)) c12)
    (whisker 0 0 (arr star (var 0) (var 3)) c01 (arr star (var 3) (var 5)) (var 6)).
Definition subs_of (ts : list (Tm K)) : Sub K := sub_of_list ts sub_empty.

(* Entries of dimension ≥ 2, whose precomposite components are data *)
Definition is_hi (A : Ty K) : bool := match A with arr (arr _ _ _) _ _ => true | _ => false end.
Definition hi_index (Θ : Ctx K) (t : nat) : nat := length (filter is_hi (firstn t (ctx_list Θ))).

(* The precomposite over PC(Θ) (Core/Cones.v's precomp_ctx: Θ, c at n, p_t at
   n+1+t, c′ at 2n+1, f : c′ → c at 2n+2), component t of positive dimension *)
Definition pc_comp (fs : fillers) (Θ : Ctx K) (qs : list (Tm K)) (t : nat) : Tm K :=
  let n := len Θ in
  let C := precomp_ctx eqbK fs Θ in
  match lookup Θ t with
  | Some (arr star (var x) (var y)) =>
      let a1 := whisker 0 1 (ty_of C (var (2 * n + 2))) (var (2 * n + 2)) (ty_of C (var (n + 1 + t))) (var (n + 1 + t)) in
      let a2 := coh assoc_ctx assoc_ty
        (subs_of [var (2 * n + 1); var n; var (2 * n + 2); var x; var (n + 1 + x); var y; var t]) in
      whisker 1 0 (ty_of empty a1) a1 (ty_of empty a2) a2
  | _ => nth (hi_index Θ t) qs (var 0)
  end.
Definition pc_list fs Θ qs : list (Tm K) :=
  map (pc_comp fs Θ qs) (filter (fun t => match lookup Θ t with Some (arr _ _ _) => true | _ => false end)
    (seq 0 (len Θ))).

(* A datum q_t is a correction of f ∗₀ p_t: the only variable of its dimension
   in it is p_t (Kernel/BrepPhi.v explains why this fixes it up to relative
   coherence) *)
Fixpoint fv_tm (t : Tm K) : list nat :=
  match t with var i => [i] | coh _ _ s | former _ _ s => fv_sub s end
with fv_sub (s : Sub K) : list nat := match s with sub_empty => [] | sub_extend s t => fv_sub s ++ fv_tm t end.
Definition corrects (fs : fillers) (Θ : Ctx K) (q : Tm K) (t : nat) : bool :=
  let n := len Θ in
  let C := precomp_ctx eqbK fs Θ in
  let dm i := match lookup C i with Some A => dim A | None => 0 end in
  existsb (Nat.eqb (n + 1 + t)) (fv_tm q) &&
  forallb (fun i => negb (Nat.eqb (dm i) (dm (n + 1 + t))) || Nat.eqb i (n + 1 + t)) (fv_tm q).
Definition hi_ok (fs : fillers) (Θ : Ctx K) (qs : list (Tm K)) : bool :=
  if low_dim Θ then Nat.eqb (length qs) 0
  else is_pasting Θ && Nat.eqb (length qs) (length (filter is_hi (ctx_list Θ))) &&
       pure_ctx (precomp_ctx eqbK fs Θ) && pure_sub (precomp_sub eqbK fs Θ (pc_list fs Θ qs)) &&
       forallb (fun t => if is_hi (match lookup Θ t with Some A => A | None => star end)
                         then corrects fs Θ (nth (hi_index Θ t) qs (var 0)) t else true) (seq 0 (len Θ)).
Definition pc_premise (fs : fillers) (Θ : Ctx K) (qs : list (Tm K)) : list (premise K) :=
  if low_dim Θ then []
  else [is_sub (precomp_ctx eqbK fs Θ) (precomp_sub eqbK fs Θ (pc_list fs Θ qs)) (cone_ctx eqbK fs Θ)].

(* β as a template over variables, then substituted: levels 0..n−1 are θ', n
   is W, n+1 is U, n+2 is L : W → U, n+3+t the leg π_t, 2n+3+t the component
   c_t of the given cone, 3n+3+t the cell of component t *)
Section Template.
Context (fs : fillers (K:=K)) (Θ : Ctx K) (qs : list (Tm K)).
Local Notation n := (len Θ).
Definition t_legty (t : nat) : Ty K :=
  subst_ty (cone_entry fs Θ [] t)
    (sub_of_list (map (fun t' => var (n + 3 + t')) (seq 0 n)) (sub_extend (ids n) (var (n + 1)))).
(* component t of π ∘ L *)
Definition t_minus_at (l t : nat) : Tm K :=
  let TL := arr star (var n) (var (n + 1)) in
  let L := var l in
  let leg t' := var (n + 3 + t') in
  match lookup Θ t with
  | Some (arr star (var x) (var y)) =>
      let a1 := whisker 0 1 TL L (t_legty t) (leg t) in
      let a2 := coh assoc_ctx assoc_ty (subs_of [var n; var (n + 1); L; var x; leg x; var y; var t]) in
      whisker 1 0 (ty_of empty a1) a1 (ty_of empty a2) a2
  | Some (arr (arr _ _ _) _ _) =>
      subst_tm (nth (hi_index Θ t) qs (var 0))
        (subs_of (map var (seq 0 n) ++ [var (n + 1)] ++ map (fun t' => var (n + 3 + t')) (seq 0 n) ++ [var n; L]))
  | _ => whisker 0 0 TL L (t_legty t) (leg t)
  end.
Definition t_minus := t_minus_at (n + 2).
Definition t_cyl_sub_with (plus : nat -> Tm K) : Sub K :=
  subs_of (map var (seq 0 (S n)) ++ flat_map (fun t => [t_minus t; plus t; var (3 * n + 3 + t)]) (seq 0 n)).
Definition t_cell_with plus (t : nat) : Ty K := subst_ty (cyl_entry fs Θ (n + 3 + 3 * t)) (t_cyl_sub_with plus).
Definition t_cell := t_cell_with (fun t => var (2 * n + 3 + t)).
Definition t_cell2 := t_cell_with (t_minus_at (4 * n + 3)).
Definition t_pure : bool := forallb (fun t => pure_ty (t_cell t)) (seq 0 n).
Definition t_pure2 : bool := forallb (fun t => pure_ty (t_cell2 t)) (seq 0 n).
End Template.

Definition beta_args (θs : list (Tm K)) (W U L : Tm K) (legs cs ups : list (Tm K)) : Sub K :=
  subs_of (θs ++ [W; U; L] ++ legs ++ cs ++ ups).
Fixpoint beta_ext_from (cellty : nat -> Ty K) n (args : list (Tm K) -> Sub K) (D : Ctx K) (t fuel : nat) : Ctx K :=
  match fuel with
  | 0 => D
  | S fuel' =>
      let ups := map (fun t' => var (len D - t + t')) (seq 0 n) in
      beta_ext_from cellty n args (extend D (subst_ty (cellty t) (args ups))) (S t) fuel'
  end.
Definition beta_ext fs Θ qs args D m := beta_ext_from (t_cell fs Θ qs) (len Θ) args D 0 m.
Definition cell_ext fs Θ qs args D := beta_ext_from (t_cell2 fs Θ qs) (len Θ) args D 0 (len Θ).
Definition lam_cell_args (θs : list (Tm K)) (W U f g : Tm K) (legs ups : list (Tm K)) : Sub K :=
  subs_of (θs ++ [W; U; f] ++ legs ++ repeat W (length legs) ++ ups ++ [g]).

Definition cell_rows_phi (b : phi_name) (ix : Data K) : option (row K) :=
  let q := g_q b in let p := g_p b in let j := g_j b in
  match g_kind b, ix with
  | g_lam_cell, d_sub qsd (d_ctx P [] (d_ctx E ms (d_ctx Θ [] (d_sub θ (d_sub v (d_tm W (d_tm f (d_tm g (d_sub a fsd))))))))) =>
      match read_fillers fsd with
      | Some fs =>
          let qs := sub_terms qsd in
          let n := len Θ in
          let D := instantiate P q v E in
          let md := model P q v E in
          let U := all_phi E ms Θ [] θ fsd q v in
          let legs := upto n (fun t => leg_phi E ms Θ [] θ fsd q t md) n in
          let args := lam_cell_args (sub_terms (compose θ md)) W U f g legs in
          if phi_ok q E ms Θ [] θ fs && hi_ok fs Θ qs && pure_sub qsd && t_pure2 fs Θ qs && Nat.eqb p (len P)
             && Nat.eqb (sub_len v) q && Nat.eqb (sub_len a) n && Nat.eqb j n then
            Some {| premises := [is_ctx P; is_tm P U star; is_tm P W star;
                                 is_tm P f (arr star W U); is_tm P g (arr star W U)]
                                ++ pc_premise fs Θ qs ++
                                [is_sub D (sub_of_list (sub_terms a) (ids (len D))) (cell_ext fs Θ qs args D)];
                    arity := P; result := arr (arr star W U) f g |}
          else None
      | None => None
      end
  | g_beta, d_sub qsd (d_ctx P [] (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd))))))) =>
      match read_fillers fsd with
      | Some fs =>
          let qs := sub_terms qsd in
          let ixL := d_ctx P [] (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))) in
          let n := len Θ in
          let D := instantiate P q v E in
          let md := model P q v E in
          let U := all_phi E ms Θ tm θ fsd q v in
          let L := former (phi (mk_phi g_lam p q 0)) ixL (ids p) in
          let legs := upto (S j) (fun t => leg_phi E ms Θ tm θ fsd q t md) n in
          let args := beta_args (sub_terms (compose θ md)) W U L legs (firstn n (sub_terms c)) in
          let βs := upto j (fun t => former (phi (mk_phi g_beta p q t)) ix (ids (len D))) n in
          if phi_ok q E ms Θ tm θ fs && hi_ok fs Θ qs && pure_sub qsd && t_pure fs Θ qs && Nat.ltb j n
             && Nat.eqb p (len P) && Nat.eqb (sub_len v) q && Nat.eqb (sub_len c) (ncomp fs Θ tm) then
            Some {| premises := [is_ctx P; is_tm P L (arr star W U)] ++ pc_premise fs Θ qs ++
                                [is_ctx (beta_ext fs Θ qs args D (S j))];
                    arity := D; result := subst_ty (t_cell fs Θ qs j) (args βs) |}
          else None
      | None => None
      end
  | _, _ => phi_rows b ix
  end.

(* ⊤, the limit of the empty diagram over the empty declaration *)
Definition top_tm : Tm K := all_phi empty [] empty [] sub_empty d_nil 0 sub_empty.
End BrepPhi.
