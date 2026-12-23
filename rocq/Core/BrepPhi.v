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
   Not here yet: β and Λ on cells (they need the naturality cylinders of
   Naturality/, which are on the earlier syntax). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Cones.
Import ListNotations.

Inductive phi_kind := g_all | g_leg | g_lam.
Record phi_name := mk_phi { g_kind : phi_kind; g_p : nat; g_q : nat; g_j : nat }.
Definition phi_kind_number k := match k with g_all => 0 | g_leg => 1 | g_lam => 2 end.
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

(* ⊤, the limit of the empty diagram over the empty declaration *)
Definition top_tm : Tm K := all_phi empty [] empty [] sub_empty d_nil 0 sub_empty.
End BrepPhi.
