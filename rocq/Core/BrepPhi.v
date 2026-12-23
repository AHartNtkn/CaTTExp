(* SUPERSEDED, to be removed: the sheet's limits are last structures
   (spec/kernel-summary.md §6), encoded in Core/Structures.v. The cotensors of
   the examples below are restated there in Core/CotensorsExamples.v, with no
   correction data. This file stays only until Core/GrpdDatum.v moves off it.

Limits over a cone given as a context, in the kernel without marks
   (notes/port-scope.md, "Kernel without marks", part N8; the earlier kernel's
   version, with a binder ∀Δ, is Kernel/BrepPhi.v). The binder is gone
   (notes/rules-from-wanted-results.md §4.1): every premise is over Γ. That
   section is superseded there by §6.2, whose rule also says that open terms are
   natural. Nothing here states that naturality.

   Over a context G and a diagram θ : G → Θ (the targets of the cone):
     ∀      lim_Φ : ⋆ over G;
     leg j  the j-th entry of the universal cone π, over G;
     Λ      Λc : W → lim_Φ[v] over a context P with v : P → G, from a cone c
            with apex W over P (premise: c is a substitution into the cone
            context);
     β      π ∘ Λc ≡ c, one cell of type ≡ per component (kernel-summary.md
            §6, (BREP-β));
     η      η_f : Λ(π ∘ f) ≡ f for f : W → lim_Φ[v], uniqueness in the form
            that suffices for limits (notes/brep-without-higher-cells.md §2,
            "When Δ is empty").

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
   - G and P have no labels;
   - Θ and its fillers are made of variables and coherences;
   - η refuses labels on Θ for now (π ∘ f at an Inv entry needs the
     whiskering of a cell of type ≡).
   β is the cylinder of the cone context with the components selected
   (Core/Cylinders.v, which runs Naturality/ on the earlier syntax); its
   premises check every context and substitution that it computes. For Θ of
   dimension ≥ 2 the components of the precomposite at entries of dimension
   ≥ 2 are data from the index, as in Kernel/BrepPhi.v (`hi_ok`;
   tools/brep_corrections/ generates them); π ∘ f in η uses the same data.
   β does not read labels: it is a cell between the cones themselves, and the
   index's cone c has its Inv entries after the n components it uses. The
   cylinder has an arrow x → y at component t; β_t has the type x ≡ y in its
   place, and the cylinder's later cells see |β_t| (`beta_arrows`). The data
   for Θ of dimension ≥ 2 is used by no example in Core/ yet; the slow check
   that uses it is BrepPhiHigher.v on the branch claude/core-cones. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Pure Core.Contract Core.Side Core.Cones Core.Fillers Core.Cylinders.
Import ListNotations.

Inductive phi_kind := g_all | g_leg | g_lam | g_eta | g_beta.
Record phi_name := mk_phi { g_kind : phi_kind; g_p : nat; g_j : nat }.
Definition phi_kind_number k := match k with g_all => 0 | g_leg => 1 | g_lam => 2 | g_eta => 3 | g_beta => 4 end.
Definition phi_eqb a b :=
  Nat.eqb (phi_kind_number (g_kind a)) (phi_kind_number (g_kind b)) &&
  (Nat.eqb (g_p a) (g_p b) && Nat.eqb (g_j a) (g_j b)).
Lemma phi_eqb_sound a b : phi_eqb a b = true -> a = b.
Proof.
  destruct a as [k p j], b as [l o i]; unfold phi_eqb; cbn [g_kind g_p g_j].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & -> & ->).
  destruct k, l; try discriminate; reflexivity.
Qed.
Lemma phi_eqb_refl a : phi_eqb a a = true.
Proof. unfold phi_eqb. now rewrite !Nat.eqb_refl. Qed.

Section BrepPhi.
Context {K : Type} (phi : phi_name -> K) (cell : coh_name -> K) (eqbK : K -> K -> bool).

(* ---- Fillers: the index lists them; the table is checked by Core/Fillers.v *)
Fixpoint read_fillers (d : Data K) : option (fillers (K:=K)) :=
  match d with
  | d_nil => Some []
  | d_ctx Q [] (d_ty B (d_tm Π rest)) => option_map (fun fs => (Q, B, Π) :: fs) (read_fillers rest)
  | _ => None
  end.

(* ---- Labels on Θ, and the cone context with Inv at the labelled entries.
   This section is the only part of the file that depends on the form of the
   rules for ≡ (|·| is arrow_of of Core/Contract.v, and Inv) and on the table of allowed labels. *)
Definition theta_ok (Θ : Ctx K) (tm : labels) : bool :=
  forallb (fun e => match snd e with
                    | inv => match lookup Θ (fst e) with Some (arr _ _ _) => Nat.ltb (fst e) (len Θ) | _ => false end
                    | _ => false end) tm
  && forallb (fun i => Nat.leb (count_occ Nat.eq_dec (map fst tm) i) 1) (map fst tm).
(* Inv(t) for the variable at level l of C, of type A₀ = (a →_A b): e : a ≡_A b, d : |e| ≡ t *)
Definition inv_entries (C : Ctx K) (l : nat) : list (Ty K) :=
  match lookup C l with
  | Some (arr A a b) =>
      [eqv A a b; eqv (arr A a b) (arrow_of cell A a b (var (len C))) (var l)]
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

Definition phi_ok (ms : labels) (Θ : Ctx K) (tm : labels) (θ : Sub K) (fs : fillers) :=
  match ms with [] => true | _ => false end && Nat.eqb (sub_len θ) (len Θ) && table_ok eqbK Θ fs && theta_ok Θ tm.

(* The first j of n heads, padded: the types that use the list read only these. *)
Definition upto (j : nat) (f : nat -> Tm K) (n : nat) : list (Tm K) :=
  map (fun t => if Nat.ltb t j then f t else var 0) (seq 0 n).

Definition all_ix E ms Θ tm θ fsd : Data K := d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)).
Definition all_phi E ms Θ tm θ fsd (s : Sub K) : Tm K := former (phi (mk_phi g_all 0 0)) (all_ix E ms Θ tm θ fsd) s.
Definition leg_phi E ms Θ tm θ fsd j (s : Sub K) : Tm K := former (phi (mk_phi g_leg 0 j)) (all_ix E ms Θ tm θ fsd) s.
Definition lam_ix P E ms Θ tm θ v W c fsd : Data K := d_ctx P [] (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))).

Definition phi_rows (b : phi_name) (ix : Data K) : option (row K) :=
  let p := g_p b in let j := g_j b in
  match g_kind b, ix with
  | g_all, d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          if phi_ok ms Θ tm θ fs && Nat.eqb p 0 && Nat.eqb j 0 then
            Some {| premises := [is_ctx E; is_ctx Θ; is_sub E θ Θ;
                                 is_ctx (phi_ext fs Θ tm θ (var (len E)) (extend E star))] ++ table_premises eqbK Θ fs;
                    arity := E; result := star |}
          else None
      | None => None
      end
  | g_leg, d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          let m := ncomp fs Θ tm in
          if phi_ok ms Θ tm θ fs && Nat.eqb p 0 && Nat.ltb j m then
            let U := all_phi E ms Θ tm θ fsd (ids (len E)) in
            let legs := upto j (fun j' => leg_phi E ms Θ tm θ fsd j' (ids (len E))) m in
            Some {| premises := [is_ctx E; is_tm E U star; is_ctx (phi_ext fs Θ tm θ U E)];
                    arity := E; result := subst_ty (cone_entry fs Θ tm j) (phi_sub θ U legs) |}
          else None
      | None => None
      end
  | g_lam, d_ctx P [] (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))) =>
      match read_fillers fsd with
      | Some fs =>
          let U := all_phi E ms Θ tm θ fsd v in
          let F := phi_ext fs Θ tm (compose θ v) W P in
          if phi_ok ms Θ tm θ fs && Nat.eqb p (len P) && Nat.eqb (sub_len v) (len E)
             && Nat.eqb (sub_len c) (ncomp fs Θ tm) && Nat.eqb j 0 then
            Some {| premises := [is_ctx P; is_tm P U star; is_tm P W star; is_ctx F;
                                 is_sub P (sub_of_list (sub_terms c) (ids (len P))) F];
                    arity := P; result := arr star W U |}
          else None
      | None => None
      end
  | _, _ => None
  end.

(* ---- β and η *)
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
       deep_ctx (precomp_ctx eqbK fs Θ) && deep_sub (precomp_sub eqbK fs Θ (pc_list fs Θ qs)) &&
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
Definition t_pure : bool := forallb (fun t => deep_ty (t_cell t)) (seq 0 n).
(* π ∘ f, for η: f at level n+2 *)
Definition t_eta_pure : bool := forallb (fun t => deep_tm (t_minus t)) (seq 0 n).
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
(* β_t has type x ≡ y, where the cylinder has the arrow x → y. The later cells
   of the cylinder see |β_t| : x → y (arrow_of, Core/Contract.v): the list of
   the first j of them, padded to n. *)
Definition pad n (l : list (Tm K)) := l ++ repeat (var 0) (n - length l).
Fixpoint arrows_from (cellty : nat -> Ty K) n (args : list (Tm K) -> Sub K) (b : nat -> Tm K) (t fuel : nat) (acc : list (Tm K)) : list (Tm K) :=
  match fuel with
  | 0 => pad n acc
  | S fuel' =>
      let a := match subst_ty (cellty t) (args (pad n acc)) with arr A x y => arrow_of cell A x y (b t) | _ => var 0 end in
      arrows_from cellty n args b (S t) fuel' (acc ++ [a])
  end.
Definition beta_arrows fs Θ qs args b j := arrows_from (t_cell fs Θ qs) (len Θ) args b 0 j [].
Definition as_eqv (T : Ty K) : option (Ty K) := match T with arr A x y => Some (eqv A x y) | _ => None end.
Definition eta_args (θs : list (Tm K)) (W U f : Tm K) (legs : list (Tm K)) : Sub K := subs_of (θs ++ [W; U; f] ++ legs).

Definition cell_rows_phi (b : phi_name) (ix : Data K) : option (row K) :=
  let p := g_p b in let j := g_j b in
  match g_kind b, ix with
  | g_eta, d_sub qsd (d_ctx P [] (d_ctx E ms (d_ctx Θ [] (d_sub θ (d_sub v (d_tm W (d_tm f fsd))))))) =>
      match read_fillers fsd with
      | Some fs =>
          let qs := sub_terms qsd in
          let n := len Θ in
          let U := all_phi E ms Θ [] θ fsd v in
          let legs := upto n (fun t => leg_phi E ms Θ [] θ fsd t v) n in
          let args := eta_args (sub_terms (compose θ v)) W U f legs in
          let c := subs_of (map (fun t => subst_tm (t_minus fs Θ qs t) args) (seq 0 n)) in
          let L := former (phi (mk_phi g_lam p 0)) (lam_ix P E ms Θ [] θ v W c fsd) (ids p) in
          if phi_ok ms Θ [] θ fs && hi_ok fs Θ qs && deep_sub qsd && t_eta_pure fs Θ qs && Nat.eqb p (len P)
             && Nat.eqb (sub_len v) (len E) && Nat.eqb (ncomp fs Θ []) n && Nat.eqb j 0 then
            Some {| premises := [is_ctx P; is_tm P f (arr star W U)] ++ pc_premise fs Θ qs ++
                                [is_tm P L (arr star W U)];
                    arity := P; result := eqv (arr star W U) L f |}
          else None
      | None => None
      end
  | g_beta, d_sub qsd (d_ctx P [] (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd))))))) =>
      match read_fillers fsd with
      | Some fs =>
          let qs := sub_terms qsd in
          let ixL := lam_ix P E ms Θ tm θ v W c fsd in
          let n := len Θ in
          let U := all_phi E ms Θ tm θ fsd v in
          let L := former (phi (mk_phi g_lam p 0)) ixL (ids p) in
          let legs := upto (S j) (fun t => leg_phi E ms Θ tm θ fsd t v) n in
          let args := beta_args (sub_terms (compose θ v)) W U L legs (firstn n (sub_terms c)) in
          let βs := beta_arrows fs Θ qs args (fun t => former (phi (mk_phi g_beta p t)) ix (ids (len P))) j in
          if phi_ok ms Θ tm θ fs && hi_ok fs Θ qs && deep_sub qsd && t_pure fs Θ qs && Nat.ltb j n
             && Nat.eqb p (len P) && Nat.eqb (sub_len v) (len E) && Nat.eqb (sub_len c) (ncomp fs Θ tm) then
            match as_eqv (subst_ty (t_cell fs Θ qs j) (args βs)) with
            | Some T =>
                Some {| premises := [is_ctx P; is_tm P L (arr star W U)] ++ pc_premise fs Θ qs ++
                                    [is_ctx (beta_ext fs Θ qs args P (S j))];
                        arity := P; result := T |}
            | None => None
            end
          else None
      | None => None
      end
  | _, _ => phi_rows b ix
  end.

(* ⊤, the limit of the empty diagram over the empty declaration *)
Definition top_tm : Tm K := all_phi empty [] empty [] sub_empty d_nil sub_empty.
End BrepPhi.
