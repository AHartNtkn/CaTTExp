From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Kernel.Rules DesHeads GrayMarks Kernel.Brep Kernel.Cones
  PastingCheck Naturality.Cylinder Naturality.DimOne Naturality.TopFillerCore.
Import ListNotations.

(* BREP at a general cone target Φ = (Θ, θ) (spec 09 §9.3, BREP-form,
   BREP-leg, BREP-intro), as closed heads beside Kernel/Brep.v's Φ = X_i.

   Index of ∀ and of the legs:  d_ctx E ms (d_ctx Θ tm (d_sub θ fs)),
   where E is a declaration with q parameters (as in Kernel/Brep.v), Θ a
   closed diagram context, θ a substitution from Θ into E, and fs the
   fillers of Θ's composite boundaries, encoded as a list of
   d_ctx Q [] (d_ty B (d_tm Π ...)) ending in d_nil.
   Index of Λ: d_ctx P ns (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub υ
   (d_tm W (d_sub c fs)))))), with W item 0 and the cone c a substitution.

   Φ(W) over a context D is phi_ext: D followed by the cone's components,
   Θ's variables sent to θ and the apex to W. Every head carries the cone
   context it uses as a premise (β and Λ on cells through the typing
   premise of Λ or ∀, which carries it), so the kernel checks each cone
   (Kernel/Cones.v). The rest of the index is judged by the premises of ∀: Θ,
   the map θ : Θ → E, and the table of fillers by premise (FIL) of spec §5.4.2
   (table_ok and table_premises). The legs are sibling heads, one per entry j of Θ
   (rocq-kernel-design.md §4, results with several parts).

   Restrictions against the spec, all of which only remove instances: θ sends
   each object of Θ to a sort variable of Δ or to a term free of Δ (the spec
   allows any `lim` object); Θ, the fillers and the cone are former-free
   (phi_decl); of Θ's marks only inv on entries of positive dimension is
   accepted, and any other mark refuses the head (theta_ok, partially lax
   limits). Λ and Λ on cells ask the given cone, or cell of cones, to be inv
   at the marked entries. Every rule is a
   Brep.plain_rule, whose last premise is that the result is well formed.

   β (BREP-β) is here for every Θ of dimension at most 1, and for higher Θ
   that is a pasting context whose cylinder needs no filler that
   TopFillerCore.v does not have or builds from an opposite (checked,
   BrepPhiHigher.v: the 2-cell, two 2-cells composable along an arrow, and
   the cylinder at D³; no β is built at D³ yet); its index is d_sub qs (Λ's index), where qs are
   the boundary corrections of the precomposite at the entries of dimension
   ≥ 2 (empty for dimension ≤ 1). Λ on cells is here for the same Θ as β,
   with index d_sub qs (its index) and the same corrections, used at f and at
   g (tested at the 2-cell diagram with generic cells of cones,
   Kernel/BrepPhiHigherCells.v, a slow check). Both are cylinders of the cone
   context (below). Not here yet: β and Λ on cells for higher Θ
   that is not pasting (composite boundaries or loops, where a datum is not
   fixed by its chains), Λ on cells' comparison Λα ▹ π ⇛ α (a cylinder of a
   cylinder), Λ on cells at higher levels (W ⊗ Dᵏ), Φ(h), the cells u and w. (LAM-inv) at a general
   Φ is not here: Λ on cells is never `inv` (it is not a lift, since α is a
   has_sub and lifts read only has_item premises). ⊤ = ∀ at E = Θ = [] is `top_tm` below, with `to_top_tm`. *)

Inductive phi_kind := g_all | g_leg | g_lam | g_lam_cell | g_beta.

Record phi_name := mk_phi { g_kind : phi_kind; g_p : nat; g_q : nat; g_j : nat }.

Definition phi_kind_number k :=
  match k with g_all => 0 | g_leg => 1 | g_lam => 2 | g_lam_cell => 3 | g_beta => 4 end.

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
Context {K : Type} (phi : phi_name -> K) (eqbK : K -> K -> bool).

Fixpoint read_fillers (d : Data K) : option (fillers (K:=K)) :=
  match d with
  | d_nil => Some []
  | d_ctx Q _ (d_ty B (d_tm Π rest)) =>
      option_map (fun fs => (Q, B, Π) :: fs) (read_fillers rest)
  | _ => None
  end.

(* The components of Cone(Θ; c), as types over Cone(Θ; c). *)
Definition cone_entry (fs : fillers) (Θ : Ctx K) j : Ty K :=
  match lookup (cone_ctx eqbK fs Θ) (S (len Θ + j)) with Some T => T | None => star end.

Fixpoint sub_terms (s : Sub K) : list (Tm K) :=
  match s with sub_empty => [] | sub_extend r t => sub_terms r ++ [t] end.

Fixpoint sub_of_list (ts : list (Tm K)) (acc : Sub K) : Sub K :=
  match ts with [] => acc | t :: rest => sub_of_list rest (sub_extend acc t) end.

(* Φ(W) over D: D, then the components, with θ' : Θ → D and apex W over D. *)
Definition phi_sub (Θ : Ctx K) (θ' : Sub K) (W : Tm K) (ps : list (Tm K)) : Sub K :=
  sub_of_list ps (sub_extend θ' W).

Fixpoint phi_ext_from (fs : fillers) (Θ : Ctx K) (θ' : Sub K) (W : Tm K) (D : Ctx K) (j fuel : nat)
  : Ctx K :=
  match fuel with
  | 0 => D
  | S fuel' =>
      let ps := map (fun j' => var (len D - j + j')) (seq 0 (len Θ)) in
      phi_ext_from fs Θ θ' W (extend D (subst_ty (cone_entry fs Θ j) (phi_sub Θ θ' W ps)))
        (S j) fuel'
  end.

Definition phi_ext fs Θ θ' W D := phi_ext_from fs Θ θ' W D 0 (len Θ).

(* Θ, its fillers and so its cone context contain no former, so that
   unfolding opaque definitions leaves them as they are (the obligation
   `natural`). This is a restriction: a diagram or filler that uses (DES)
   inverses is not accepted yet. *)
Fixpoint pure_tm (t : Tm K) : bool :=
  match t with
  | var _ => true
  | coh G A s => pure_ctx G && pure_ty A && pure_sub s
  | _ => false
  end
with pure_ty (A : Ty K) : bool :=
  match A with star => true | arr B t u => pure_ty B && pure_tm t && pure_tm u end
with pure_ctx (G : Ctx K) : bool :=
  match G with empty => true | extend G A => pure_ctx G && pure_ty A end
with pure_sub (s : Sub K) : bool :=
  match s with sub_empty => true | sub_extend s t => pure_sub s && pure_tm t end.

Definition pure_fillers (fs : fillers (K:=K)) :=
  forallb (fun '(Q, B, Π) => pure_ctx Q && pure_ty B && pure_tm Π) fs.

(* The table of fillers (premise (FIL) of spec §5.4.2): the entries are built from
   variables and coherences only (clause 2), and the keys are exactly the heads that
   occur, each once (clauses 3 and 4). That the entries' cone contexts and types have no
   former either is computed for the obligation `natural`. *)
Definition table_ok (Θ : Ctx K) (fs : fillers) : bool :=
  pure_fillers fs && exact_keys eqbK Θ fs &&
  forallb (fun '(Q, B, _) => pure_ctx (cone_ctx eqbK fs Q) && pure_ty (filler_ty eqbK fs Q B)) fs.

(* Clause 1 of (FIL), as premises of the former ∀: each key is a coherence, and
   each entry has the type of the cone at it. Every other head of this file has
   a premise that contains the ∀ of its index, so it need not ask again. *)
Definition entry_premises (fs : fillers) (f : Ctx K * Ty K * Tm K) : list (premise K) :=
  let '(Q, B, Π) := f in
  let id := id_sub_n K (len Q) in
  [has_tm Q [] (coh Q B id) (subst_ty B id) [];
   has_ctx (cone_ctx eqbK fs Q) []; has_tm (cone_ctx eqbK fs Q) [] Π (filler_ty eqbK fs Q B) []].
Definition table_premises (fs : fillers) : list (premise K) := flat_map (entry_premises fs) fs.

(* θ sends objects of Θ to sorts or to objects free of Δ (spec: lim over Δ). *)
Fixpoint target_ok q (E : Ctx K) (Θ : Ctx K) (θ : Sub K) : bool :=
  match Θ, θ with
  | empty, sub_empty => true
  | extend Θ' A, sub_extend θ' t =>
      target_ok q E Θ' θ' &&
      match A with
      | star => sort_var q E t || negb (uses_from q t)
      | _ => true
      end
  | _, _ => false
  end.

Definition phi_decl q (E : Ctx K) ms (Θ : Ctx K) (θ : Sub K) (fs : fillers) :=
  positive eqbK q E ms && Nat.eqb (sub_len K θ) (len Θ) && target_ok q E Θ θ && pure_ctx Θ && table_ok Θ fs
  && pure_ctx (cone_ctx eqbK fs Θ).

(* β at a general Φ (BREP-β): the cell of cones π ∘ Λc ⇛ c, one component
   per entry of Θ, as the cylinder of Cone(Θ; c) with the components selected
   and Θ and the apex fixed (Naturality/Cylinder.v). The minus end is the
   precomposite of the universal cone with Λc. Its component at an object t is
   Λc ∗₀ π_t, at an arrow (Λc ∗₀ π_t) ∗₁ assoc. For Θ of dimension at most 1
   the cylinder's fillers are Naturality/DimOne.v's k1. For higher Θ they are
   Naturality/TopFillerCore.v's family (with no opposites, so a filler that
   needs one is junk and the rule refuses), and the components of the
   precomposite at entries of dimension ≥ 2 are boundary corrections, found by
   relative coherence (spec §5.4.2), which come from the index (hi_ok below). *)
Definition low_dim (Θ : Ctx K) : bool :=
  forallb (fun A => match A with star => true | arr star (var _) (var _) => true | _ => false end)
    (ctx_list Θ).

Definition sel_cone (n : nat) : Sel := repeat false (S n) ++ repeat true n.
Definition beta_filler (Θ : Ctx K) : filler (K:=K) :=
  if low_dim Θ then k1 else top_filler eqbK (fun _ => junk) (S (S (len Θ))).
Definition beta_cyl (fs : fillers) (Θ : Ctx K) : Ctx K :=
  cyl_ctx (beta_filler Θ) (cone_ctx eqbK fs Θ) (sel_cone (len Θ)).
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

(* Entries of dimension ≥ 2, whose precomposite components are data. *)
Definition is_hi (A : Ty K) : bool := match A with arr (arr _ _ _) _ _ => true | _ => false end.
Definition hi_index (Θ : Ctx K) (t : nat) : nat := length (filter is_hi (firstn t (ctx_list Θ))).

(* The precomposite over PC(Θ) (Kernel/Cones.v's precomp_ctx: Θ, c at n, p_t
   at n+1+t, c′ at 2n+1, f : c′ → c at 2n+2), component t of positive
   dimension: (f ∗₀ p_t) ∗₁ assoc at an arrow, the next datum otherwise. *)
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

(* A datum q_t must be a correction of f ∗₀ p_t: the only variable of its
   dimension in it is p_t. Then, Θ being a pasting context, its strict image
   in the free category on PC(Θ) is fixed by its type: PC(Θ) is Cone(Θ; c),
   the join of a point with Θ, with D¹ (c′ → c) glued at c; that is a closed
   subcomplex of the join D¹ ⋆ Θ, so strong Steiner, where a cell is fixed by
   its chains and its boundary. The top chain of a pure datum is k·p_t, and
   its boundary forces k = 1. So any two such data are joined by relative
   coherence (spec §5.1). Without the condition, a component could be a
   composite of other components with the same type: one dimension down,
   q_f ∗₁ (q_x ∗₀ α) has the type of q_g; for Θ = D³ with γ : α ⇛ α′, a
   composite of q_α with q_x ∗₀ γ would stand in for q_α′. *)
Definition corrects (fs : fillers) (Θ : Ctx K) (q : Tm K) (t : nat) : bool :=
  let n := len Θ in
  let C := precomp_ctx eqbK fs Θ in
  let d := match lookup C (n + 1 + t) with Some A => dim K A | None => 0 end in
  existsb (Nat.eqb (n + 1 + t)) (fv_tm K q) &&
  forallb (fun i => negb (Nat.eqb (match lookup C i with Some A => dim K A | None => 0 end) d) || Nat.eqb i (n + 1 + t))
    (fv_tm K q).
Definition hi_ok (fs : fillers) (Θ : Ctx K) (qs : list (Tm K)) : bool :=
  if low_dim Θ then Nat.eqb (length qs) 0
  else check_pasting eqbK Θ && Nat.eqb (length qs) (length (filter is_hi (ctx_list Θ))) &&
       pure_ctx (precomp_ctx eqbK fs Θ) && pure_sub (precomp_sub eqbK fs Θ (pc_list fs Θ qs)) &&
       forallb (fun t => if is_hi (match lookup Θ t with Some A => A | None => star end)
                         then corrects fs Θ (nth (hi_index Θ t) qs (var 0)) t else true) (seq 0 (len Θ)).
(* For higher Θ, the premise that the corrections make a cone over PC(Θ). *)
Definition pc_premise (fs : fillers) (Θ : Ctx K) (qs : list (Tm K)) : list (premise K) :=
  if low_dim Θ then []
  else [has_sub (precomp_ctx eqbK fs Θ) [] (precomp_sub eqbK fs Θ (pc_list fs Θ qs)) (cone_ctx eqbK fs Θ) []].

(* β is computed as a template over variables, then substituted: levels
   0..n−1 are θ', n is W, n+1 is U, n+2 is L : W → U, n+3+t the leg π_t,
   2n+3+t the component c_t of the given cone, 3n+3+t the cell of
   component t. The template has no former (a computed check), so that
   unfolding acts on the substitution only. *)
Section Template.
Context (fs : fillers (K:=K)) (Θ : Ctx K) (qs : list (Tm K)).
Local Notation n := (len Θ).

Definition t_legty (t : nat) : Ty K :=
  subst_ty (cone_entry fs Θ t)
    (sub_of_list (map (fun t' => var (n + 3 + t')) (seq 0 n)) (sub_extend (id_sub_n K n) (var (n + 1)))).

(* component t of π ∘ L: L ∗₀ π_t at an object, (L ∗₀ π_t) ∗₁ assoc at an arrow *)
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
      subst_tm K (nth (hi_index Θ t) qs (var 0))
        (subs_of (map var (seq 0 n) ++ [var (n + 1)] ++ map (fun t' => var (n + 3 + t')) (seq 0 n) ++ [var n; L]))
  | _ => whisker 0 0 TL L (t_legty t) (leg t)
  end.

Definition t_minus := t_minus_at (n + 2).

(* the arguments of the cylinder: θ', W, then per component its minus end,
   its plus end and its cell *)
Definition t_cyl_sub_with (plus : nat -> Tm K) : Sub K :=
  subs_of (map var (seq 0 (S n)) ++
    flat_map (fun t => [t_minus t; plus t; var (3 * n + 3 + t)]) (seq 0 n)).

(* the type of the cell of component t: for β the plus end is the given cone
   (levels 2n+3+t); for Λ on cells it is π ∘ L′, with L′ at level 4n+3 *)
Definition t_cell_with plus (t : nat) : Ty K := subst_ty (cyl_entry fs Θ (n + 3 + 3 * t)) (t_cyl_sub_with plus).
Definition t_cell := t_cell_with (fun t => var (2 * n + 3 + t)).
Definition t_cell2 := t_cell_with (t_minus_at (4 * n + 3)).

Definition t_pure : bool := forallb (fun t => pure_ty (t_cell t)) (seq 0 n).
Definition t_pure2 : bool := forallb (fun t => pure_ty (t_cell2 t)) (seq 0 n).
End Template.

(* The actual arguments: θs, W, U, L, the legs, the cone, the cells. *)
Definition beta_args (θs : list (Tm K)) (W U L : Tm K) (legs cs ups : list (Tm K)) : Sub K :=
  subs_of (θs ++ [W; U; L] ++ legs ++ cs ++ ups).

(* D followed by the n cells, the ends fixed *)
Fixpoint beta_ext_from (cell : nat -> Ty K) n (args : list (Tm K) -> Sub K) (D : Ctx K) (t fuel : nat) : Ctx K :=
  match fuel with
  | 0 => D
  | S fuel' =>
      let ups := map (fun t' => var (len D - t + t')) (seq 0 n) in
      beta_ext_from cell n args (extend D (subst_ty (cell t) (args ups))) (S t) fuel'
  end.
Definition beta_ext fs Θ qs args D m := beta_ext_from (t_cell fs Θ qs) (len Θ) args D 0 m.

(* The first j of n heads, padded: entries at or after j are never read by
   the types that use the list, and leaving them out keeps every premise
   within the head's rank (Kernel/Fuel.v). *)
Definition upto (j : nat) (f : nat -> Tm K) (n : nat) : list (Tm K) :=
  map (fun t => if Nat.ltb t j then f t else var 0) (seq 0 n).
Definition cell_ext fs Θ qs args D := beta_ext_from (t_cell2 fs Θ qs) (len Θ) args D 0 (len Θ).

(* Λ on cells: θs, W, U, f, the legs, n unused slots, the cells, g *)
Definition lam_cell_args (θs : list (Tm K)) (W U f g : Tm K) (legs ups : list (Tm K)) : Sub K :=
  subs_of (θs ++ [W; U; f] ++ legs ++ repeat W (length legs) ++ ups ++ [g]).

Definition all_phi E ms Θ tm θ fsd q (s : Sub K) : Tm K :=
  former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ tm (d_sub θ fsd))) s.
Definition leg_phi E ms Θ tm θ fsd q j (s : Sub K) : Tm K :=
  former (phi (mk_phi g_leg 0 q j)) (d_ctx E ms (d_ctx Θ tm (d_sub θ fsd))) s.

(* Marks on Θ give partially lax limits: the cone component over an entry of
   Θ marked inv is inv (spec 09 §9.3, `lim` includes lax and partially lax
   limits). Only inv marks on entries of positive dimension are accepted;
   theta_ok refuses any other. In a
   cone context starting at level o, component t is at o + t. *)
Definition theta_ok (Θ : Ctx K) (tm : marks) : bool :=
  forallb (fun e => match snd e with
                    | inv => match lookup Θ (fst e) with Some (arr _ _ _) => true | _ => false end
                    | _ => false end) tm.
Definition cone_marks (o : nat) (tm : marks) : marks := map (fun e => (o + fst e, snd e)) tm.
(* ds ++ ks, and ds itself when ks is empty *)
Definition marks_then (ds ks : marks) : marks := match ks with [] => ds | _ => ds ++ ks end.
Definition leg_verdict (tm : marks) (j : nat) : verdict :=
  if existsb (fun e => Nat.eqb (fst e) j) tm then inv_verdict else no_verdict.

Definition phi_rule (b : phi_name) (ix : Data K) : option (rule K) :=
  let q := g_q b in let p := g_p b in let j := g_j b in
  match g_kind b, ix with
  | g_all, d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          if phi_decl q E ms Θ θ fs && theta_ok Θ tm then
            Some (plain_rule q (take q E) (below q ms) star
                    ([has_ctx E ms; has_ctx Θ tm; has_sub E ms θ Θ [];
                      has_ctx (phi_ext fs Θ θ (var (len E)) (extend E star)) (marks_then ms (cone_marks (S (len E)) tm))]
                     ++ table_premises fs)
                    no_verdict false)
          else None
      | None => None
      end
  | g_leg, d_ctx E ms (d_ctx Θ tm (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          if phi_decl q E ms Θ θ fs && theta_ok Θ tm && Nat.ltb j (len Θ) then
            let U := all_phi E ms Θ tm θ fsd q (id_sub_n K q) in
            let legs := upto j (fun j' => leg_phi E ms Θ tm θ fsd q j' (id_sub_n K (len E))) (len Θ) in
            let T := subst_ty (cone_entry fs Θ j) (phi_sub Θ θ U legs) in
            Some (plain_rule q E ms T
                    [has_ctx E ms; has_tm E ms U star []; has_ctx (phi_ext fs Θ θ U E) (marks_then ms (cone_marks (len E) tm))] (leg_verdict tm j) false)
          else None
      | None => None
      end
  | g_lam, d_ctx P ns (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))) =>
      match read_fillers fsd with
      | Some fs =>
          let D := instantiate P q v E in
          let ds := ns ++ shift_marks p q ms in
          let θ' := compose K θ (model P q v E) in
          let U := former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ tm (d_sub θ fsd))) v in
          let F := phi_ext fs Θ θ' W D in
          if phi_decl q E ms Θ θ fs && theta_ok Θ tm && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q
             && Nat.eqb (sub_len K c) (len Θ) then
            Some (plain_rule p P ns (arr star W U)
                    [has_ctx P ns; has_tm P ns U star []; has_item P ns 0 star [] false;
                     has_ctx F (marks_then ds (cone_marks (len D) tm));
                     has_sub D ds (sub_of_list (sub_terms c) (id_sub_n K (len D))) F (cone_marks (len D) tm)]
                    no_verdict false)
          else None
      | None => None
      end
  (* Λ on cells. The name's g_j must be len Θ (checked), so that its rank, a
     function of the name, exceeds every leg's (Kernel/BrepPhiFuel.v). *)
  | g_lam_cell, d_sub qsd (d_ctx P ns (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_tm f (d_tm g (d_sub a fsd))))))))) =>
      match read_fillers fsd with
      | Some fs =>
          let qs := sub_terms qsd in
          let n := len Θ in
          let D := instantiate P q v E in
          let ds := ns ++ shift_marks p q ms in
          let md := model P q v E in
          let U := former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ tm (d_sub θ fsd))) v in
          let legs := upto n (fun t => leg_phi E ms Θ tm θ fsd q t md) n in
          let args := lam_cell_args (sub_terms (compose K θ md)) W U f g legs in
          if phi_decl q E ms Θ θ fs && theta_ok Θ tm && hi_ok fs Θ qs && pure_sub qsd && t_pure2 fs Θ qs && Nat.eqb p (len P)
             && Nat.eqb (sub_len K v) q && Nat.eqb (sub_len K a) n && Nat.eqb j n then
            Some (plain_rule p P ns (arr (arr star W U) f g)
                    ([has_ctx P ns; has_tm P ns U star []; has_item P ns 0 star [] false;
                     has_item P ns 1 (arr star W U) [] false; has_item P ns 2 (arr star W U) [] false]
                     ++ pc_premise fs Θ qs ++
                     [has_sub D ds (sub_of_list (sub_terms a) (id_sub_n K (len D))) (cell_ext fs Θ qs args D) (cone_marks (len D) tm)])
                    no_verdict false)
          else None
      | None => None
      end
  | g_beta, d_sub qsd (d_ctx P ns (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd))))))) =>
      match read_fillers fsd with
      | Some fs =>
          let qs := sub_terms qsd in
          let ixL := d_ctx P ns (d_ctx E ms (d_ctx Θ tm (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))) in
          let n := len Θ in
          let D := instantiate P q v E in
          let ds := ns ++ shift_marks p q ms in
          let md := model P q v E in
          let U := former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ tm (d_sub θ fsd))) v in
          let L := former (phi (mk_phi g_lam p q 0)) ixL (id_sub_n K p) in
          let legs := upto (S j) (fun t => leg_phi E ms Θ tm θ fsd q t md) n in
          let args := beta_args (sub_terms (compose K θ md)) W U L legs (sub_terms c) in
          let βs := upto j (fun t => former (phi (mk_phi g_beta p q t)) ix (id_sub_n K (len D))) n in
          if phi_decl q E ms Θ θ fs && theta_ok Θ tm && hi_ok fs Θ qs && pure_sub qsd && t_pure fs Θ qs && Nat.ltb j n && Nat.eqb p (len P)
             && Nat.eqb (sub_len K v) q && Nat.eqb (sub_len K c) n then
            Some (plain_rule p D ds (subst_ty (t_cell fs Θ qs j) (args βs))
                    ([has_ctx P ns; has_tm P ns L (arr star W U) []] ++ pc_premise fs Θ qs ++
                     [has_ctx (beta_ext fs Θ qs args D (S j)) ds]) inv_verdict false)
          else None
      | None => None
      end
  | _, _ => None
  end.

(* ⊤, the limit of the empty diagram over the empty declaration, and the map
   to it from an object W of a parameter context P with marks ns. *)
Definition top_tm : Tm K := all_phi empty [] empty [] sub_empty d_nil 0 sub_empty.
Definition to_top_tm (P : Ctx K) ns (W : Tm K) : Tm K :=
  former (phi (mk_phi g_lam (len P) 0 0))
    (d_ctx P ns (d_ctx empty [] (d_ctx empty [] (d_sub sub_empty (d_sub sub_empty (d_tm W (d_sub sub_empty d_nil)))))))
    (id_sub_n K (len P)).

End BrepPhi.
