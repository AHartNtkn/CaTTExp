(* The first or last structure of a signature, with naturality by contraction
   (spec/kernel-summary.md §6; notes/morphisms-by-contraction.md §2), as rows of a
   table in the kernel without marks. One family of rows for both directions: the
   signature, the structures and the type of a morphism are shared, and the
   direction is a parameter of the name.

     (form)     U_i : ⋆ for each sort i,   υ : Σ[U]
     (lift)     σ : Σ[A]   ⟹   [σ] : υ → σ (first)   or   [σ] : σ → υ (last), a morphism
     (unit)     [υ] ≡ 1
     (nat)      p : C[σ, 1_σ]   ⟹   p⟨h⟩ : C
     (nat-β)    p⟨1_σ⟩ ≡ p

   A signature is an index context `d_ctx E []` whose first q entries are
   parameters (Γ), as in Core/Brep.v. The fragment encoded here: the entries
   after q are
     - carriers X : ⋆,
     - operations d : S → T with one source,
     - cells r : u → v and r : u ≡ v between maps S → T,
     - cells G : r → r′ and G : r ≡ r′ between such cells,
   where each of S and T is a carrier or an object over Γ, and the ends u, v, r,
   r′ are any terms: nothing reads them.
     - first: every target is a carrier, or the index displays a base
       t : E over Γ, `d_ctx E [] (d_sub t d_nil)`, and then targets may also be
       over Γ. With a base the rows read E followed by the entries of
       ! : σ → t (`based`), so structures come with ! and morphisms are over t.
     - last: the one source is a carrier, the linear case with one input.

   Morphisms. (nat) and (nat-β) are over the context of (nat), Γ, σ, τ, h, a
   generic morphism h : σ → τ of structures of E. Their index displays C:
   `d_ctx E [] (d_ty C d_nil)`. The side condition is a syntactic scan: the
   bottom source of C is over Γ, σ, and its bottom target is a carrier of τ or
   over Γ, σ. No other target is accepted, so a target that flips polarity
   (notes/kernel-combination-attack.md §10, as C := (⊤ ▸ B\A)) is refused.
   A morphism h : σ → τ has a map h_X at each carrier and at each other entry e
   one cell of type ≡
       h_e : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e
   where ⟨h⟩ is (nat) over the prefix of the signature before e at
   C_e := the type of S(h) ; τ_e, and S(1) is the literal substitution of 1_σ:
   1 at a carrier, nothing over Γ. S(h) ; – is composition at an operation and
   the whiskering ◃ (a coherence of Core/Contract.v) at a cell. So C_e is
   S(A) → T(B) at an operation, S(h) ; u[τ] → S(h) ; v[τ] at a cell r : u → v,
   and S(h) ◃ r[τ] ⇛ S(h) ◃ r′[τ] at a cell G : r ⇛ r′. The identity 1_σ is 1
   at carriers and the (nat-β) cell at e. Everything recurses on the length of
   the signature only, and no end is moved. h is always a morphism, never a
   cell between morphisms (F1 of notes/kernel-combination-attack.md). The two
   direction flags of the names of (nat) and (nat-β) are one name: the rows
   ask for `first`.

   Every row's result is checked as a type (Typing.v, `given`), so the examples
   also check that each C_e is the type of (nat) at the prefix.

   Not yet here: cells of dimension 4 and more, multimap entries (several
   sources, exactly one linear for last), sources and targets other than X and
   K (μΔ′, ∀Δ′, so limits and cotensors; the linear N ×_P X), the grpd_k datum
   on a carrier of a last signature, opaque definitions as carriers or sources,
   (unit) by contraction (notes/morphisms-by-contraction.md §8), structures in
   multimaps and (shape), operations with no source, stability under
   substitution in Γ, and the derived results (the old nat_c(h) at a map, as in
   the note §3.1, nat_d(h) ≡ h_d, uniqueness). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep.
From CaTTExp Require Export Core.StructureNames.
Import ListNotations.

Section Structures.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K).
(* A source or target of an operation: a sort, or an object over the parameters *)
Inductive part := p_sort (k : nat) | p_const.
Definition classify q (E : Ctx K) (t : Tm K) : option part :=
  match t with
  | var j => if sort_at q E j then Some (p_sort j) else if Nat.ltb j q then Some p_const else None
  | _ => if uses_from q t then None else Some p_const
  end.


Definition ends_ok (first : bool) q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr, classify q E Tg with
  | Some cs, Some ct => match (if first then ct else cs) with p_sort _ => true | p_const => false end
  | _, _ => false
  end.
(* (nat) is for every signature of the fragment *)
Definition covariant_ends q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr, classify q E Tg with Some _, Some _ => true | _, _ => false end.
(* The entries: carriers, operations S → T, and cells of any dimension over maps
   S → T, with ends that are any terms. A cell's type is a tower over S → T: its
   levels (d, u, v), lowest first, each u, v : the level below, of type → (d) or ≡. *)
Inductive cshape := c_sort | c_op (Sr Tg : Tm K) | c_cells (ds : list (bool * Tm K * Tm K)) (Sr Tg : Tm K).
Fixpoint tower (A : Ty K) : option (list (bool * Tm K * Tm K) * Tm K * Tm K) :=
  match A with
  | arr star Sr Tg => Some ([], Sr, Tg)
  | arr B u v => option_map (fun '(ds, Sr, Tg) => (ds ++ [(true, u, v)], Sr, Tg)) (tower B)
  | eqv B u v => option_map (fun '(ds, Sr, Tg) => (ds ++ [(false, u, v)], Sr, Tg)) (tower B)
  | _ => None
  end.
Definition cshape_of (A : Ty K) : option cshape :=
  match A with
  | star => Some c_sort
  | _ => match tower A with
      | Some ([], Sr, Tg) => Some (c_op Sr Tg)
      | Some (ds, Sr, Tg) => Some (c_cells ds Sr Tg)
      | None => None end
  end.
Definition entry_ok (first : bool) q (E : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => ends_ok first q E Sr Tg
  | None => false
  end.
Definition signature (first : bool) q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => entry_ok first q E A | None => false end)
                                (seq q (len E - q)).
Definition covariant_entry q (E : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => covariant_ends q E Sr Tg
  | None => false
  end.
Definition any_signature q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => covariant_entry q E A | None => false end)
                                (seq q (len E - q)).

Definition sort_entry q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
Definition op_entry q (E : Ctx K) d :=
  Nat.leb q d && match lookup E d with Some star | None => false | Some _ => true end.

(* The universal structure, over the parameters *)
Definition gen_term first q (ix : Data K) (E : Ctx K) j : Tm K :=
  match lookup E j with
  | Some star => at_head st s_form first q j ix (ids q)
  | _ => at_head st s_gen first q j ix (ids q)
  end.
Definition gen_sub first q (ix : Data K) (E : Ctx K) : Sub K :=
  fold_left (fun s j => sub_extend s (gen_term first q ix E j)) (seq q (len E - q)) (ids q).


(* S(h) ; g at an operation g : Sa → Tb, with hS the map at S if S is a carrier *)
Definition pre (Sa Sb : Tm K) (hS : option (Tm K)) (Tb g : Tm K) : Tm K :=
  match hS with Some h => comp Sa Sb h Tb g | None => g end.
Definition hat q E (hmap : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with Some (p_sort k) => Some (hmap k) | _ => None end.
Definition rel (dir : bool) (B : Ty K) (a b : Tm K) : Ty K := if dir then arr B a b else eqv B a b.
Definition obs2 (x y : nat) : Ty K := arr star (var x) (var y).
Definition cx (As : list (Ty K)) : Ctx K := fold_left extend As empty.
Definition sb (ts : list (Tm K)) : Sub K := fold_left sub_extend ts sub_empty.
(* x y : ⋆, f g : x → y, al : f ⇒ g, z : ⋆, h : y → z  ⊢  f ; h ⇒ g ; h *)
Definition whiskR dir a b f g al c h : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; rel dir (obs2 0 1) (var 2) (var 3); star; obs2 1 5])
    (rel dir (obs2 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 6)) (comp (var 0) (var 1) (var 3) (var 5) (var 6)))
    (sb [a; b; f; g; al; c; h]).
(* w x : ⋆, h : w → x, y : ⋆, f g : x → y, al : f ⇒ g  ⊢  h ; f ⇒ h ; g *)
Definition whiskL dir w x h y f g al : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; obs2 1 3; rel dir (obs2 1 3) (var 4) (var 5)])
    (rel dir (obs2 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 4)) (comp (var 0) (var 1) (var 2) (var 3) (var 5)))
    (sb [w; x; h; y; f; g; al]).
(* Used by Core/ConeCells.v *)
(* x y : ⋆, a a' : x → y, ka : a ≡ a', b b' : x → y, kb : b ≡ b', m : a ⇒ b  ⊢  a' ⇒ b' *)
Definition mv dir x y a a' ka b b' kb m : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; eqv (obs2 0 1) (var 2) (var 3); obs2 0 1; obs2 0 1;
                 eqv (obs2 0 1) (var 5) (var 6); rel dir (obs2 0 1) (var 2) (var 5)])
    (rel dir (obs2 0 1) (var 3) (var 6)) (sb [x; y; a; a'; ka; b; b'; kb; m]).
(* Whiskering on the left at every dimension. With the directions dirs = d₁ … dₙ:
   w x : ⋆, h : w → x, y : ⋆, then for each level k a pair of the type T_{k−1}
   (T₀ = x → y, T_k = the pair at level k related by d_k), and the cell c : T_n;
   the result is h ◃ c, of type R_n, R₀ = w → y, R_k = h ◃ (pair k) related by d_k.
   At n = 1 this is whiskL. *)
Fixpoint wtys (dirs : list bool) (k : nat) : Ty K := match k with
  | 0 => obs2 1 3
  | S j => rel (nth j dirs true) (wtys dirs j) (var (4 + 2 * j)) (var (5 + 2 * j)) end.
Definition wctx (dirs : list bool) : Ctx K :=
  let n := length dirs in
  cx ([star; star; obs2 0 1; star] ++ flat_map (fun j => [wtys dirs j; wtys dirs j]) (seq 0 n) ++ [wtys dirs n]).
Fixpoint wlvl (dirs : list bool) (k : nat) : Ty K * (Tm K -> Tm K) := match k with
  | 0 => (obs2 0 3, fun t => comp (var 0) (var 1) (var 2) (var 3) t)
  | S j => let '(R, W) := wlvl dirs j in
      let R' := rel (nth j dirs true) R (W (var (4 + 2 * j))) (W (var (5 + 2 * j))) in
      (R', fun t => coh_ cell (wctx (firstn (S j) dirs)) R' (sb ([var 0; var 1; var 2; var 3] ++ map var (seq 4 (2 * S j)) ++ [t]))) end.
Definition whiskN (dirs : list bool) (w x h y : Tm K) (uvs : list (Tm K * Tm K)) (c : Tm K) : Tm K :=
  coh_ cell (wctx dirs) (fst (wlvl dirs (length dirs))) (sb ([w; x; h; y] ++ flat_map (fun '(u, v) => [u; v]) uvs ++ [c])).

Definition mk_row ps ar res : row K := {| premises := ps; arity := ar; result := res |}.

(* S(h) ; c for c : A[tgt], where A is the type of an entry of E and hm k is the map at
   the carrier k: composition at an operation, whiskering at a cell, nothing when the
   source is over Γ *)
Definition one (a : Tm K) : Tm K := unit_ star a.
Definition whisk q E (src tgt : Sub K) (hm : nat -> Tm K) (A : Ty K) (c : Tm K) : Tm K :=
  match cshape_of A with
  | Some (c_op Sr Tg) =>
      pre (subst_tm Sr src) (subst_tm Sr tgt) (hat q E hm Sr) (subst_tm Tg tgt) c
  | Some (c_cells ds Sr Tg) =>
      match hat q E hm Sr with
      | Some h => whiskN (map (fun '(d, _, _) => d) ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt)
                    (map (fun '(_, u, v) => (subst_tm u tgt, subst_tm v tgt)) ds) c
      | None => c
      end
  | _ => c
  end.
(* Its type C: the sources are over σ (src), the target over τ (tgt) *)
Definition ctype q E (src tgt : Sub K) (hm : nat -> Tm K) (A : Ty K) : Ty K :=
  let ends Sr Tg := (subst_tm Sr src, subst_tm Sr tgt, hat q E hm Sr, subst_tm Tg tgt) in
  match cshape_of A with
  | Some (c_op Sr Tg) => arr star (subst_tm Sr src) (subst_tm Tg tgt)
  | Some (c_cells ds Sr Tg) =>
      let '(Sa, Sb, hS, Tb) := ends Sr Tg in
      (* level by level: the type so far, the whiskering at it, and the levels done *)
      let fix go (done : list (bool * Tm K * Tm K)) (rest : list (bool * Tm K * Tm K)) (R : Ty K) (W : Tm K -> Tm K) : Ty K :=
        match rest with
        | [] => R
        | (d, u, v) :: rest =>
            let u' := subst_tm u tgt in let v' := subst_tm v tgt in
            let done := done ++ [(d, u', v')] in
            let W' := match hS with
              | Some h => fun x => whiskN (map (fun '(d, _, _) => d) done) Sa Sb h Tb (map (fun '(_, u, v) => (u, v)) done) x
              | None => fun x => x end in
            go done rest (rel d R (W u') (W v')) W' end in
      go [] ds (arr star Sa Tb) (pre Sa Sb hS Tb)
  | _ => star
  end.

(* The context of (nat) at the prefix of length j: Γ, σ, τ, h. σ's entry k is at level k,
   τ's at j + (k − q), h's at j + (j − q) + (k − q). *)
Definition tsub q j : Sub K := extend_sub (ids q) j (j - q).
Definition hv q j k : Tm K := var (j + (j - q) + (k - q)).
Definition nat_head q (E : Ctx K) e (A : Ty K) : Data K :=
  d_ctx (Brep.take e E) [] (d_ty (ctype q (Brep.take e E) (ids e) (tsub q e) (hv q e) A) d_nil).
(* The arguments of the head at the prefix before e, from a morphism src → tgt with maps
   hm and components hc, and p *)
Definition prefix_args q (E : Ctx K) e (src tgt : Sub K) (hm hc : nat -> Tm K) (p : Tm K) : Sub K :=
  let comp_at k := match lookup E k with Some star => hm k | _ => hc k end in
  sub_extend
    (fold_left (fun s k => sub_extend s (comp_at k)) (seq q (e - q))
      (fold_left (fun s k => sub_extend s (subst_tm (var k) tgt)) (seq q (e - q))
         (fold_left (fun s k => sub_extend s (subst_tm (var k) src)) (seq q (e - q)) (ids q))))
    p.
(* The type of the component at the entry e of A : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e *)
Definition comp_ty q (E : Ctx K) e (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Ty K :=
  let p := whisk q E src src (fun k => one (subst_tm (var k) src)) A (subst_tm (var e) src) in
  eqv (ctype q E src tgt hm A)
    (former (st (mk_st s_nat true q 0)) (nat_head q E e A) (prefix_args q E e src tgt hm hc p))
    (whisk q E src tgt hm A (subst_tm (var e) tgt)).
Definition mor_ty q (E : Ctx K) j k : Ty K :=
  match lookup E k with
  | Some star => arr star (var k) (var (j + (k - q)))
  | Some A => comp_ty q E k A (ids j) (tsub q j) (hv q j) (hv q j)
  | None => star
  end.
Definition ncx q (E : Ctx K) j : Ctx K :=
  let Ej := Brep.take j E in
  fold_left (fun G k => extend G (mor_ty q Ej j k)) (seq q (j - q)) (instantiate Ej q (ids q) Ej).
(* 1_σ: 1 at a carrier, the (nat-β) cell at another entry *)
Definition one_at q (E : Ctx K) k : Tm K :=
  match lookup E k with
  | Some star => one (var k)
  | Some A => former (st (mk_st s_nat_beta true q 0)) (nat_head q E k A)
                (sub_extend (ids k) (whisk q E (ids k) (ids k) (fun m => one (var m)) A (var k)))
  | None => var k
  end.
Definition one_sub q (E : Ctx K) j : Sub K :=
  fold_left (fun s k => sub_extend s (one_at q E k)) (seq q (j - q))
    (fold_left (fun s k => sub_extend s (var k)) (seq q (j - q)) (ids j)).

(* The cell of a morphism at an operation e : S → T in its usual form,
       σ_e ; T(h)  ≡  S(h) ; τ_e,
   derived from h_e by determination (spec/kernel-summary.md §6: p⟨h⟩ ≡ p ; T(h)). It is
   h_e moved along F : (S(1) ; σ_e)⟨h⟩ ≡ σ_e ; T(h), which is (nat) over the entries up to
   e at the type of F, given at 1_σ by (nat-β) and a unit coherence S(1) ; σ_e ≡ σ_e ; T(1). *)
Definition post (Sa Ta f Tb : Tm K) (hT : option (Tm K)) : Tm K :=
  match hT with Some h => comp Sa Ta f Tb h | None => f end.
(* x y : ⋆, a b c : x → y, α : a ≡ b, β : b ≡ c  ⊢  a ≡ c *)
Definition trans_eq x y a b c al be : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; obs2 0 1; eqv (obs2 0 1) (var 2) (var 3); eqv (obs2 0 1) (var 3) (var 4)])
    (eqv (obs2 0 1) (var 2) (var 4)) (sb [x; y; a; b; c; al; be]).
(* x y : ⋆, a b c : x → y, F : b ≡ a, L : b ≡ c  ⊢  a ≡ c *)
Definition back_eq x y a b c F L : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; obs2 0 1; eqv (obs2 0 1) (var 3) (var 2); eqv (obs2 0 1) (var 3) (var 4)])
    (eqv (obs2 0 1) (var 2) (var 4)) (sb [x; y; a; b; c; F; L]).
(* S(1) ; f ≡ f ; T(1) for f : S → T, by the sorts among S, T *)
Definition unit_swap (sS sT : bool) (Sr Tg f : Tm K) : Tm K :=
  let L (x y f : Tm K) := if sS then comp x x (one x) y f else f in
  let R (x y f : Tm K) := if sT then comp x y f y (one y) else f in
  if sS || sT then coh_ cell (cx [star; star; obs2 0 1]) (eqv (obs2 0 1) (L (var 0) (var 1) (var 2)) (R (var 0) (var 1) (var 2))) (sb [Sr; Tg; f])
  else refl_ cell (arr star Sr Tg) f.
Definition usual_index q (E : Ctx K) e (A : Ty K) : Data K :=
  let n := S e in let Ee := Brep.take n E in
  let p := whisk q Ee (ids n) (ids n) (fun k => one (var k)) A (var e) in
  match A with
  | arr star Sr Tg =>
      d_ctx Ee [] (d_ty (eqv (ctype q Ee (ids n) (tsub q n) (hv q n) A)
        (former (st (mk_st s_nat true q 0)) (nat_head q Ee e A) (prefix_args q Ee e (ids n) (tsub q n) (hv q n) (hv q n) p))
        (post Sr Tg (var e) (subst_tm Tg (tsub q n)) (hat q Ee (hv q n) Tg))) d_nil)
  | _ => d_nil
  end.
Definition usual_cell q (E : Ctx K) e (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  match A with
  | arr star Sr Tg =>
      let n := S e in let Ee := Brep.take n E in
      let p := whisk q Ee (ids n) (ids n) (fun k => one (var k)) A (var e) in
      let sS := match classify q E Sr with Some (p_sort _) => true | _ => false end in
      let sT := match classify q E Tg with Some (p_sort _) => true | _ => false end in
      let beta := former (st (mk_st s_nat_beta true q 0)) (nat_head q Ee e A) (sub_extend (ids e) p) in
      let p1 := former (st (mk_st s_nat true q 0)) (nat_head q Ee e A) (sub_extend (one_sub q Ee e) p) in
      let w := trans_eq Sr Tg p1 p (post Sr Tg (var e) Tg (if sT then Some (one Tg) else None)) beta (unit_swap sS sT Sr Tg (var e)) in
      let F := former (st (mk_st s_nat true q 0)) (usual_index q E e A) (prefix_args q Ee n src tgt hm hc (subst_tm w src)) in
      let Sa := subst_tm Sr src in let Tb := subst_tm Tg tgt in
      let a := post Sa (subst_tm Tg src) (subst_tm (var e) src) Tb (hat q E hm Tg) in
      let b := former (st (mk_st s_nat true q 0)) (nat_head q E e A)
                 (prefix_args q E e src tgt hm hc (whisk q E src src (fun k => one (subst_tm (var k) src)) A (subst_tm (var e) src))) in
      back_eq Sa Tb a b (whisk q E src tgt hm A (subst_tm (var e) tgt)) F (hc e)
  | _ => hc e
  end.
(* The target of C is covariant in B: the bottom source is over Γ, σ, and the bottom target
   is a carrier of τ or over Γ, σ *)
Fixpoint bottom_of (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | arr star s t | eqv star s t => Some (s, t)
  | arr B _ _ | eqv B _ _ => bottom_of B
  | _ => None
  end.
Definition c_covariant q (E : Ctx K) (C : Ty K) : bool :=
  let n := len E in
  match bottom_of C with
  | Some (s, t) =>
      negb (uses_from n s) &&
      (negb (uses_from n t) ||
       match t with var x => Nat.leb n x && Nat.ltb x (n + (n - q)) && sort_at q E (x - n + q) | _ => false end)
  | None => false
  end.

(* A first signature with its base t : E over Γ (spec/kernel-summary.md §6). A
   structure comes with a morphism ! : σ → t, and morphisms are over t; the
   entries of ! count as entries. So the signature that the rows read is E
   followed by the entries of ! : E → t: for a carrier X its map !_X : X → t_X,
   and for an operation or cell e its cell, as for the type of a morphism. Its
   targets may then be over Γ. *)
Definition bang q (E : Ctx K) k : Tm K := var (len E + (k - q)).
Definition bang_entry q (E : Ctx K) (t : Sub K) j : Ty K :=
  match lookup E j with
  | Some star => arr star (var j) (sub_lookup t j)
  | Some A => comp_ty q E j A (ids (len E)) t (bang q E) (bang q E)
  | None => star
  end.
Definition based q (E : Ctx K) (t : Sub K) : Ctx K :=
  fold_left (fun G j => extend G (bang_entry q E t j)) (seq q (len E - q)) E.
Definition base_ok q (E : Ctx K) (t : Sub K) : bool :=
  Nat.eqb (sub_len t) (len E) &&
  (forallb (fun j => match sub_lookup t j with var k => Nat.eqb j k | _ => false end) (seq 0 q) &&
   forallb (fun j => negb (uses_from q (sub_lookup t j))) (seq q (len E - q))).
(* The signature that the rows of a first or last structure read, if the index is one *)
Definition structure_sig first q (ix : Data K) : option (Ctx K) :=
  match ix with
  | d_ctx E [] d_nil => if signature first q E then Some E else None
  | d_ctx E [] (d_sub t d_nil) =>
      if first && (base_ok q E t && any_signature q (based q E t)) then Some (based q E t) else None
  | _ => None
  end.

Definition st_rows (b : st_name) (ix : Data K) : option (row K) :=
  let first := s_first b in let q := s_q b in let i := s_i b in
  match s_kind b, ix with
  | s_form, _ =>
      match structure_sig first q ix with
      | Some E => if sort_entry q E i then Some (mk_row [is_ctx E] (Brep.take q E) star) else None
      | None => None
      end
  | s_gen, _ =>
      match structure_sig first q ix with
      | Some E =>
          match lookup E i with
          | Some A => if op_entry q E i then
                        Some (mk_row [is_ctx E] (Brep.take q E) (subst_ty A (gen_sub first q ix E))) else None
          | None => None
          end
      | None => None
      end
  | s_lift, _ =>
      match structure_sig first q ix with
      | Some E =>
          let U := at_head st s_form first q i ix (ids q) in
          if sort_entry q E i then
            Some (mk_row [is_ctx E] E (if first then arr star U (var i) else arr star (var i) U)) else None
      | None => None
      end
  | s_lift_cell, _ =>
      match structure_sig first q ix with
      | Some E =>
          match lookup E i with
          | Some A =>
              let lift k := at_head st s_lift first q k ix (ids (len E)) in
              let lcell d := at_head st s_lift_cell first q d ix (ids (len E)) in
              let gs := gen_sub first q ix E in
              if op_entry q E i then
                Some (mk_row [is_ctx E] E
                        (if first then comp_ty q E i A gs (ids (len E)) lift lcell
                         else comp_ty q E i A (ids (len E)) gs lift lcell))
              else None
          | None => None
          end
      | None => None
      end
  | s_unit, _ =>
      match structure_sig first q ix with
      | Some E =>
          let U := at_head st s_form first q i ix (ids q) in
          if sort_entry q E i then
            Some (mk_row [is_ctx E] (Brep.take q E)
                    (eqv (arr star U U) (at_head st s_lift first q i ix (gen_sub first q ix E)) (one U)))
          else None
      | None => None
      end
  | s_nat, d_ctx E [] (d_ty C d_nil) =>
      if any_signature q E && (c_covariant q E C && (Nat.eqb i 0 && first)) then
        let n := len E in
        Some (mk_row [is_ctx E] (extend (ncx q E n) (subst_ty C (one_sub q E n))) C)
      else None
  | s_nat_beta, d_ctx E [] (d_ty C d_nil) =>
      if any_signature q E && (c_covariant q E C && (Nat.eqb i 0 && first)) then
        let n := len E in let C1 := subst_ty C (one_sub q E n) in
        Some (mk_row [is_ctx E] (extend E C1)
                (eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend (one_sub q E n) (var n))) (var n)))
      else None
  | _, _ => None
  end.
(* At an entry that is not an operation it is the cell of (lift) itself, and var 0 when the
   index is not a signature (no row answers there).
   The cell of (lift) at an operation in its usual form: υ_e ; T([σ]) ≡ S([σ]) ; σ_e (first)
   or σ_e ; T([σ]) ≡ S([σ]) ; υ_e (last), over the signature that the rows read *)
Definition usual_lift_cell first q i (ix : Data K) : Tm K :=
  match structure_sig first q ix with
  | Some E =>
      match lookup E i with
      | Some A =>
          let lift k := at_head st s_lift first q k ix (ids (len E)) in
          let lcell d := at_head st s_lift_cell first q d ix (ids (len E)) in
          let gs := gen_sub first q ix E in
          if first then usual_cell q E i A gs (ids (len E)) lift lcell else usual_cell q E i A (ids (len E)) gs lift lcell
      | None => var 0
      end
  | None => var 0
  end.
Definition usual_lift_cell_at first q i (ix : Data K) (s : Sub K) : Tm K := subst_tm (usual_lift_cell first q i ix) s.
End Structures.
