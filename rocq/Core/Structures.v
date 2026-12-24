(* The first or last structure of a signature, with naturality by contraction
   (spec/kernel-summary.md §6; notes/morphisms-by-contraction.md §2), as rows of a
   table in the kernel without marks. One family of rows for both directions: the
   signature, the structures and the type of a morphism are shared, and the
   direction is a parameter of the name.

     (form)     U_i : ⋆ for each sort i,   υ : Σ[U]
     (lift)     σ : Σ[A]   ⟹   [σ] : υ → σ (first)   or   [σ] : σ → υ (last), a morphism
     (unit)     p : C[[τ]]      ⟹   p⦃h⦄ : C          h : υ → τ (first) or τ → υ (last)
     (unit-β)   p⦃[τ]⦄ ≡ p
     (nat)      p : C[σ, 1_σ]   ⟹   p⟨h⟩ : C
     (nat-β)    p⟨1_σ⟩ ≡ p

   (unit) has no condition on C, which is displayed like (nat)'s; the old row
   [υ]_X ≡ 1 is the instance C := ([τ]_X ≡ h_X), p := refl, at h := 1_υ
   (`usual_unit`).

   A signature is an index context `d_ctx E []` whose first q entries are
   parameters (Γ), as in Core/Brep.v. The fragment encoded here: the entries
   after q are
     - carriers X : ⋆,
     - operations d : S → T with one source, or d : ⟪S₁ … Sₙ⟫ → T with a list
       source (Core/Multimap.v, n ≥ 2: the multimap (S₁, …, Sₙ ▸ T)),
     - cells r : u → v and r : u ≡ v between maps S → T,
     - cells G : r → r′ and G : r ≡ r′ between such cells,
   where each of S, T and the Sᵢ is a carrier or an object over Γ (or a former applied to
   carriers, below), and the ends u, v, r,
   r′ are any terms: nothing reads them. A list is read place by place, left to right
   (`list_parts`); an extended carrier is not a place of a list, and a list is never a
   target. The ends of cells are maps with one source.
     - first: every target is a carrier, or the index displays a base
       t : E over Γ, `d_ctx E [] (d_sub t d_nil)`, and then targets may also be
       over Γ. With a base the rows read E followed by the entries of
       ! : σ → t (`based`), so structures come with ! and morphisms are over t.
     - last: the one source is a carrier, the linear case with one input; a list
       source has exactly one carrier and fixed objects at its other places
       (spec/kernel-summary.md §6, (K⃗, X, K⃗′ ▸ F)). For first every place is open.
     - a former U of a first or last structure (μΔ′, ∀Δ′ of the grammar) applied to
       leaves at its open parameters and to objects over Γ at the others (`open_head`,
       `p_open`): X ⊗ V, X × V, ℕ over X. A leaf is a carrier or again such a former applied
       to leaves, to any depth (`oleaf`, `open_leaf`): X ⊗ (X ⊗ V). A parameter of Δ′ is open if it is in no
       parameter's type and occurs only in the sources of a first Δ′, or only in the targets
       of a last Δ′, as itself, at a place of a list, or at the open places of a former there.
       Δ′ is a nested signature (`nested_sig`, a signature by `nested_signature`): its
       entries may hold such formers again, read at the level below (`lv`, final at
       the depth of formers in Δ′, `lv_final`). Such a former may be the target of a last entry, the source of a
       first entry, and the source of a last entry when it is X × K (`prod_source`: the
       product ∀(Z; p₁ : Z → A, p₂ : Z → B) with one carrier and an object over Γ, X.N of the
       sheet at P := ⊤).
       S(h) at it is 1⟨h⟩ by (nat) over the entries up to its last free variable
       (`open_index`, `open_top`).
       It may also be a place of a list of a first entry, where its map 1⟨h⟩ is put into the
       slot by planar substitution like h_X at a carrier (`carries`, `lmaps`); in a last
       entry the places beside the carrier stay fixed. The lift cell there is the raw one.

   Morphisms. (nat) and (nat-β) are over the context of (nat), Γ, σ, τ, h, a
   generic morphism h : σ → τ of structures of E. Their index displays C:
   `d_ctx E [] (d_ty C d_nil)`. The side condition is a syntactic scan: the
   bottom source of C is over Γ, σ, and its bottom target is a carrier of τ or
   over Γ, σ, or a former applied to leaves over τ at its open parameters (carriers of τ,
   or such formers again, as above).
   No other target is accepted, so a target that flips polarity
   (notes/kernel-combination-attack.md §10, as C := (⊤ ▸ B\A)) is refused. So T(h) at
   such a target is 1⟨h⟩, by (nat) itself.
   C may also be over a frame G (`framed`), for (nat) and (unit) alike, since on paper Γ is any
   context and may have parameters that the signature does not use, and these may depend on σ.
   A morphism h : σ → τ has a map h_X at each carrier and at each other entry e
   one cell of type ≡
       h_e : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e
   where ⟨h⟩ is (nat) over the prefix of the signature before e at
   C_e := the type of S(h) ; τ_e, and S(1) is the literal substitution of 1_σ:
   1 at a carrier, nothing over Γ. S(h) ; – is composition at an operation (at a
   list source, the map at each place that holds a carrier or a former applied to
   carriers, h_X or 1⟨h⟩, put into it by planar substitution mm_psub, from left to
   right, `lpre`) and
   the whiskering ◃ (a coherence of Core/Contract.v) at a cell. So C_e is
   S(A) → T(B) at an operation, S(h) ; u[τ] → S(h) ; v[τ] at a cell r : u → v,
   and S(h) ◃ r[τ] ⇛ S(h) ◃ r′[τ] at a cell G : r ⇛ r′, and so on up the tower of a
   cell of any dimension, each level of → or ≡ ([whiskN]). The identity 1_σ is 1
   at carriers and the (nat-β) cell at e. Everything recurses on the length of
   the signature only, and no end is moved. h is always a morphism, never a
   cell between morphisms (F1 of notes/kernel-combination-attack.md). The two
   direction flags of the names of (nat) and (nat-β) are one name: the rows
   ask for `first`.

   Every row's result is checked as a type (Typing.v, `given`), so the examples
   also check that each C_e is the type of (nat) at the prefix.

   Not yet here: levels of → over a list source (a cell in the gap of a slot, S127; cells
   of type ≡ there are in), sources and targets other than X and
   K (μΔ′, ∀Δ′, so limits and cotensors; the linear N ×_P X), the grpd_k datum
   on a carrier of a last signature, opaque definitions as carriers or sources,
   structures in
   multimaps and (shape), operations with no source, stability under
   substitution in Γ, and the derived results (the old nat_c(h) at a map, as in
   the note §3.1, nat_d(h) ≡ h_d, uniqueness). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractInduction Core.Brep.
From CaTTExp Require Core.Multimap Core.BrepNatural Core.PullbackShape Core.Variables.
From CaTTExp Require Export Core.StructureNames.
Import ListNotations.

Section Structures.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool).
(* The multimap heads of Core/Multimap.v: the list former ⟪…⟫ of a source, and planar substitution *)
Context (mm : Multimap.mm_name -> K).
(* A carrier extended by a fixed family (spec/kernel-summary.md §6, notes/extension-by-comma.md):
   the lax pullback N ↓ X := ∀(W; a : W → N, b : W → X, r : a ; n → b ; x) (dir = true) or
   X ↓ N, with r : b ; x → a ; n (dir = false), along n : N → P over Γ and an earlier
   entry x : X → P. It is the last structure of `ext_sig dir` over (N, P, n, X, x). *)
Definition ext_sig (dir : bool) : Ctx K :=
  let ob (x y : nat) : Ty K := arr star (var x) (var y) in
  let an := comp (var 5) (var 0) (var 6) (var 1) (var 2) in let bx := comp (var 5) (var 3) (var 7) (var 1) (var 4) in
  fold_left extend [star; star; ob 0 1; star; ob 3 1; star; ob 5 0; ob 5 3;
                    if dir then arr (ob 5 1) an bx else arr (ob 5 1) bx an] empty.
Definition ext_head (dir : bool) (N P n X x : Tm K) : Tm K :=
  former (st (mk_st s_form false 5 5)) (d_ctx (ext_sig dir) [] d_nil)
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty N) P) n) X) x).
(* The arguments of t, if it is N ↓ X or X ↓ N *)
Definition ext_args (t : Tm K) : option (Tm K * Tm K * Tm K * Tm K * Tm K) :=
  match t with
  | former h (d_ctx D [] d_nil) (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty N) P) n) X) x) =>
      if same h (st (mk_st s_form false 5 5)) && (eqb_ctx K same D (ext_sig true) || eqb_ctx K same D (ext_sig false))
      then Some (N, P, n, X, x) else None
  | _ => None
  end.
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
(* → above ≡ is no type of the kernel (`has_arrows` in Core/Typing.v: → is for objects
   and for cells of → types), so such a shape is no entry (S130): a level of type ≡ is
   followed only by levels of type ≡ *)
Fixpoint upright (ds : list bool) : bool := match ds with [] => true | false :: ds => forallb negb ds | true :: ds => upright ds end.
Definition cshape_of (A : Ty K) : option cshape :=
  match A with
  | star => Some c_sort
  | _ => match tower A with
      | Some ([], Sr, Tg) => Some (c_op Sr Tg)
      | Some (ds, Sr, Tg) => if upright (map (fun '(d, _, _) => d) ds) then Some (c_cells ds Sr Tg) else None
      | None => None end
  end.
Fixpoint sub_list (s : Sub K) : list (Tm K) := match s with sub_empty => [] | sub_extend r t => sub_list r ++ [t] end.
Definition list_args (t : Tm K) : option (list (Tm K)) :=
  match t with
  | former h d_nil s => if Nat.leb 2 (sub_len s) && same h (mm (Multimap.mm_list (sub_len s - 2))) then Some (sub_list s) else None
  | _ => None
  end.
(* An explicit multimap input list may also be empty. The unary
   input is written as its object and is not an explicit list. *)
Definition explicit_inputs (t : Tm K) : option (list (Tm K)) :=
  match t with
  | former h d_nil sub_empty =>
      if same h (mm Multimap.mm_nil) then Some [] else None
  | _ => list_args t
  end.

Definition sort_entry q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
(* Formers applied to carriers (spec/kernel-summary.md §6, F ::= K | X | μΔ′ | ∀Δ′): the
   former U of a first or last structure of a signature E′ with q′ parameters, at arguments
   that are objects over Γ, or carriers at the open parameters of E′, or again such formers
   (`oleaf`, below). A parameter j is open if it is in no parameter's type and, in each entry
   of E′, occurs only in the sources of a first E′ or only in the targets of a last E′, as
   itself, as a place of a list, or at the open places of a former there, to any depth
   ([only_at_g]). E′ is a nested signature ([nested_sig]): its sources and targets are
   carriers, objects over its parameters, (sources of operations) lists of those, and
   formers applied in the same way over E′, as sources and places of lists of a first E′
   and as targets of a last E′, where its signature check reads them as p_open.
   A former inside E′ is read at the level below: [nested_sig_g] and [param_open_g] take
   the tests [ns], [po] for the formers inside, and [lv n] is the n-th level, from no
   former at all (level 0). A context holds formers to a finite depth [nd_ctx], so its
   level S (nd_ctx E′) is final ([lv_final]). *)
Definition mentions (j : nat) (t : Tm K) : bool := existsb (Nat.eqb j) (tm_vars t).
Definition ty_mentions (j : nat) (A : Ty K) : bool := existsb (Nat.eqb j) (ty_vars A).
Definition carrier_leaf q (E : Ctx K) (a : Tm K) : bool := match a with var k => sort_at q E k | _ => false end.
Inductive part := p_sort (k : nat) | p_ext (k d : nat) | p_const | p_open.
Definition is_sort (p : part) : bool := match p with p_sort _ => true | _ => false end.
Definition is_open (p : part) : bool := match p with p_open => true | _ => false end.
Definition nsorts (ps : list part) : nat := length (filter is_sort ps).
Section At.
(* the tests of the formers inside: which (first', q′, E″) are nested signatures, and which
   parameters of them are open *)
Context (ns : bool -> nat -> Ctx K -> bool) (po : bool -> nat -> Ctx K -> nat -> bool).
Definition open_args_at (leaf fixed : Tm K -> bool) (first' : bool) q' (E' : Ctx K) (ts : list (Tm K)) : bool :=
  forallb (fun ja => fixed (snd ja) || (po first' q' E' (fst ja) && leaf (snd ja))) (combine (seq 0 q') ts).
Definition open_head_at (leaf fixed : Tm K -> bool) (t : Tm K) : bool :=
  match t with
  | former h (d_ctx E' [] d_nil) s =>
      let q' := sub_len s in
      existsb (fun f' => ns f' q' E' &&
        existsb (fun i' => sort_entry q' E' i' && same h (st (mk_st s_form f' q' i'))) (seq q' (len E' - q')) &&
        open_args_at leaf fixed f' q' E' (sub_list s)) [true; false]
  | _ => false
  end.
(* Formers applied to formers: an argument at an open parameter is a leaf (a carrier) or
   again a former applied to leaves at its open parameters, X ⊗ (X ⊗ V), to any depth
   (spec/kernel-summary.md §6, "Δ′ first or last, with F's in its open places") *)
Fixpoint oleaf_at (leaf fixed : Tm K -> bool) (t : Tm K) {struct t} : bool :=
  match t with
  | var _ => leaf t
  | former h (d_ctx E' [] d_nil) s =>
      let q' := sub_len s in
      existsb (fun f' => ns f' q' E' &&
        existsb (fun i' => sort_entry q' E' i' && same h (st (mk_st s_form f' q' i'))) (seq q' (len E' - q')) &&
        (fix go (r : Sub K) : bool := match r with
           | sub_empty => true
           | sub_extend r' a => go r' && (fixed a || (po f' q' E' (sub_len r') && oleaf_at leaf fixed a)) end) s) [true; false]
  | _ => false
  end.
(* j as itself, or at the open places of formers, to any depth *)
Definition at_j (j : nat) : Tm K -> bool :=
  oleaf_at (fun a => match a with var i => Nat.eqb i j | _ => false end) (fun a => negb (mentions j a)).
Definition only_at_g (j : nat) (t : Tm K) : bool :=
  negb (mentions j t) ||
  match list_args t with
  | Some ts => forallb (fun a => negb (mentions j a) || at_j j a) ts
  | None => at_j j t
  end.
Definition param_open_g (first' : bool) q' (E' : Ctx K) (j : nat) : bool :=
  forallb (fun k => match lookup E' k with Some A => negb (ty_mentions j A) | None => false end) (seq 0 q') &&
  forallb (fun e => match lookup E' e with
    | Some A => match cshape_of A with
        | Some c_sort => true
        | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) =>
            if first' then only_at_g j Sr && negb (mentions j Tg) else negb (mentions j Sr) && only_at_g j Tg
        | None => false end
    | None => false end) (seq q' (len E' - q')).
(* a source or target in E′: a carrier, an object over the parameters, or a former applied
   over E′ *)
Definition nbasic_g q' (E' : Ctx K) (t : Tm K) : option part :=
  match t with
  | var k => if sort_at q' E' k then Some (p_sort k) else if Nat.ltb k q' then Some p_const else None
  | _ => if negb (uses_from q' t) then Some p_const else
         if open_head_at (oleaf_at (carrier_leaf q' E') (fun a => negb (uses_from q' a))) (fun a => negb (uses_from q' a)) t
         then Some p_open else None
  end.
Fixpoint nparts_g q' (E' : Ctx K) (ts : list (Tm K)) : option (list part) :=
  match ts with
  | [] => Some []
  | t :: ts => match nbasic_g q' E' t, nparts_g q' E' ts with Some p, Some ps => Some (p :: ps) | _, _ => None end
  end.
(* a former is a source or a place of a list of a first E′, and a target of a last one *)
Definition nested_entry_g (first' : bool) q' (E' : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) =>
      match list_args Sr, nbasic_g q' E' Tg with
      | Some ts, Some ct =>
          match nparts_g q' E' ts with
          | Some ps => if first' then is_sort ct else Nat.eqb (nsorts ps) 1 && forallb (fun p => negb (is_open p)) ps
          | None => false end
      | None, Some ct => match nbasic_g q' E' Sr with Some cs => if first' then is_sort ct else is_sort cs | None => false end
      | _, None => false end
  | Some (c_cells _ Sr Tg) =>
      match nbasic_g q' E' Sr, nbasic_g q' E' Tg with
      | Some cs, Some ct => if first' then is_sort ct else is_sort cs
      | _, _ => false end
  | None => false
  end.
Definition nested_sig_g (first' : bool) q' (E' : Ctx K) : bool :=
  Nat.leb q' (len E') && forallb (fun j => match lookup E' j with Some A => nested_entry_g first' q' E' A | None => false end)
                                 (seq q' (len E' - q')).
End At.
(* The depth of formers in a term: a former inside the index of a former is deeper *)
Fixpoint nd_ty (A : Ty K) : nat :=
  match A with star => 0 | arrg B t u _ => Nat.max (nd_ty B) (Nat.max (nd_tm t) (nd_tm u)) | eqv B t u => Nat.max (nd_ty B) (Nat.max (nd_tm t) (nd_tm u)) end
with nd_tm (t : Tm K) : nat :=
  match t with var _ => 0 | coh D A s => Nat.max (nd_ctx D) (Nat.max (nd_ty A) (nd_sub s)) | former _ d s => Nat.max (S (nd_data d)) (nd_sub s) end
with nd_ctx (E : Ctx K) : nat := match E with empty => 0 | extend E A => Nat.max (nd_ctx E) (nd_ty A) end
with nd_sub (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend s t => Nat.max (nd_sub s) (nd_tm t) end
with nd_data (d : Data K) : nat :=
  match d with
  | d_nil => 0 | d_ctx E _ d => Nat.max (nd_ctx E) (nd_data d) | d_ty A d => Nat.max (nd_ty A) (nd_data d)
  | d_tm t d => Nat.max (nd_tm t) (nd_data d) | d_sub s d => Nat.max (nd_sub s) (nd_data d)
  end.
(* The levels: level 0 has no nested signature, level S n has the nested signatures whose
   formers inside are at level n. A level counts every former inside, ⊗ and the list former
   included: ν(X; d : X → Coal(X)) with Coal(V) := ν(Y; c : Y → Y ⊗ V) is at level 3 *)
Fixpoint lv (n : nat) : (bool -> nat -> Ctx K -> bool) * (bool -> nat -> Ctx K -> nat -> bool) :=
  match n with
  | 0 => (fun _ _ _ => false, fun _ _ _ _ => false)
  | S n => let p := lv n in (nested_sig_g (fst p) (snd p), param_open_g (fst p) (snd p))
  end.
Definition nested_sig (first' : bool) q' (E' : Ctx K) : bool := fst (lv (S (nd_ctx E'))) first' q' E'.
Definition param_open (first' : bool) q' (E' : Ctx K) (j : nat) : bool := snd (lv (S (nd_ctx E'))) first' q' E' j.
Definition open_args := open_args_at param_open.
Definition open_head := open_head_at nested_sig param_open.
Definition oleaf := oleaf_at nested_sig param_open.
(* A source or target of an operation: a carrier k, the carrier k extended at an entry
   d : k → P along n : N → P with N, P, n over the parameters, an object over the
   parameters (comma objects over the parameters included), or a former applied to
   leaves (carriers, or such formers again) at open parameters (p_open, above) *)
Definition open_leaf q (E : Ctx K) : Tm K -> bool := oleaf (carrier_leaf q E) (fun a => negb (uses_from q a)).
Definition open_source q (E : Ctx K) (t : Tm K) : bool :=
  open_head (open_leaf q E) (fun a => negb (uses_from q a)) t ||
  PullbackShape.fixed_base_pullback st same q E t.

Definition classify q (E : Ctx K) (t : Tm K) : option part :=
  match t with
  | var j => if sort_at q E j then Some (p_sort j) else if Nat.ltb j q then Some p_const else None
  | _ =>
      if negb (uses_from q t) then Some p_const else
      if open_source q E t then Some p_open else
      match ext_args t with
      | Some (N, P, n, var k, var d) =>
          if negb (uses_from q N || uses_from q P || uses_from q n) && sort_at q E k && Nat.ltb k d && Nat.leb q d
             && match lookup E d with Some (arr star (var k') P') => Nat.eqb k k' && eqb_tm K same P' P | _ => false end
          then Some (p_ext k d) else None
      | _ => None
      end
  end.


(* What ext_args and classify say, for a test of equal heads that is sound (and reflexive) *)
Lemma ext_args_sound (sound : forall a b, same a b = true -> a = b) t N P n X x :
  ext_args t = Some (N, P, n, X, x) -> exists dir, t = ext_head dir N P n X x.
Proof. unfold ext_args. destruct t as [|D A s|h ix s]; try discriminate.
  repeat match goal with |- match ?x with _ => _ end = _ -> _ => lazymatch type of x with bool => fail | _ => destruct x; try discriminate end end.
  destruct (same h (st (mk_st s_form false 5 5))) eqn:e1; [|discriminate]. apply sound in e1 as ->. cbn [andb].
  destruct (eqb_ctx K same c (ext_sig true)) eqn:e2; cbn [orb].
  - intros [= <- <- <- <- <-]. apply (proj1 (proj2 (proj2 (eqb_sound K same sound)))) in e2 as ->. now exists true.
  - destruct (eqb_ctx K same c (ext_sig false)) eqn:e3; [|discriminate].
    intros [= <- <- <- <- <-]. apply (proj1 (proj2 (proj2 (eqb_sound K same sound)))) in e3 as ->. now exists false. Qed.
Lemma ext_args_head (refl : forall a, same a a = true) dir N P n X x : ext_args (ext_head dir N P n X x) = Some (N, P, n, X, x).
Proof. unfold ext_args, ext_head. rewrite refl. cbn [andb]. pose proof (proj1 (proj2 (proj2 (eqb_refl K same refl)))) as r.
  destruct dir; rewrite r; [reflexivity|]. now rewrite orb_true_r. Qed.
Lemma classify_ext (sound : forall a b, same a b = true -> a = b) q E t k d : classify q E t = Some (p_ext k d) ->
  exists dir N P n, t = ext_head dir N P n (var k) (var d) /\ uses_from q N = false /\ uses_from q P = false /\
    uses_from q n = false /\ sort_at q E k = true /\ k < d /\ q <= d /\ lookup E d = Some (arr star (var k) P).
Proof. unfold classify. destruct t as [j|D A s|f ix s].
  - destruct (sort_at q E j); [discriminate|]. destruct (Nat.ltb j q); discriminate.
  - destruct (negb _); [discriminate|]. cbn. discriminate.
  - destruct (negb (uses_from q (former f ix s))); [discriminate|]. destruct (open_source _ _ _); [discriminate|].
    destruct (ext_args (former f ix s)) as [[[[[N P] n] X] x]|] eqn:a; [|discriminate].
    destruct X as [k'| |]; try discriminate. destruct x as [d'| |]; try discriminate.
    destruct (_ && _) eqn:c; [|discriminate]. intros [= <- <-].
    rewrite !andb_true_iff in c. destruct c as ((((nu & sk) & kd) & qd) & l).
    rewrite negb_true_iff, !orb_false_iff in nu. destruct nu as ((uN & uP) & un).
    apply Nat.ltb_lt in kd. apply Nat.leb_le in qd.
    destruct (lookup E d') as [B|] eqn:lB; [|discriminate].
    destruct B as [|B0 S0 P' [|gB]|B0 S0 P']; try discriminate; destruct B0; try discriminate; destruct S0 as [k''| |]; try discriminate; try (cbn in l; discriminate).
    apply andb_true_iff in l as [kk pp]. apply Nat.eqb_eq in kk as <-.
    apply (proj1 (proj2 (eqb_sound K same sound))) in pp as ->.
    destruct (ext_args_sound sound _ _ _ _ _ _ a) as [dir ->]. exists dir, N, P, n. repeat split; auto. Qed.

Lemma classify_sort q E t k : classify q E t = Some (p_sort k) -> t = var k /\ sort_at q E k = true.
Proof. unfold classify. destruct t as [j|D A s|f ix s].
  - destruct (sort_at q E j) eqn:so; [now intros [= <-]|]. destruct (Nat.ltb j q); discriminate.
  - destruct (negb _); [discriminate|]. cbn. discriminate.
  - destruct (negb _); [discriminate|]. destruct (open_source _ _ _); [discriminate|].
    destruct (ext_args (former f ix s)) as [[[[[? ?] ?] [k'| |]] [d'| |]]|]; try discriminate.
    destruct (_ && _); discriminate. Qed.
Lemma classify_const_uses q E t : classify q E t = Some p_const -> uses_from q t = false.
Proof.
  unfold classify. destruct t as [j|D A r|h ix r].
  - destruct (sort_at q E j); [discriminate|]. destruct (Nat.ltb_spec j q); [|discriminate]. intros _. cbn [uses_from]. now apply Nat.leb_gt.
  - destruct (uses_from q _); [|reflexivity]. cbn. discriminate.
  - destruct (uses_from q _); [|reflexivity]. cbn [negb]. destruct (open_source _ _ _); [discriminate|].
    destruct (ext_args _) as [[[[[? ?] ?] [| |]] [| |]]|]; try discriminate. destruct (_ && _); discriminate.
Qed.
(* An extended carrier N ↓ X is not a former at an open parameter: X is in the type of x *)
Lemma ext_not_open (sound : forall a b, same a b = true -> a = b) leaf fixed t N P n X x :
  ext_args t = Some (N, P, n, X, x) -> fixed X = false -> open_head leaf fixed t = false.
Proof.
  intros a fX. destruct (ext_args_sound sound _ _ _ _ _ _ a) as [dir ->]. unfold ext_head, open_head, open_head_at.
  cbn [sub_len sub_list app]. apply not_true_iff_false. intros h. apply existsb_exists in h as [f' [_ h]].
  rewrite !andb_true_iff in h. destruct h as [[_ _] o]. unfold open_args_at in o. rewrite forallb_forall in o.
  specialize (o (3, X)). cbn [seq combine In fst snd] in o. rewrite fX in o. cbn [orb] in o.
  assert (pf : param_open f' 5 (ext_sig dir) 3 = false) by (destruct f', dir; reflexivity).
  rewrite pf in o. cbn [andb] in o. discriminate o. right; right; right; now left. Qed.
(* A former applied to carriers: its head, index and arguments *)
Lemma classify_open q E t : classify q E t = Some p_open ->
  uses_from q t = true /\ open_source q E t = true.
Proof. unfold classify. destruct t as [j|D A s|f ix s].
  - destruct (sort_at q E j); [discriminate|]. destruct (Nat.ltb j q); discriminate.
  - destruct (negb _); [discriminate|]. cbn. discriminate.
  - destruct (uses_from q _); [|discriminate]. cbn [negb]. destruct (open_source _ _ _); [now split|].
    destruct (ext_args (former f ix s)) as [[[[[? ?] ?] [k'| |]] [d'| |]]|]; try discriminate.
    destruct (_ && _); discriminate. Qed.

Lemma classify_open_intro q E t :
  uses_from q t = true -> open_source q E t = true -> classify q E t = Some p_open.
Proof.
  destruct t as [k|D A s|h ix s]; [discriminate 2|discriminate 2|].
  cbn [classify]. now intros -> ->.
Qed.

Lemma ext_not_pullback q E dir N P n X x :
  PullbackShape.fixed_base_pullback st same q E (ext_head dir N P n X x) = false.
Proof.
  unfold PullbackShape.fixed_base_pullback, PullbackShape.read_pullback, ext_head.
  destruct dir, (same _ _); reflexivity.
Qed.

(* X × K := ∀(Z; p₁ : Z → A, p₂ : Z → B) at a carrier X in one place and an object K over Γ in
   the other: X.N of the sheet (spec/kernel-summary.md §6) at P := ⊤, N := K, which a last
   entry may start from *)
Definition prod_sig : Ctx K := fold_left extend [star; star; star; arr star (var 2) (var 0); arr star (var 2) (var 1)] empty.
Definition prod_source q (E : Ctx K) (t : Tm K) : bool :=
  match t with
  | former h (d_ctx E' [] d_nil) s =>
      same h (st (mk_st s_form false 2 2)) && eqb_ctx K same E' prod_sig && Nat.eqb (length (filter (carrier_leaf q E) (sub_list s))) 1 &&
      forallb (fun a => carrier_leaf q E a || negb (uses_from q a)) (sub_list s)
  | _ => false
  end.
Lemma pullback_not_prod (sound : forall a b, same a b = true -> a = b) q E t :
  PullbackShape.fixed_base_pullback st same q E t = true -> prod_source q E t = false.
Proof.
  intros recognized.
  destruct (PullbackShape.fixed_base_pullback_sound st same sound _ _ _ recognized)
    as ([dir A P f B g] & -> & _).
  unfold PullbackShape.pullback_term, at_head, sig_ix, prod_source.
  destruct dir. all: cbn [PullbackShape.reverse_comparison]; now rewrite andb_false_r.
Qed.

Lemma classify_prod_open (sound : forall a b, same a b = true -> a = b) q E t :
  classify q E t = Some p_open -> prod_source q E t = true ->
  open_head (open_leaf q E) (fun a => negb (uses_from q a)) t = true.
Proof.
  intros h prod. destruct (classify_open _ _ _ h) as [_ h'].
  apply orb_true_iff in h' as [open|pullback]; [exact open|].
  rewrite (pullback_not_prod sound _ _ _ pullback) in prod. discriminate.
Qed.
(* A former applied to carriers is a source of any first entry, and of a last entry when it is
   X × K; and a target of a last entry *)
Definition ends_ok (first : bool) q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr, classify q E Tg with
  | Some _, Some (p_ext _ _) => false
  | Some cs, Some ct => match (if first then ct else cs) with
      | p_sort _ => true | p_ext _ _ => negb first | p_open => negb first && prod_source q E Sr | p_const => false end
  | _, _ => false
  end.
(* (nat) is for every signature of the fragment. An extended carrier is never a target,
   and is a source only if ext (it is not, for a first signature with a base) *)
Definition covariant_ends (ext : bool) q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr, classify q E Tg with
  | Some _, Some (p_ext _ _) => false
  | Some (p_ext _ _), Some _ => ext
  | Some _, Some _ => true
  | _, _ => false
  end.
(* A source that is a list ⟪S₁ … Sₙ⟫, n ≥ 2, of Core/Multimap.v: an entry (S₁, …, Sₙ ▸ T) with
   several inputs, read left to right (the first gap is before S₁). Each Sᵢ is a carrier, an
   object over Γ, or (for first) a former applied to carriers. For first every place is open; for
   last exactly one is a carrier and the others are fixed (spec/kernel-summary.md §6, last entry (K⃗, X, K⃗′ ▸ F)). Operations have such a
   source, and cells whose levels are all of type ≡ ([cell_source_ok]). *)
Fixpoint all_parts q (E : Ctx K) (ts : list (Tm K)) : option (list part) :=
  match ts with
  | [] => Some []
  | t :: ts => match classify q E t, all_parts q E ts with
               | Some (p_ext _ _), _ => None
               | Some p, Some ps => Some (p :: ps)
               | _, _ => None end
  end.
Definition list_parts q (E : Ctx K) (t : Tm K) : option (list part) :=
  match list_args t with Some ts => all_parts q E ts | None => None end.
(* A former applied to carriers is a place of a list of a first entry only: in a last one the
   places beside the carrier are fixed *)
Definition list_ok (first : bool) (ps : list part) : bool :=
  first || (Nat.eqb (length (filter is_sort ps)) 1 && forallb (fun p => negb (is_open p)) ps).
Definition op_ends_ok (first : bool) q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr with
  | Some _ => ends_ok first q E Sr Tg
  | None =>
      match list_parts q E Sr, classify q E Tg with
      | Some ps, Some ct => list_ok first ps && match ct with p_sort _ => true | p_ext _ _ => false | _ => negb first end
      | _, _ => false
      end
  end.
Definition op_covariant_ends (ext : bool) q (E : Ctx K) (Sr Tg : Tm K) : bool :=
  match classify q E Sr with
  | Some _ => covariant_ends ext q E Sr Tg
  | None =>
      match list_parts q E Sr, classify q E Tg with
      | Some _, Some (p_ext _ _) => false
      | Some _, Some _ => true
      | _, _ => false
      end
  end.
(* A cell between operations with a list source: every level is of type ≡. A level of →
   there would be a cell in the gap of a slot (S127), which S(h) ◃ – does not reach yet. *)
Definition all_eqv (ds : list (bool * Tm K * Tm K)) : bool := forallb (fun '(d, _, _) => negb d) ds.
Definition cell_source_ok q (E : Ctx K) ds (Sr : Tm K) : bool :=
  match classify q E Sr with Some _ => true | None => all_eqv ds end.
Definition entry_ok (first : bool) q (E : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) => op_ends_ok first q E Sr Tg
  | Some (c_cells ds Sr Tg) => cell_source_ok q E ds Sr && op_ends_ok first q E Sr Tg
  | None => false
  end.
Definition signature (first : bool) q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => entry_ok first q E A | None => false end)
                                (seq q (len E - q)).
Definition covariant_entry ext q (E : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) => op_covariant_ends ext q E Sr Tg
  | Some (c_cells ds Sr Tg) => cell_source_ok q E ds Sr && op_covariant_ends ext q E Sr Tg
  | None => false
  end.
Definition any_signature ext q (E : Ctx K) : bool :=
  Nat.leb q (len E) && forallb (fun j => match lookup E j with Some A => covariant_entry ext q E A | None => false end)
                                (seq q (len E - q)).

(* Formers applied to carriers: what the recognizer reads, and that a nested signature is a
   signature (so the former has its row) *)
Lemma length_sub_list s : length (sub_list s) = sub_len s.
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_list sub_len]. rewrite length_app, IH. cbn. lia. Qed.
Lemma forallb_combine (P : nat * Tm K -> bool) n0 ts : forallb P (combine (seq n0 (length ts)) ts) = true <->
  forall j a, nth_error ts j = Some a -> P (n0 + j, a) = true.
Proof.
  revert n0. induction ts as [|t ts IH]; intros n0; cbn [length seq combine forallb].
  - split; [intros _ j a h; now destruct j|reflexivity].
  - rewrite andb_true_iff, IH. split.
    + intros [h0 h] [|j] a e; cbn [nth_error] in e; [injection e as <-; now rewrite Nat.add_0_r|]. rewrite <- Nat.add_succ_comm. exact (h j a e).
    + intros h. split; [rewrite <- (Nat.add_0_r n0); exact (h 0 t eq_refl)|]. intros j a e. rewrite Nat.add_succ_comm. exact (h (S j) a e).
Qed.
Section OpenAt.
Context (ns : bool -> nat -> Ctx K -> bool) (po : bool -> nat -> Ctx K -> nat -> bool).
Lemma at_open_args_iff leaf fixed f q' E' ts : length ts = q' -> (open_args_at po leaf fixed f q' E' ts = true <->
  forall j a, nth_error ts j = Some a -> fixed a = true \/ (po f q' E' j = true /\ leaf a = true)).
Proof.
  intros <-. unfold open_args_at. rewrite (forallb_combine (fun ja => fixed (snd ja) || (po f (length ts) E' (fst ja) && leaf (snd ja))) 0 ts).
  cbn [fst snd Nat.add]. split; intros h j a e; specialize (h j a e).
  - apply orb_true_iff in h as [h|h]; [now left|right; now apply andb_true_iff].
  - apply orb_true_iff. destruct h as [h|h]; [now left|right; now apply andb_true_iff].
Qed.
Lemma at_open_args_in leaf fixed f q' E' ts a : length ts = q' -> open_args_at po leaf fixed f q' E' ts = true -> In a ts -> fixed a = true \/ leaf a = true.
Proof.
  intros l o i. apply In_nth_error in i as [j e]. destruct (proj1 (at_open_args_iff leaf fixed f q' E' ts l) o j a e) as [h|[_ h]]; [now left|now right].
Qed.
Lemma at_open_head_ext leaf leaf' fixed t : (forall a, In a (match t with former _ _ s => sub_list s | _ => [] end) -> leaf a = leaf' a) ->
  open_head_at ns po leaf fixed t = open_head_at ns po leaf' fixed t.
Proof.
  intros ag. destruct t as [|D A r|h ix r]; try reflexivity. destruct ix as [|E' [|] [| | | |]| | |]; try reflexivity.
  assert (oa : forall f, open_args_at po leaf fixed f (sub_len r) E' (sub_list r) = open_args_at po leaf' fixed f (sub_len r) E' (sub_list r)).
  2:{ unfold open_head_at. cbn [existsb]. now rewrite !oa. }
  intros f. unfold open_args_at.
  assert (e : forall l, (forall ja, In ja l -> In (snd ja) (sub_list r)) ->
    forallb (fun ja => fixed (snd ja) || (po f (sub_len r) E' (fst ja) && leaf (snd ja))) l =
    forallb (fun ja => fixed (snd ja) || (po f (sub_len r) E' (fst ja) && leaf' (snd ja))) l).
  { induction l as [|ja l IH]; intros hl; [reflexivity|]. cbn [forallb]. rewrite (ag (snd ja) (hl ja (or_introl eq_refl))), IH; [reflexivity|].
    intros x i. exact (hl x (or_intror i)). }
  apply e. intros [j a] i. exact (in_combine_r _ _ _ _ i).
Qed.
Lemma at_open_head_map leaf fixed leaf' fixed' (g : Tm K -> Tm K) h E' s s' : sub_list s' = map g (sub_list s) ->
  (forall a, fixed a = true -> fixed' (g a) = true) -> (forall a, In a (sub_list s) -> leaf a = true -> leaf' (g a) = true) ->
  open_head_at ns po leaf fixed (former h (d_ctx E' [] d_nil) s) = true -> open_head_at ns po leaf' fixed' (former h (d_ctx E' [] d_nil) s') = true.
Proof.
  intros e hf hl. assert (l : sub_len s' = sub_len s) by (rewrite <- !length_sub_list, e; apply length_map).
  assert (oa : forall f, open_args_at po leaf fixed f (sub_len s) E' (sub_list s) = true -> open_args_at po leaf' fixed' f (sub_len s') E' (sub_list s') = true).
  { intros f o. rewrite l. apply at_open_args_iff; [rewrite e, length_map; apply length_sub_list|]. intros j a ea.
    rewrite e, nth_error_map in ea. destruct (nth_error (sub_list s) j) as [a0|] eqn:e0; [|discriminate]. injection ea as <-.
    destruct (proj1 (at_open_args_iff leaf fixed f (sub_len s) E' (sub_list s) (length_sub_list s)) o j a0 e0) as [fa|[pj la]];
      [left; now apply hf|right; split; [exact pj|apply hl; [exact (nth_error_In _ _ e0)|exact la]]]. }
  unfold open_head_at. rewrite l. intros x. apply existsb_exists in x as [f [i x]]. apply existsb_exists. exists f. split; [exact i|].
  rewrite !andb_true_iff in x |- *. destruct x as [[x y] z]. repeat split; [exact x|exact y|]. rewrite <- l. apply oa. exact z.
Qed.
Lemma at_open_head_mono leaf fixed leaf' fixed' t : (forall a, fixed a = true -> fixed' a = true) -> (forall a, leaf a = true -> leaf' a = true) ->
  open_head_at ns po leaf fixed t = true -> open_head_at ns po leaf' fixed' t = true.
Proof.
  intros hf hl. destruct t as [|D A r|h ix r]; try discriminate. destruct ix as [|E' [|] [| | | |]| | |]; try discriminate.
  apply (at_open_head_map leaf fixed leaf' fixed' (fun a => a)); [symmetry; apply map_id|exact hf|intros a _; exact (hl a)].
Qed.
Lemma sub_list_compose r s : sub_list (compose r s) = map (fun t => subst_tm t s) (sub_list r).
Proof. induction r as [|r IH t]; [reflexivity|]. cbn [compose sub_list]. now rewrite IH, map_app. Qed.
Lemma at_open_head_elim (sound : forall a b, same a b = true -> a = b) leaf fixed t : open_head_at ns po leaf fixed t = true ->
  exists f i E' s, t = former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s /\ ns f (sub_len s) E' = true /\
    sort_entry (sub_len s) E' i = true /\ open_args_at po leaf fixed f (sub_len s) E' (sub_list s) = true.
Proof.
  destruct t as [|D A r|h ix r]; try discriminate. destruct ix as [|E' [|] [| | | |]| | |]; try discriminate.
  unfold open_head_at. intros e. apply existsb_exists in e as [f [_ e]]. rewrite !andb_true_iff in e. destruct e as [[nsh e] oa].
  apply existsb_exists in e as [i [_ e]]. apply andb_true_iff in e as [se sh]. apply sound in sh as ->. exists f, i, E', r. now repeat split.
Qed.
Lemma at_open_head_intro (refl : forall a, same a a = true) leaf fixed f i E' s : i < len E' -> sub_len s <= i ->
  ns f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true -> open_args_at po leaf fixed f (sub_len s) E' (sub_list s) = true ->
  open_head_at ns po leaf fixed (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = true.
Proof.
  intros il qi nsh se oa. unfold open_head_at. apply existsb_exists. exists f. split; [destruct f; cbn; auto|].
  rewrite nsh, oa, andb_true_r. cbn [andb]. apply existsb_exists. exists i. split; [apply in_seq; lia|]. now rewrite se, refl.
Qed.
Lemma combine_app_l {A B : Type} (l1 l2 : list A) (m1 m2 : list B) : length l1 = length m1 ->
  combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
Proof. revert m1. induction l1 as [|a l1 IH]; intros [|b m1] e; try discriminate; [reflexivity|]. cbn. f_equal. apply IH. now injection e. Qed.
Lemma at_oleaf_go leaf fixed f' q' E' s :
  (fix go (r : Sub K) : bool := match r with
     | sub_empty => true
     | sub_extend r' a => go r' && (fixed a || (po f' q' E' (sub_len r') && oleaf_at ns po leaf fixed a)) end) s =
  forallb (fun ja => fixed (snd ja) || (po f' q' E' (fst ja) && oleaf_at ns po leaf fixed (snd ja))) (combine (seq 0 (sub_len s)) (sub_list s)).
Proof.
  induction s as [|r IH a]; [reflexivity|]. cbn [sub_len sub_list]. rewrite IH, seq_S, combine_app_l by (rewrite length_seq, length_sub_list; reflexivity).
  rewrite forallb_app. cbn [combine forallb fst snd Nat.add]. now rewrite andb_true_r.
Qed.
(* oleaf_at ns po at a former is open_head_at ns po with oleaf_at ns po at its arguments *)
Lemma at_oleaf_eq leaf fixed t : oleaf_at ns po leaf fixed t = match t with var _ => leaf t | _ => open_head_at ns po (oleaf_at ns po leaf fixed) fixed t end.
Proof.
  destruct t as [k|D A r|h ix r]; [reflexivity..|]. destruct ix as [|E' [|] [| | | |]| | |]; try reflexivity.
  unfold open_head_at, open_args_at. cbn [oleaf_at existsb]. rewrite !at_oleaf_go. reflexivity.
Qed.
Lemma at_oleaf_former leaf fixed h ix r : oleaf_at ns po leaf fixed (former h ix r) = open_head_at ns po (oleaf_at ns po leaf fixed) fixed (former h ix r).
Proof. apply at_oleaf_eq. Qed.
Lemma at_oleaf_var leaf fixed k : oleaf_at ns po leaf fixed (var k) = leaf (var k).
Proof. reflexivity. Qed.
(* Induction over the leaves *)
Lemma at_oleaf_ind leaf fixed (P : Tm K -> Prop) :
  (forall k, leaf (var k) = true -> P (var k)) ->
  (forall h E' r, open_head_at ns po (oleaf_at ns po leaf fixed) fixed (former h (d_ctx E' [] d_nil) r) = true ->
     (forall a, In a (sub_list r) -> oleaf_at ns po leaf fixed a = true -> P a) -> P (former h (d_ctx E' [] d_nil) r)) ->
  forall t, oleaf_at ns po leaf fixed t = true -> P t.
Proof.
  intros hv hf. apply (Tm_ind_mut K (fun _ => True) (fun t => oleaf_at ns po leaf fixed t = true -> P t) (fun _ => True)
    (fun r => forall a, In a (sub_list r) -> oleaf_at ns po leaf fixed a = true -> P a) (fun _ => True)); auto.
  - intros D _ A _ r _ e. discriminate e.
  - intros h ix _ r IH e. rewrite at_oleaf_former in e. destruct ix as [|E' [|] [| | | |]| | |]; try discriminate. exact (hf h E' r e IH).
  - intros a i. destruct i.
  - intros r IH a IHa b i. cbn [sub_list] in i. apply in_app_or in i as [i|[<-|[]]]; [now apply IH|exact IHa].
Qed.
Lemma sub_vars_list (r : Sub K) k : In k (sub_vars r) -> exists a, In a (sub_list r) /\ In k (tm_vars a).
Proof.
  induction r as [|r IH a]; [intros []|]. cbn [sub_vars sub_list]. intros i. apply in_app_or in i as [i|i].
  - destruct (IH i) as (b & ib & kb). exists b. split; [apply in_or_app; now left|exact kb].
  - exists a. split; [apply in_or_app; right; now left|exact i].
Qed.
Lemma sub_list_vars (r : Sub K) b k : In b (sub_list r) -> In k (tm_vars b) -> In k (sub_vars r).
Proof.
  induction r as [|r IH a]; [intros []|]. cbn [sub_vars sub_list]. intros i kb. apply in_or_app.
  apply in_app_or in i as [i|[<-|[]]]; [left; exact (IH i kb)|right; exact kb].
Qed.
Lemma at_open_head_args leaf fixed h E' r : open_head_at ns po leaf fixed (former h (d_ctx E' [] d_nil) r) = true ->
  exists f, open_args_at po leaf fixed f (sub_len r) E' (sub_list r) = true.
Proof.
  unfold open_head_at. intros e. apply existsb_exists in e as [f [_ e]]. rewrite !andb_true_iff in e. destruct e as [_ oa]. now exists f.
Qed.
(* An open_head_at ns po with oleaf_at ns po at the arguments: every variable of it is a leaf or in a fixed argument *)
Lemma at_oleaf_vars leaf fixed (V : nat -> Prop) : (forall k, leaf (var k) = true -> V k) -> (forall a k, fixed a = true -> In k (tm_vars a) -> V k) ->
  forall t, oleaf_at ns po leaf fixed t = true -> forall k, In k (tm_vars t) -> V k.
Proof.
  intros hv hfx. apply (at_oleaf_ind leaf fixed (fun t => forall k, In k (tm_vars t) -> V k)).
  - intros k l j [<-|[]]. now apply hv.
  - intros h E' r oh IH k ik. cbn [tm_vars] in ik. destruct (at_open_head_args _ _ _ _ _ oh) as (f & oa).
    apply sub_vars_list in ik as (a & ia & ka).
    destruct (at_open_args_in (oleaf_at ns po leaf fixed) fixed f (sub_len r) E' (sub_list r) a (length_sub_list r) oa ia) as [fa|la];
      [exact (hfx a k fa ka)|exact (IH a ia la k ka)].
Qed.
(* oleaf_at ns po reads the leaf test at the variables of t only *)
Lemma at_oleaf_ext leaf leaf' fixed t : (forall k, In k (tm_vars t) -> leaf (var k) = leaf' (var k)) -> oleaf_at ns po leaf fixed t = oleaf_at ns po leaf' fixed t.
Proof.
  revert t. apply (Tm_ind_mut K (fun _ => True) (fun t => (forall k, In k (tm_vars t) -> leaf (var k) = leaf' (var k)) -> oleaf_at ns po leaf fixed t = oleaf_at ns po leaf' fixed t)
    (fun _ => True) (fun r => forall a, In a (sub_list r) -> (forall k, In k (tm_vars a) -> leaf (var k) = leaf' (var k)) -> oleaf_at ns po leaf fixed a = oleaf_at ns po leaf' fixed a)
    (fun _ => True)); auto.
  - intros k h. exact (h k (or_introl eq_refl)).
  - intros h ix _ r IH ag. rewrite !at_oleaf_former. apply at_open_head_ext. intros a ia. apply IH; [exact ia|].
    intros k ka. apply ag. cbn [tm_vars]. exact (sub_list_vars r a k ia ka).
  - intros a [].
  - intros r IH a IHa b i. cbn [sub_list] in i. apply in_app_or in i as [i|[<-|[]]]; [now apply IH|exact IHa].
Qed.
Lemma at_oleaf_mono leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' a = true) ->
  forall t, oleaf_at ns po leaf fixed t = true -> oleaf_at ns po leaf' fixed' t = true.
Proof.
  intros hv hf. apply (at_oleaf_ind leaf fixed (fun t => oleaf_at ns po leaf' fixed' t = true)); [exact hv|].
  intros h E' r oh IH. rewrite at_oleaf_former. revert oh. apply (at_open_head_map _ _ _ _ (fun t => t)); [symmetry; apply map_id|exact hf|exact IH].
Qed.
(* under a substitution that sends the leaves to leaves and the fixed arguments to fixed ones *)
Lemma at_oleaf_subst leaf fixed leaf' fixed' (sg : Sub K) : (forall k, leaf (var k) = true -> oleaf_at ns po leaf' fixed' (subst_tm (var k) sg) = true) ->
  (forall a, fixed a = true -> fixed' (subst_tm a sg) = true) ->
  forall t, oleaf_at ns po leaf fixed t = true -> oleaf_at ns po leaf' fixed' (subst_tm t sg) = true.
Proof.
  intros hv hf. apply (at_oleaf_ind leaf fixed (fun t => oleaf_at ns po leaf' fixed' (subst_tm t sg) = true)); [exact hv|].
  intros h E' r oh IH. cbn [subst_tm]. rewrite at_oleaf_former. revert oh.
  apply (at_open_head_map _ _ _ _ (fun t => subst_tm t sg)); [apply sub_list_compose|exact hf|exact IH].
Qed.
(* A map g of terms that keeps variables and the formers of nested signatures, with their
   arguments mapped (the map of a table of definitions, and D) *)
Section OleafMapAt.
Context (sound : forall a b, same a b = true -> a = b) (refl : forall a, same a a = true).
Context (g : Tm K -> Tm K) (gC : Ctx K -> Ctx K) (gv : forall k, g (var k) = var k).
Context (gf : forall f i E' s, ns f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  exists s', g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (gC E') [] d_nil) s' /\
    sub_list s' = map g (sub_list s)).
Context (gn : forall f q' E', ns f q' E' = true -> ns f q' (gC E') = true)
  (gp : forall f q' E' j, po f q' E' j = true -> po f q' (gC E') j = true)
  (gs : forall q' E' i, sort_entry q' E' i = true -> sort_entry q' (gC E') i = true) (gl : forall E', len (gC E') = len E').
Lemma at_g_open_head leaf fixed leaf' fixed' t : open_head_at ns po leaf fixed t = true ->
  (forall a, fixed a = true -> fixed' (g a) = true) ->
  (forall a, In a (match t with former _ _ r => sub_list r | _ => [] end) -> leaf a = true -> leaf' (g a) = true) ->
  open_head_at ns po leaf' fixed' (g t) = true.
Proof.
  intros oh hf hl. destruct (at_open_head_elim sound _ _ _ oh) as (f & i & E' & r & -> & nsh & se & oa).
  destruct (gf f i E' r nsh se) as (r' & -> & lr). assert (ll : sub_len r' = sub_len r) by (rewrite <- !length_sub_list, lr; apply length_map).
  assert (se0 := se). unfold sort_entry in se0. apply andb_true_iff in se0 as [qi li].
  assert (il : i < len E') by (destruct (lookup E' i) eqn:e; [now apply lookup_below in e|discriminate]).
  rewrite <- ll. apply at_open_head_intro; [exact refl|rewrite gl; exact il|rewrite ll; now apply Nat.leb_le|rewrite ll; now apply gn|rewrite ll; now apply gs|].
  rewrite ll, lr. apply at_open_args_iff; [now rewrite length_map, length_sub_list|]. intros j a e.
  rewrite nth_error_map in e. destruct (nth_error (sub_list r) j) as [a0|] eqn:e0; [|discriminate]. injection e as <-.
  destruct (proj1 (at_open_args_iff _ _ _ _ _ _ (length_sub_list r)) oa j a0 e0) as [fa|[pj la]];
    [left; now apply hf|right; split; [now apply gp|apply hl; [exact (nth_error_In _ _ e0)|exact la]]].
Qed.
Lemma at_g_oleaf leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' (g a) = true) ->
  forall t, oleaf_at ns po leaf fixed t = true -> oleaf_at ns po leaf' fixed' (g t) = true.
Proof.
  intros hv hf. apply (at_oleaf_ind leaf fixed (fun t => oleaf_at ns po leaf' fixed' (g t) = true)).
  - intros k l. rewrite gv. exact (hv k l).
  - intros h E' r oh IH. destruct (at_open_head_elim sound _ _ _ oh) as (f & i & E'' & r' & e & nsh & se & _). rewrite e in oh |- *.
    destruct (gf f i E'' r' nsh se) as (r'' & ge & _). pose proof (at_g_open_head _ _ (oleaf_at ns po leaf' fixed') fixed' _ oh hf) as G.
    rewrite ge in G |- *. rewrite at_oleaf_former. apply G. injection e as _ _ <-. exact IH.
Qed.
(* the leaves of t are variables of g t *)
Lemma at_g_oleaf_vars leaf fixed (apart : forall a k, fixed a = true -> In k (tm_vars a) -> leaf (var k) = false) t :
  oleaf_at ns po leaf fixed t = true -> forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (g t)).
Proof.
  revert t. apply (at_oleaf_ind leaf fixed (fun t => forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (g t)))).
  - intros k _ j [<-|[]] _. rewrite gv. now left.
  - intros h E' r oh IH k ik lk. destruct (at_open_head_elim sound _ _ _ oh) as (f & i & E'' & r' & e & nsh & se & oa).
    injection e as -> -> ->. destruct (gf f i E'' r' nsh se) as (r'' & -> & lr). cbn [tm_vars] in ik |- *.
    apply sub_vars_list in ik as (a & ia & ka).
    destruct (at_open_args_in _ _ _ _ _ _ a (length_sub_list r') oa ia) as [fa|la].
    + rewrite (apart a k fa ka) in lk. discriminate.
    + apply sub_list_vars with (g a); [rewrite lr; now apply in_map|exact (IH a ia la k ka lk)].
Qed.
End OleafMapAt.
End OpenAt.
(* The same at the final level *)
Lemma open_args_iff : forall leaf fixed f q' E' ts, length ts = q' -> (open_args leaf fixed f q' E' ts = true <->
  forall j a, nth_error ts j = Some a -> fixed a = true \/ (param_open f q' E' j = true /\ leaf a = true)).
Proof. exact (at_open_args_iff param_open). Qed.
Lemma open_args_in : forall leaf fixed f q' E' ts a, length ts = q' -> open_args leaf fixed f q' E' ts = true -> In a ts -> fixed a = true \/ leaf a = true.
Proof. exact (at_open_args_in param_open). Qed.
Lemma open_head_ext : forall leaf leaf' fixed t, (forall a, In a (match t with former _ _ s => sub_list s | _ => [] end) -> leaf a = leaf' a) ->
  open_head leaf fixed t = open_head leaf' fixed t.
Proof. exact (at_open_head_ext nested_sig param_open). Qed.
Lemma open_head_map : forall leaf fixed leaf' fixed' (g : Tm K -> Tm K) h E' s s', sub_list s' = map g (sub_list s) ->
  (forall a, fixed a = true -> fixed' (g a) = true) -> (forall a, In a (sub_list s) -> leaf a = true -> leaf' (g a) = true) ->
  open_head leaf fixed (former h (d_ctx E' [] d_nil) s) = true -> open_head leaf' fixed' (former h (d_ctx E' [] d_nil) s') = true.
Proof. exact (at_open_head_map nested_sig param_open). Qed.
Lemma open_head_mono : forall leaf fixed leaf' fixed' t, (forall a, fixed a = true -> fixed' a = true) -> (forall a, leaf a = true -> leaf' a = true) ->
  open_head leaf fixed t = true -> open_head leaf' fixed' t = true.
Proof. exact (at_open_head_mono nested_sig param_open). Qed.
Lemma open_head_elim : forall (sound : forall a b, same a b = true -> a = b) leaf fixed t, open_head leaf fixed t = true ->
  exists f i E' s, t = former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s /\ nested_sig f (sub_len s) E' = true /\
    sort_entry (sub_len s) E' i = true /\ open_args leaf fixed f (sub_len s) E' (sub_list s) = true.
Proof. exact (at_open_head_elim nested_sig param_open). Qed.
Lemma open_head_intro : forall (refl : forall a, same a a = true) leaf fixed f i E' s, i < len E' -> sub_len s <= i ->
  nested_sig f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true -> open_args leaf fixed f (sub_len s) E' (sub_list s) = true ->
  open_head leaf fixed (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = true.
Proof. exact (at_open_head_intro nested_sig param_open). Qed.
Lemma oleaf_go : forall leaf fixed f' q' E' s, (fix go (r : Sub K) : bool := match r with
     | sub_empty => true
     | sub_extend r' a => go r' && (fixed a || (param_open f' q' E' (sub_len r') && oleaf leaf fixed a)) end) s =
  forallb (fun ja => fixed (snd ja) || (param_open f' q' E' (fst ja) && oleaf leaf fixed (snd ja))) (combine (seq 0 (sub_len s)) (sub_list s)).
Proof. exact (at_oleaf_go nested_sig param_open). Qed.
Lemma oleaf_eq : forall leaf fixed t, oleaf leaf fixed t = match t with var _ => leaf t | _ => open_head (oleaf leaf fixed) fixed t end.
Proof. exact (at_oleaf_eq nested_sig param_open). Qed.
Lemma oleaf_former : forall leaf fixed h ix r, oleaf leaf fixed (former h ix r) = open_head (oleaf leaf fixed) fixed (former h ix r).
Proof. exact (at_oleaf_former nested_sig param_open). Qed.
Lemma oleaf_var : forall leaf fixed k, oleaf leaf fixed (var k) = leaf (var k).
Proof. exact (at_oleaf_var nested_sig param_open). Qed.
Lemma oleaf_ind : forall leaf fixed (P : Tm K -> Prop), (forall k, leaf (var k) = true -> P (var k)) ->
  (forall h E' r, open_head (oleaf leaf fixed) fixed (former h (d_ctx E' [] d_nil) r) = true ->
     (forall a, In a (sub_list r) -> oleaf leaf fixed a = true -> P a) -> P (former h (d_ctx E' [] d_nil) r)) ->
  forall t, oleaf leaf fixed t = true -> P t.
Proof. exact (at_oleaf_ind nested_sig param_open). Qed.
Lemma open_head_args : forall leaf fixed h E' r, open_head leaf fixed (former h (d_ctx E' [] d_nil) r) = true ->
  exists f, open_args leaf fixed f (sub_len r) E' (sub_list r) = true.
Proof. exact (at_open_head_args nested_sig param_open). Qed.
Lemma oleaf_vars : forall leaf fixed (V : nat -> Prop), (forall k, leaf (var k) = true -> V k) -> (forall a k, fixed a = true -> In k (tm_vars a) -> V k) ->
  forall t, oleaf leaf fixed t = true -> forall k, In k (tm_vars t) -> V k.
Proof. exact (at_oleaf_vars nested_sig param_open). Qed.
Lemma oleaf_ext : forall leaf leaf' fixed t, (forall k, In k (tm_vars t) -> leaf (var k) = leaf' (var k)) -> oleaf leaf fixed t = oleaf leaf' fixed t.
Proof. exact (at_oleaf_ext nested_sig param_open). Qed.
Lemma oleaf_mono : forall leaf fixed leaf' fixed', (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' a = true) ->
  forall t, oleaf leaf fixed t = true -> oleaf leaf' fixed' t = true.
Proof. exact (at_oleaf_mono nested_sig param_open). Qed.
Lemma oleaf_subst : forall leaf fixed leaf' fixed' (sg : Sub K), (forall k, leaf (var k) = true -> oleaf leaf' fixed' (subst_tm (var k) sg) = true) ->
  (forall a, fixed a = true -> fixed' (subst_tm a sg) = true) ->
  forall t, oleaf leaf fixed t = true -> oleaf leaf' fixed' (subst_tm t sg) = true.
Proof. exact (at_oleaf_subst nested_sig param_open). Qed.
Section OleafMap.
Context (sound : forall a b, same a b = true -> a = b) (refl : forall a, same a a = true).
Context (g : Tm K -> Tm K) (gC : Ctx K -> Ctx K) (gv : forall k, g (var k) = var k).
Context (gf : forall f i E' s, nested_sig f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  exists s', g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (gC E') [] d_nil) s' /\
    sub_list s' = map g (sub_list s)).
Context (gn : forall f q' E', nested_sig f q' E' = true -> nested_sig f q' (gC E') = true)
  (gp : forall f q' E' j, param_open f q' E' j = true -> param_open f q' (gC E') j = true)
  (gs : forall q' E' i, sort_entry q' E' i = true -> sort_entry q' (gC E') i = true) (gl : forall E', len (gC E') = len E').
Lemma g_open_head : forall leaf fixed leaf' fixed' t, open_head leaf fixed t = true ->
  (forall a, fixed a = true -> fixed' (g a) = true) ->
  (forall a, In a (match t with former _ _ r => sub_list r | _ => [] end) -> leaf a = true -> leaf' (g a) = true) ->
  open_head leaf' fixed' (g t) = true.
Proof. exact (at_g_open_head nested_sig param_open sound refl g gC gf gn gp gs gl). Qed.
Lemma g_oleaf : forall leaf fixed leaf' fixed', (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' (g a) = true) ->
  forall t, oleaf leaf fixed t = true -> oleaf leaf' fixed' (g t) = true.
Proof. exact (at_g_oleaf nested_sig param_open sound refl g gC gv gf gn gp gs gl). Qed.
Lemma g_oleaf_vars : forall leaf fixed (apart : forall a k, fixed a = true -> In k (tm_vars a) -> leaf (var k) = false) t, oleaf leaf fixed t = true -> forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (g t)).
Proof. exact (at_g_oleaf_vars nested_sig param_open sound g gC gv gf). Qed.
End OleafMap.


Lemma list_former t ts : list_args t = Some ts -> exists h s, t = former h d_nil s.
Proof. destruct t as [|D A s|h ix s]; try discriminate. destruct ix; try discriminate. intros _. now exists h, s. Qed.
Lemma list_args_sub t ts : list_args t = Some ts -> exists h s, t = former h d_nil s /\ ts = sub_list s.
Proof.
  intros la. destruct (list_former _ _ la) as [h [s ->]]. exists h, s. split; [reflexivity|]. unfold list_args in la.
  destruct (_ && _); [now injection la as <-|discriminate].
Qed.
Lemma sub_uses_sub_list q s : sub_uses q s = existsb (uses_from q) (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_uses sub_list]. rewrite existsb_app, IH. cbn [existsb]. now rewrite orb_false_r. Qed.
(* The depth of formers: an entry, an end of an entry, a place of a list, an argument and the
   signature of a former are no deeper than where they are *)
Lemma nd_lookup E i A : lookup E i = Some A -> nd_ty A <= nd_ctx E.
Proof.
  induction E as [|E IH B]; cbn [lookup nd_ctx]; [discriminate|]. destruct (Nat.eqb i (len E)).
  - intros [= <-]. lia.
  - intros e. specialize (IH e). lia.
Qed.
Lemma tower_arr (B : Ty K) u v : B <> star -> tower (arr B u v) = option_map (fun '(ds, Sr, Tg) => (ds ++ [(true, u, v)], Sr, Tg)) (tower B).
Proof. destruct B; [intros []; reflexivity|reflexivity|reflexivity]. Qed.
Lemma nd_tower A : forall ds Sr Tg, tower A = Some (ds, Sr, Tg) -> nd_tm Sr <= nd_ty A /\ nd_tm Tg <= nd_ty A.
Proof.
  induction A as [|B IH t u g|B IH t u]; intros ds Sr Tg e; [discriminate| |].
  - destruct g as [|g]; [|destruct B; discriminate]. assert (hs : B = star \/ B <> star) by (destruct B; [left|right..]; easy).
    destruct hs as [->|hs].
    + cbn in e. injection e as <- <- <-. cbn [nd_ty]. lia.
    + rewrite tower_arr in e by exact hs. destruct (tower B) as [[[ds' Sr'] Tg']|]; [|discriminate]. cbn in e. injection e as _ <- <-.
      destruct (IH _ _ _ eq_refl) as [h1 h2]. cbn [nd_ty]. lia.
  - cbn [tower] in e. destruct (tower B) as [[[ds' Sr'] Tg']|]; [|discriminate]. cbn in e. injection e as _ <- <-.
    destruct (IH _ _ _ eq_refl) as [h1 h2]. cbn [nd_ty]. lia.
Qed.
Lemma nd_cshape A Sr Tg : (cshape_of A = Some (c_op Sr Tg) \/ exists ds, cshape_of A = Some (c_cells ds Sr Tg)) ->
  nd_tm Sr <= nd_ty A /\ nd_tm Tg <= nd_ty A.
Proof.
  intros h. assert (exists ds, tower A = Some (ds, Sr, Tg)) as [ds e]; [|exact (nd_tower A ds Sr Tg e)].
  unfold cshape_of in h. destruct A as [|B t u g|B t u]; [destruct h as [h|[? h]]; discriminate|..];
    destruct (tower _) as [[[ds S'] T']|]; try (destruct h as [h|[? h]]; discriminate); exists ds;
    destruct ds as [|d ds]; try destruct (upright _); destruct h as [h|[? h]]; try discriminate; injection h; intros; subst; reflexivity.
Qed.
Lemma nd_sub_list s a : In a (sub_list s) -> nd_tm a <= nd_sub s.
Proof.
  induction s as [|s IH t]; [intros []|]. cbn [sub_list nd_sub]. intros i. apply in_app_or in i as [i|[<-|[]]]; [specialize (IH i)|]; lia.
Qed.
Lemma nd_list_args t ts a : list_args t = Some ts -> In a ts -> nd_tm a <= nd_tm t.
Proof. intros la i. destruct (list_args_sub _ _ la) as (h & s & -> & ->). pose proof (nd_sub_list s a i). cbn [nd_tm]. lia. Qed.

(* A former's signature is read at the level of its formers inside: the tests at contexts
   less deep than d are all that matter for terms and contexts of depth d *)
Section LevelsLt.
Context (ns ns' : bool -> nat -> Ctx K -> bool) (po po' : bool -> nat -> Ctx K -> nat -> bool) (d : nat).
Hypothesis hn : forall f q E, nd_ctx E < d -> ns f q E = true -> ns' f q E = true.
Hypothesis hp : forall f q E j, nd_ctx E < d -> po f q E j = true -> po' f q E j = true.
Lemma open_head_at_trans leaf fixed leaf' fixed' h E' r :
  (forall f, ns f (sub_len r) E' = true -> ns' f (sub_len r) E' = true) ->
  (forall f j, po f (sub_len r) E' j = true -> po' f (sub_len r) E' j = true) ->
  (forall a, fixed a = true -> fixed' a = true) -> (forall a, In a (sub_list r) -> leaf a = true -> leaf' a = true) ->
  open_head_at ns po leaf fixed (former h (d_ctx E' [] d_nil) r) = true -> open_head_at ns' po' leaf' fixed' (former h (d_ctx E' [] d_nil) r) = true.
Proof.
  intros gn gp hf hl. unfold open_head_at. intros x. apply existsb_exists in x as [f [i x]]. apply existsb_exists. exists f. split; [exact i|].
  rewrite !andb_true_iff in x |- *. destruct x as [[x y] z]. split; [split; [now apply gn|exact y]|].
  unfold open_args_at in z |- *. rewrite forallb_forall in z |- *. intros [j a] ja. specialize (z _ ja). cbn [fst snd] in z |- *.
  apply orb_true_iff in z as [z|z]; apply orb_true_iff; [left; now apply hf|right]. apply andb_true_iff in z as [z1 z2].
  apply andb_true_iff. split; [now apply gp|apply hl; [exact (in_combine_r _ _ _ _ ja)|exact z2]].
Qed.
Lemma oleaf_lt leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' a = true) ->
  forall t, oleaf_at ns po leaf fixed t = true -> nd_tm t <= d -> oleaf_at ns' po' leaf' fixed' t = true.
Proof.
  intros hv hf. apply (at_oleaf_ind ns po leaf fixed (fun t => nd_tm t <= d -> oleaf_at ns' po' leaf' fixed' t = true)).
  - intros k l _. exact (hv k l).
  - intros h E' r oh IH lt. rewrite at_oleaf_former. revert oh. cbn [nd_tm nd_data] in lt. apply open_head_at_trans.
    + intros f. apply hn. lia.
    + intros f j. apply hp. lia.
    + exact hf.
    + intros a ia la. apply IH; [exact ia|exact la|]. pose proof (nd_sub_list r a ia). lia.
Qed.
Lemma open_lt leaf fixed leaf' fixed' t : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' a = true) ->
  nd_tm t <= d -> open_head_at ns po (oleaf_at ns po leaf fixed) fixed t = true -> open_head_at ns' po' (oleaf_at ns' po' leaf' fixed') fixed' t = true.
Proof.
  intros hv hf lt. destruct t as [k|D A r|h ix r]; [discriminate|discriminate|]. rewrite <- !at_oleaf_former. intros o. exact (oleaf_lt _ _ _ _ hv hf _ o lt).
Qed.
Lemma only_at_lt j t : nd_tm t <= d -> only_at_g ns po j t = true -> only_at_g ns' po' j t = true.
Proof.
  unfold only_at_g, at_j. destruct (mentions j t); cbn [negb orb]; [|reflexivity]. intros lt. destruct (list_args t) as [ts|] eqn:la.
  - rewrite !forallb_forall. intros h a ia. specialize (h a ia). destruct (mentions j a); cbn [negb orb] in h |- *; [|reflexivity].
    apply (oleaf_lt _ _ _ _ (fun k h => h) (fun a h => h) a h). pose proof (nd_list_args t ts a la ia). lia.
  - intros h. exact (oleaf_lt _ _ _ _ (fun k h => h) (fun a h => h) t h lt).
Qed.
Lemma param_open_lt f q E j : nd_ctx E <= d -> param_open_g ns po f q E j = true -> param_open_g ns' po' f q E j = true.
Proof.
  unfold param_open_g. rewrite !andb_true_iff, !forallb_forall. intros le [h1 h2]. split; [exact h1|]. intros e ie. specialize (h2 e ie).
  destruct (lookup E e) as [A|] eqn:lA; [|discriminate]. pose proof (nd_lookup _ _ _ lA) as lA'.
  destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:c; try exact h2;
    [destruct (nd_cshape A Sr Tg (or_introl c)) as [b1 b2]|destruct (nd_cshape A Sr Tg (or_intror (ex_intro _ ds c))) as [b1 b2]];
    destruct f; rewrite !andb_true_iff in h2 |- *; destruct h2 as [x y]; (split; [|]); try assumption; apply only_at_lt; try assumption; lia.
Qed.
Lemma nbasic_lt q E t p : nd_tm t <= d -> nbasic_g ns po q E t = Some p -> nbasic_g ns' po' q E t = Some p.
Proof.
  destruct t as [k|D A r|h ix r]; cbn [nbasic_g]; [auto|..]; intros lt; destruct (negb _); try exact (fun e => e);
    (destruct (open_head_at ns po _ _ _) eqn:o; [|discriminate]); rewrite (open_lt _ _ _ _ _ (fun k h => h) (fun a h => h) lt o); exact (fun e => e).
Qed.
Lemma nparts_lt q E ts ps : (forall a, In a ts -> nd_tm a <= d) -> nparts_g ns po q E ts = Some ps -> nparts_g ns' po' q E ts = Some ps.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps lt h; [exact h|]. cbn [nparts_g] in h |- *.
  destruct (nbasic_g ns po q E t) as [p|] eqn:c; [|discriminate]. rewrite (nbasic_lt _ _ _ _ (lt t (or_introl eq_refl)) c).
  destruct (nparts_g ns po q E ts) as [ps'|]; [|discriminate]. injection h as <-. rewrite (IH _ (fun a i => lt a (or_intror i)) eq_refl). reflexivity.
Qed.
Lemma nested_entry_lt f q E A : nd_ty A <= d -> nested_entry_g ns po f q E A = true -> nested_entry_g ns' po' f q E A = true.
Proof.
  unfold nested_entry_g. intros le. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:c; try exact (fun h => h).
  - destruct (nd_cshape A Sr Tg (or_introl c)) as [b1 b2].
    destruct (list_args Sr) as [ts|] eqn:la; destruct (nbasic_g ns po q E Tg) as [ct|] eqn:bt; try discriminate; rewrite (nbasic_lt _ _ Tg _ ltac:(lia) bt).
    + destruct (nparts_g ns po q E ts) as [ps|] eqn:np; [|discriminate].
      rewrite (nparts_lt _ _ _ _ (fun a i => Nat.le_trans _ _ _ (nd_list_args _ _ _ la i) (ltac:(lia) : nd_tm Sr <= d)) np). exact (fun h => h).
    + destruct (nbasic_g ns po q E Sr) as [cs|] eqn:bs; [|discriminate]. rewrite (nbasic_lt _ _ Sr _ ltac:(lia) bs). exact (fun h => h).
  - destruct (nd_cshape A Sr Tg (or_intror (ex_intro _ ds c))) as [b1 b2].
    destruct (nbasic_g ns po q E Sr) as [cs|] eqn:bs; [|discriminate]. destruct (nbasic_g ns po q E Tg) as [ct|] eqn:bt; [|discriminate].
    rewrite (nbasic_lt _ _ Sr _ ltac:(lia) bs), (nbasic_lt _ _ Tg _ ltac:(lia) bt). exact (fun h => h).
Qed.
Lemma nested_sig_lt f q E : nd_ctx E <= d -> nested_sig_g ns po f q E = true -> nested_sig_g ns' po' f q E = true.
Proof.
  unfold nested_sig_g. rewrite !andb_true_iff, !forallb_forall. intros le [l h]. split; [exact l|]. intros j i. specialize (h j i).
  destruct (lookup E j) as [A|] eqn:lA; [|discriminate]. apply nested_entry_lt; [pose proof (nd_lookup _ _ _ lA); lia|exact h].
Qed.
End LevelsLt.
(* Each level holds the one below, and the level S (nd_ctx E) is final at E *)
Lemma lv_succ n : (forall f q E, fst (lv n) f q E = true -> fst (lv (S n)) f q E = true) /\
  (forall f q E j, snd (lv n) f q E j = true -> snd (lv (S n)) f q E j = true).
Proof.
  induction n as [|n [IH1 IH2]]; [split; intros; discriminate|]. split.
  - intros f q E. exact (nested_sig_lt (fst (lv n)) (fst (lv (S n))) (snd (lv n)) (snd (lv (S n))) (nd_ctx E) (fun f q E _ h => IH1 f q E h) (fun f q E j _ h => IH2 f q E j h) f q E (le_n _)).
  - intros f q E j. exact (param_open_lt (fst (lv n)) (fst (lv (S n))) (snd (lv n)) (snd (lv (S n))) (nd_ctx E) (fun f q E _ h => IH1 f q E h) (fun f q E j _ h => IH2 f q E j h) f q E j (le_n _)).
Qed.
Lemma lv_le n m : n <= m -> (forall f q E, fst (lv n) f q E = true -> fst (lv m) f q E = true) /\
  (forall f q E j, snd (lv n) f q E j = true -> snd (lv m) f q E j = true).
Proof.
  induction 1 as [|m _ [IH1 IH2]]; [split; auto|]. destruct (lv_succ m) as [s1 s2]. split; intros; [apply s1, IH1|apply s2, IH2]; assumption.
Qed.
Lemma lv_final n : (forall f q E, fst (lv n) f q E = true -> nested_sig f q E = true) /\
  (forall f q E j, snd (lv n) f q E j = true -> param_open f q E j = true).
Proof.
  induction n as [|n [IH1 IH2]]; [split; intros; discriminate|].
  assert (gn : forall E f q E', nd_ctx E' < nd_ctx E -> fst (lv n) f q E' = true -> fst (lv (nd_ctx E)) f q E' = true).
  { intros E f q E' lt h. apply IH1 in h. exact (proj1 (lv_le (S (nd_ctx E')) (nd_ctx E) lt) f q E' h). }
  assert (gp : forall E f q E' j, nd_ctx E' < nd_ctx E -> snd (lv n) f q E' j = true -> snd (lv (nd_ctx E)) f q E' j = true).
  { intros E f q E' j lt h. apply IH2 in h. exact (proj2 (lv_le (S (nd_ctx E')) (nd_ctx E) lt) f q E' j h). }
  split.
  - intros f q E. exact (nested_sig_lt (fst (lv n)) (fst (lv (nd_ctx E))) (snd (lv n)) (snd (lv (nd_ctx E))) (nd_ctx E) (gn E) (gp E) f q E (le_n _)).
  - intros f q E j. exact (param_open_lt (fst (lv n)) (fst (lv (nd_ctx E))) (snd (lv n)) (snd (lv (nd_ctx E))) (nd_ctx E) (gn E) (gp E) f q E j (le_n _)).
Qed.
Lemma nested_sig_level f q E : nested_sig f q E = nested_sig_g (fst (lv (nd_ctx E))) (snd (lv (nd_ctx E))) f q E.
Proof. reflexivity. Qed.
Lemma param_open_level f q E j : param_open f q E j = param_open_g (fst (lv (nd_ctx E))) (snd (lv (nd_ctx E))) f q E j.
Proof. reflexivity. Qed.

(* A nested signature is a signature: its entries at a level below the final one are read
   by classify *)
Lemma classify_unused q E t : uses_from q t = false -> classify q E t = Some p_const.
Proof.
  destruct t as [j|D A r|h ix r]; cbn [classify]; intros u; [|now rewrite u..].
  cbn [uses_from] in u. unfold sort_at. rewrite u. cbn [andb]. apply Nat.leb_gt in u. destruct (Nat.ltb_spec j q); [reflexivity|lia].
Qed.
Lemma list_uses_classify q E t ts : list_args t = Some ts -> uses_from q t = true -> classify q E t = None.
Proof. intros la u. destruct (list_former _ _ la) as [h [s ->]]. cbn [classify]. rewrite u. reflexivity. Qed.
Section ToSignature.
Context (ns : bool -> nat -> Ctx K -> bool) (po : bool -> nat -> Ctx K -> nat -> bool).
Hypothesis hn : forall f q E, ns f q E = true -> nested_sig f q E = true.
Hypothesis hp : forall f q E j, po f q E j = true -> param_open f q E j = true.
Lemma nbasic_g_ext q E t k d : nbasic_g ns po q E t = Some (p_ext k d) -> False.
Proof.
  destruct t as [j| |]; cbn [nbasic_g]; [destruct (sort_at q E j); [discriminate|destruct (Nat.ltb j q); discriminate]|..];
    destruct (negb _); try discriminate; destruct (open_head_at _ _ _ _ _); discriminate.
Qed.
Lemma nbasic_g_sort q E t k : nbasic_g ns po q E t = Some (p_sort k) -> t = var k /\ sort_at q E k = true.
Proof.
  destruct t as [j| |]; cbn [nbasic_g]; [destruct (sort_at q E j) eqn:so; [now intros [= <-]|destruct (Nat.ltb j q); discriminate]|..];
    destruct (negb _); try discriminate; destruct (open_head_at _ _ _ _ _); discriminate.
Qed.
Lemma nbasic_g_classify q E t p : nbasic_g ns po q E t = Some p -> classify q E t = Some p.
Proof.
  destruct t as [j|D A r|h ix r]; cbn [nbasic_g classify]; [exact (fun e => e)| |]; destruct (negb (uses_from q _)); try exact (fun e => e).
  destruct (open_head_at ns po _ _ _) eqn:o; [|discriminate]. intros [= <-].
    assert (oh : open_head (open_leaf q E) (fun a => negb (uses_from q a)) (former h ix r) = true).
    { exact (open_lt ns nested_sig po param_open (nd_tm (former h ix r)) (fun f q E _ h => hn f q E h) (fun f q E j _ h => hp f q E j h)
        _ _ _ _ _ (fun k h => h) (fun a h => h) (le_n _) o). }
    unfold open_source. now rewrite oh.
Qed.
Lemma nparts_g_all q E ts ps : nparts_g ns po q E ts = Some ps -> all_parts q E ts = Some ps.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h; [exact h|]. cbn [nparts_g all_parts] in h |- *.
  destruct (nbasic_g ns po q E t) as [p|] eqn:c; [|discriminate]. destruct (nparts_g ns po q E ts) as [ps'|]; [|discriminate]. injection h as <-.
  rewrite (nbasic_g_classify _ _ _ _ c), (IH _ eq_refl). destruct p as [|k d| |]; [reflexivity|exfalso; exact (nbasic_g_ext _ _ _ _ _ c)|reflexivity..].
Qed.
Lemma nparts_g_uses q E ts ps : nparts_g ns po q E ts = Some ps -> nsorts ps <> 0 -> existsb (uses_from q) ts = true.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h n; cbn [nparts_g] in h; [injection h as <-; now destruct n|].
  destruct (nbasic_g ns po q E t) as [p|] eqn:c; [|discriminate]. destruct (nparts_g ns po q E ts) as [ps'|]; [|discriminate]. injection h as <-.
  cbn [existsb]. destruct p as [k| | |]; [destruct (nbasic_g_sort _ _ _ _ c) as [-> so]; cbn [uses_from]; unfold sort_at in so;
    apply andb_true_iff in so as [so _]; now rewrite so|..]; rewrite (IH ps' eq_refl n); apply orb_true_r.
Qed.
Lemma nested_entry_g_ok first q E A : nested_entry_g ns po first q E A = true -> entry_ok first q E A = true.
Proof.
  unfold nested_entry_g, entry_ok. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; try discriminate; [reflexivity| |].
  - unfold op_ends_ok. destruct (list_args Sr) as [ts|] eqn:la; destruct (nbasic_g ns po q E Tg) as [ct|] eqn:bt; try discriminate.
    + destruct (nparts_g ns po q E ts) as [ps|] eqn:np; [|discriminate]. destruct (uses_from q Sr) eqn:u.
      * rewrite (list_uses_classify _ _ _ _ la u). unfold list_parts. rewrite la, (nparts_g_all _ _ _ _ np), (nbasic_g_classify _ _ _ _ bt).
        unfold list_ok. destruct first; cbn [orb andb]; intros h.
        -- destruct ct; try discriminate. reflexivity.
        -- unfold nsorts in h. rewrite h. destruct ct as [|k d| |]; [reflexivity|exfalso; exact (nbasic_g_ext _ _ _ _ _ bt)|reflexivity..].
      * rewrite (classify_unused _ _ _ u). unfold ends_ok. rewrite (classify_unused _ _ _ u), (nbasic_g_classify _ _ _ _ bt). destruct first; intros h.
        -- destruct ct; try discriminate. reflexivity.
        -- exfalso. apply andb_true_iff in h as [h _]. apply Nat.eqb_eq in h. destruct (list_args_sub _ _ la) as (hd & s & -> & ->).
           cbn [uses_from] in u. rewrite sub_uses_sub_list, (nparts_g_uses _ _ _ _ np ltac:(lia)) in u. discriminate.
    + destruct (nbasic_g ns po q E Sr) as [cs|] eqn:bs; [|discriminate]. rewrite (nbasic_g_classify _ _ _ _ bs). unfold ends_ok.
      rewrite (nbasic_g_classify _ _ _ _ bs), (nbasic_g_classify _ _ _ _ bt).
      destruct ct as [|k d| |]; [|exfalso; exact (nbasic_g_ext _ _ _ _ _ bt)|..]; destruct first, cs; cbn [is_sort]; try discriminate; try reflexivity;
        exfalso; exact (nbasic_g_ext _ _ _ _ _ bs).
  - destruct (nbasic_g ns po q E Sr) as [cs|] eqn:bs; [|discriminate]. destruct (nbasic_g ns po q E Tg) as [ct|] eqn:bt; [|discriminate].
    unfold cell_source_ok, op_ends_ok. rewrite (nbasic_g_classify _ _ _ _ bs). cbn [andb].
    unfold ends_ok. rewrite (nbasic_g_classify _ _ _ _ bs), (nbasic_g_classify _ _ _ _ bt).
    destruct ct as [|k d| |]; [|exfalso; exact (nbasic_g_ext _ _ _ _ _ bt)|..]; destruct first, cs; cbn [is_sort]; try discriminate; try reflexivity;
      exfalso; exact (nbasic_g_ext _ _ _ _ _ bs).
Qed.
Lemma nested_sig_g_signature first q E : nested_sig_g ns po first q E = true -> signature first q E = true.
Proof.
  unfold nested_sig_g, signature. rewrite !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|]. intros j i. specialize (h j i).
  destruct (lookup E j); [now apply nested_entry_g_ok|exact h].
Qed.
End ToSignature.
Lemma nested_signature first q' E' : nested_sig first q' E' = true -> signature first q' E' = true.
Proof. rewrite nested_sig_level. apply nested_sig_g_signature; [exact (proj1 (lv_final _))|exact (proj2 (lv_final _))]. Qed.
Lemma nested_sig_len first q' E' : nested_sig first q' E' = true -> q' <= len E'.
Proof. intros h. apply nested_signature in h. unfold signature in h. apply andb_true_iff in h as [h _]. now apply Nat.leb_le. Qed.

(* A map of terms that keeps variables, lists, the shapes of entries and the formers of
   nested signatures keeps every level, and so the nested signatures and their open
   parameters (the map of a table of definitions, and D) *)
Lemma nbasic_g_const ns po q' E' t : uses_from q' t = false -> nbasic_g ns po q' E' t = Some p_const.
Proof.
  destruct t as [j| |]; cbn [nbasic_g]; intros u; [|now rewrite u..].
  cbn [uses_from] in u. unfold sort_at. rewrite u. cbn [andb]. apply Nat.leb_gt in u. destruct (Nat.ltb_spec j q'); [reflexivity|lia].
Qed.
Lemma nbasic_g_unused ns po q' E' t : nbasic_g ns po q' E' t = Some p_const -> uses_from q' t = false.
Proof.
  destruct t as [j| |]; cbn [nbasic_g].
  - destruct (sort_at q' E' j); [discriminate|]. destruct (Nat.ltb_spec j q'); [|discriminate]. intros _. cbn [uses_from]. now apply Nat.leb_gt.
  - destruct (uses_from q' _); [|reflexivity]. cbn [negb]. destruct (open_head_at _ _ _ _ _); discriminate.
  - destruct (uses_from q' _); [|reflexivity]. cbn [negb]. destruct (open_head_at _ _ _ _ _); discriminate.
Qed.
Lemma nparts_g_unused ns po q' E' ts : (forall a, In a ts -> uses_from q' a = false) -> exists ps, nparts_g ns po q' E' ts = Some ps.
Proof.
  induction ts as [|t ts IH]; intros u; [now exists []|]. cbn [nparts_g]. rewrite (nbasic_g_const _ _ _ _ _ (u t (or_introl eq_refl))).
  destruct (IH (fun a i => u a (or_intror i))) as [ps ->]. now exists (p_const :: ps).
Qed.
Lemma nbasic_g_open ns po q E t : nbasic_g ns po q E t = Some p_open ->
  uses_from q t = true /\ open_head_at ns po (oleaf_at ns po (carrier_leaf q E) (fun a => negb (uses_from q a))) (fun a => negb (uses_from q a)) t = true.
Proof.
  destruct t as [j|D A r|h ix r]; cbn [nbasic_g]; [destruct (sort_at q E j); [discriminate|destruct (Nat.ltb j q); discriminate]|..];
    destruct (uses_from q _); cbn [negb]; try discriminate; destruct (open_head_at _ _ _ _ _); try discriminate; now split.
Qed.
Lemma at_j_not_list ns po j u : at_j ns po j u = true -> list_args u = None.
Proof. destruct u as [|D A r|h ix r]; [reflexivity|reflexivity|]. destruct ix; [discriminate|reflexivity..]. Qed.
Lemma carrier_leaf_apart q E (a : Tm K) k : negb (uses_from q a) = true -> In k (tm_vars a) -> carrier_leaf q E (var k) = false.
Proof.
  intros fa ka. apply negb_true_iff in fa. rewrite (proj1 (proj2 (BrepNatural.uses_vars (K := K) q))) in fa. cbn [carrier_leaf]. unfold sort_at.
  destruct (Nat.leb q k) eqn:qk; [|reflexivity]. exfalso. assert (existsb (Nat.leb q) (tm_vars a) = true) as e by (apply existsb_exists; now exists k).
  rewrite e in fa. discriminate.
Qed.
Section MapLevels.
Context (sound : forall a b, same a b = true -> a = b) (refl : forall a, same a a = true).
Context (g : Tm K -> Tm K) (gT : Ty K -> Ty K) (gC : Ctx K -> Ctx K) (glev : list (bool * Tm K * Tm K) -> list (bool * Tm K * Tm K)).
Hypothesis gv : forall k, g (var k) = var k.
Hypothesis gvars : forall t, incl (tm_vars (g t)) (tm_vars t).
Hypothesis gtvars : forall A, incl (ty_vars (gT A)) (ty_vars A).
Hypothesis glookup : forall E i, lookup (gC E) i = option_map gT (lookup E i).
Hypothesis gl : forall E, len (gC E) = len E.
Hypothesis gcs : forall A c, cshape_of A = Some c -> cshape_of (gT A) = Some (match c with
  | c_sort => c_sort | c_op Sr Tg => c_op (g Sr) (g Tg) | c_cells ds Sr Tg => c_cells (glev ds) (g Sr) (g Tg) end).
Hypothesis glist : forall t ts, list_args t = Some ts -> list_args (g t) = Some (map g ts).
Hypothesis gs : forall q E i, sort_entry q E i = true -> sort_entry q (gC E) i = true.
Lemma g_mentions j t : mentions j t = false -> mentions j (g t) = false.
Proof.
  unfold mentions. intros h. apply not_true_iff_false. intros e. apply existsb_exists in e as [x [i e]]. apply not_true_iff_false in h. apply h.
  apply existsb_exists. exists x. split; [exact (gvars t x i)|exact e].
Qed.
Lemma g_ty_mentions j A : ty_mentions j A = false -> ty_mentions j (gT A) = false.
Proof.
  unfold ty_mentions. intros h. apply not_true_iff_false. intros e. apply existsb_exists in e as [x [i e]]. apply not_true_iff_false in h. apply h.
  apply existsb_exists. exists x. split; [exact (gtvars A x i)|exact e].
Qed.
Lemma g_uses q t : uses_from q t = false -> uses_from q (g t) = false.
Proof.
  rewrite !(proj1 (proj2 (BrepNatural.uses_vars (K := K) q))). intros no. apply not_true_iff_false. intros yes. apply not_true_iff_false in no. apply no.
  apply existsb_exists in yes as [x [here e]]. apply existsb_exists. exists x. split; [exact (gvars t x here)|exact e].
Qed.
Lemma g_sort_at q E i : sort_at q E i = true -> sort_at q (gC E) i = true.
Proof. exact (gs q E i). Qed.
Section At.
Context (ns : bool -> nat -> Ctx K -> bool) (po : bool -> nat -> Ctx K -> nat -> bool).
Hypothesis gf : forall f i E' s, ns f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  exists s', g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (gC E') [] d_nil) s' /\
    sub_list s' = map g (sub_list s).
Hypothesis gn : forall f q' E', ns f q' E' = true -> ns f q' (gC E') = true.
Hypothesis gp : forall f q' E' j, po f q' E' j = true -> po f q' (gC E') j = true.
Lemma g_at_j j t : at_j ns po j t = true -> at_j ns po j (g t) = true.
Proof.
  apply (at_g_oleaf ns po sound refl g gC gv gf gn gp gs gl); [exact (fun k h => h)|]. intros a h.
  apply negb_true_iff in h. apply negb_true_iff. now apply g_mentions.
Qed.
Lemma g_only_at j t : only_at_g ns po j t = true -> only_at_g ns po j (g t) = true.
Proof.
  unfold only_at_g. destruct (mentions j t) eqn:mj; [|now rewrite (g_mentions _ _ mj)]. cbn [negb orb]. intros h. apply orb_true_iff; right.
  destruct (list_args t) as [ts|] eqn:la.
  - rewrite (glist _ _ la). rewrite forallb_forall in h |- *. intros a' ia'. apply in_map_iff in ia' as [a [<- ia]]. specialize (h a ia).
    destruct (mentions j a) eqn:ma; [|now rewrite (g_mentions _ _ ma)]. cbn [negb orb] in h. apply orb_true_iff; right. now apply g_at_j.
  - apply g_at_j in h. now rewrite (at_j_not_list _ _ _ _ h).
Qed.
Lemma g_param_open f q' E' j : param_open_g ns po f q' E' j = true -> param_open_g ns po f q' (gC E') j = true.
Proof.
  unfold param_open_g. rewrite gl, !andb_true_iff, !forallb_forall. intros [h1 h2]. split.
  - intros k ik. specialize (h1 k ik). rewrite glookup. destruct (lookup E' k) as [A|]; [|discriminate]. cbn [option_map].
    apply negb_true_iff in h1. apply negb_true_iff. now apply g_ty_mentions.
  - intros e ie. specialize (h2 e ie). rewrite glookup. destruct (lookup E' e) as [A|]; [|discriminate]. cbn [option_map].
    destruct (cshape_of A) as [sh|] eqn:c; [|discriminate]. rewrite (gcs _ _ c).
    destruct sh as [|Sr Tg|ds Sr Tg]; [reflexivity|..]; destruct f; rewrite !andb_true_iff in h2 |- *; destruct h2 as [a b];
      (split; [try (now apply g_only_at); apply negb_true_iff; apply negb_true_iff in a; now apply g_mentions|
               try (now apply g_only_at); apply negb_true_iff; apply negb_true_iff in b; now apply g_mentions]).
Qed.
(* a former applied over E′ that uses E′ still does after the map *)
Lemma g_open_uses q E t : open_head_at ns po (oleaf_at ns po (carrier_leaf q E) (fun a => negb (uses_from q a))) (fun a => negb (uses_from q a)) t = true ->
  uses_from q t = true -> uses_from q (g t) = true.
Proof.
  intros oh u. assert (ol : oleaf_at ns po (carrier_leaf q E) (fun a => negb (uses_from q a)) t = true).
  { destruct t as [|D A r|h ix r]; try discriminate. rewrite at_oleaf_former. exact oh. }
  rewrite (proj1 (proj2 (BrepNatural.uses_vars (K := K) q))) in u |- *. apply existsb_exists in u as [k [ik qk]].
  assert (ck : carrier_leaf q E (var k) = true).
  { assert (hv : forall j, carrier_leaf q E (var j) = true -> j < q \/ carrier_leaf q E (var j) = true) by (intros j l; now right).
    assert (hf : forall (a : Tm K) j, negb (uses_from q a) = true -> In j (tm_vars a) -> j < q \/ carrier_leaf q E (var j) = true).
    2:{ destruct (at_oleaf_vars ns po _ _ (fun k => k < q \/ carrier_leaf q E (var k) = true) hv hf t ol k ik) as [l|l]; [apply Nat.leb_le in qk; lia|exact l]. }
    intros a j fa ja. left. apply negb_true_iff in fa. rewrite (proj1 (proj2 (BrepNatural.uses_vars (K := K) q))) in fa. apply Nat.leb_gt. destruct (Nat.leb q j) eqn:e; [|reflexivity].
      assert (existsb (Nat.leb q) (tm_vars a) = true) as e' by (apply existsb_exists; now exists j). rewrite e' in fa. discriminate. }
  apply existsb_exists. exists k. split; [|exact qk]. exact (at_g_oleaf_vars ns po sound g gC gv gf _ _ (carrier_leaf_apart q E) t ol k ik ck).
Qed.
Lemma g_nbasic q' E' t p : nbasic_g ns po q' E' t = Some p -> nbasic_g ns po q' (gC E') (g t) = Some p.
Proof.
  destruct t as [j|D A r|h ix r].
  - rewrite gv. cbn [nbasic_g]. destruct (sort_at q' E' j) eqn:so; [now rewrite (g_sort_at _ _ _ so)|].
    destruct (Nat.ltb j q') eqn:l; [|discriminate]. apply Nat.ltb_lt in l. intros h.
    assert (sort_at q' (gC E') j = false) as -> by (unfold sort_at; now rewrite (proj2 (Nat.leb_gt q' j) l)).
    rewrite <- h. destruct (Nat.ltb_spec j q'); [reflexivity|lia].
  - cbn [nbasic_g]. destruct (uses_from q' _) eqn:u; [|intros [= <-]; now apply nbasic_g_const, g_uses].
    cbn [negb]. destruct (open_head_at _ _ _ _ _) eqn:o; discriminate.
  - cbn [nbasic_g]. destruct (uses_from q' _) eqn:u; [|intros [= <-]; now apply nbasic_g_const, g_uses].
    cbn [negb]. destruct (open_head_at ns po _ _ _) eqn:o; [|discriminate]. intros [= <-].
    pose proof (g_open_uses _ _ _ o u) as u'.
    destruct (at_open_head_elim ns po sound _ _ _ o) as (f & i & E'' & s & e & _ & se & _). rewrite e in o, u' |- *.
    assert (o' : open_head_at ns po (oleaf_at ns po (carrier_leaf q' (gC E')) (fun a => negb (uses_from q' a))) (fun a => negb (uses_from q' a))
      (g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E'' [] d_nil) s)) = true).
    { apply (at_g_open_head ns po sound refl g gC gf gn gp gs gl _ _ _ _ _ o).
      - intros a fa. apply negb_true_iff in fa. apply negb_true_iff. now apply g_uses.
      - intros a _. apply (at_g_oleaf ns po sound refl g gC gv gf gn gp gs gl); [intros k; exact (g_sort_at q' E' k)|].
        intros a0 fa. apply negb_true_iff in fa. apply negb_true_iff. now apply g_uses. }
    destruct (at_open_head_elim ns po sound _ _ _ o') as (f' & i' & E3 & s3 & e3 & _). rewrite e3 in u', o' |- *. cbn [nbasic_g].
    rewrite u'. cbn [negb]. now rewrite o'.
Qed.
Lemma g_nparts q' E' ts ps : nparts_g ns po q' E' ts = Some ps -> nparts_g ns po q' (gC E') (map g ts) = Some ps.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h; [exact h|]. cbn [nparts_g map] in h |- *.
  destruct (nbasic_g ns po q' E' t) as [p|] eqn:c; [|discriminate]. rewrite (g_nbasic _ _ _ _ c).
  destruct (nparts_g ns po q' E' ts) as [ps'|]; [|discriminate]. injection h as <-. now rewrite (IH _ eq_refl).
Qed.
Lemma g_nested_entry f q' E' A : nested_entry_g ns po f q' E' A = true -> nested_entry_g ns po f q' (gC E') (gT A) = true.
Proof.
  unfold nested_entry_g. destruct (cshape_of A) as [sh|] eqn:c; [|discriminate]. rewrite (gcs _ _ c).
  destruct sh as [|Sr Tg|ds Sr Tg]; [reflexivity| |].
  - destruct (nbasic_g ns po q' E' Tg) as [ct|] eqn:bt; [|destruct (list_args Sr); discriminate]. rewrite (g_nbasic _ _ _ _ bt).
    destruct (list_args Sr) as [ts|] eqn:la.
    + rewrite (glist _ _ la). destruct (nparts_g ns po q' E' ts) as [ps|] eqn:np; [|discriminate]. now rewrite (g_nparts _ _ _ _ np).
    + destruct (nbasic_g ns po q' E' Sr) as [cs|] eqn:bs; [|discriminate]. destruct (list_args (g Sr)) as [ts'|] eqn:la'.
      * (* g Sr is a list: Sr is then an object over the parameters *)
        assert (cs = p_const) as ->.
        { destruct cs as [k|k d| |]; [| |reflexivity|].
          - destruct (nbasic_g_sort ns po _ _ _ _ bs) as [-> _]. rewrite gv in la'. discriminate.
          - exfalso. exact (nbasic_g_ext ns po _ _ _ _ _ bs).
          - destruct (nbasic_g_open _ _ _ _ _ bs) as [_ o].
            destruct (at_open_head_elim ns po sound _ _ _ o) as (f' & i' & E3 & s3 & e3 & ns3 & se3 & _). rewrite e3 in la'.
              destruct (gf _ _ _ _ ns3 se3) as (s' & ge & _). rewrite ge in la'. discriminate. }
        pose proof (nbasic_g_unused _ _ _ _ _ bs) as u. destruct (list_args_sub _ _ la') as (hd & s & e & ->).
        assert (uses_from q' (g Sr) = false) as u' by now apply g_uses. rewrite e in u'. cbn [uses_from] in u'. rewrite sub_uses_sub_list in u'.
        destruct (nparts_g_unused ns po q' (gC E') (sub_list s)) as [ps ->].
        { intros a ia. destruct (uses_from q' a) eqn:ua; [|reflexivity]. assert (existsb (uses_from q') (sub_list s) = true) as x by (apply existsb_exists; now exists a).
          rewrite x in u'. discriminate. }
        destruct f; cbn [is_sort]; [exact (fun h => h)|discriminate].
      * now rewrite (g_nbasic _ _ _ _ bs).
  - destruct (nbasic_g ns po q' E' Sr) as [cs|] eqn:bs; [|discriminate]. destruct (nbasic_g ns po q' E' Tg) as [ct|] eqn:bt; [|discriminate].
    now rewrite (g_nbasic _ _ _ _ bs), (g_nbasic _ _ _ _ bt).
Qed.
Lemma g_nested_sig_at f q' E' : nested_sig_g ns po f q' E' = true -> nested_sig_g ns po f q' (gC E') = true.
Proof.
  unfold nested_sig_g. rewrite gl, !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|].
  intros j inj. specialize (h j inj). rewrite glookup. destruct (lookup E' j); [|discriminate]. now apply g_nested_entry.
Qed.
End At.
(* The levels: the formers of nested signatures go to formers at the mapped signatures when
   these are nested signatures too *)
Hypothesis himg : forall f i E' s, nested_sig f (sub_len s) E' = true -> nested_sig f (sub_len s) (gC E') = true -> sort_entry (sub_len s) E' i = true ->
  exists s', g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (gC E') [] d_nil) s' /\
    sub_list s' = map g (sub_list s).
Lemma g_lv n : (forall f q E, fst (lv n) f q E = true -> fst (lv n) f q (gC E) = true) /\
  (forall f q E j, snd (lv n) f q E j = true -> snd (lv n) f q (gC E) j = true).
Proof.
  induction n as [|n [IH1 IH2]]; [split; intros; discriminate|].
  assert (gf : forall f i E' s, fst (lv n) f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
    exists s', g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (gC E') [] d_nil) s' /\
      sub_list s' = map g (sub_list s)).
  { intros f i E' s h se. apply himg; [exact (proj1 (lv_final n) _ _ _ h)|exact (proj1 (lv_final n) _ _ _ (IH1 _ _ _ h))|exact se]. }
  split.
  - intros f q E. exact (g_nested_sig_at (fst (lv n)) (snd (lv n)) gf IH1 IH2 f q E).
  - intros f q E j. exact (g_param_open (fst (lv n)) (snd (lv n)) gf IH1 IH2 f q E j).
Qed.
(* a map that keeps the depth of formers or not: the final level at E is a level at gC E *)
Lemma g_nested_sig f q E : nested_sig f q E = true -> nested_sig f q (gC E) = true.
Proof. intros h. exact (proj1 (lv_final _) _ _ _ (proj1 (g_lv _) _ _ _ h)). Qed.
Lemma g_param_open_top f q E j : param_open f q E j = true -> param_open f q (gC E) j = true.
Proof. intros h. exact (proj2 (lv_final _) _ _ _ _ (proj2 (g_lv _) _ _ _ _ h)). Qed.
End MapLevels.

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
(* S(h) ; g at an operation g : ⟪T₁ … Tₙ⟫ → Z with a list source: the map hs i at each slot i
   that holds a carrier (h_X) or a former applied to carriers (1⟨h⟩ by (nat)) put into it, by
   planar substitution (mm_psub i 0 (n − 1 − i)), from left to right. cur is the list as it
   stands, sa the list over σ. *)
Definition carries (p : part) : bool := match p with p_sort _ | p_open => true | _ => false end.
Definition psub_at (i n : nat) (cur sa : list (Tm K)) (Z f g : Tm K) : Tm K :=
  former (mm (Multimap.mm_psub i 0 (n - S i))) d_nil
    (sb (firstn i cur ++ [nth i cur (var 0)] ++ skipn (S i) cur ++ [nth i sa (var 0); Z; f; g])).
Definition lpre (ps : list part) (sa sb_ : list (Tm K)) (hs : nat -> Tm K) (Z g : Tm K) : Tm K :=
  let n := length ps in
  snd (fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur, psub_at i n cur sa Z f (hs i))
         else (cur, f)) (seq 0 n) (sb_, g)).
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
   At n = 1 this is whiskL. [wlvl] builds h ◃ – level by level. A level of → is a
   coherence of CaTT over the context of the levels so far, all of →, so a pasting
   scheme. A level of ≡ is induction on ≡ (Core/ContractInduction.v): on
   k : u ≡ v it sends k to refl at h ◃ u, so its row has no side condition. No
   level of → comes after one of ≡ (S130), so these are the only cases. *)
Fixpoint wtys (dirs : list bool) (k : nat) : Ty K := match k with
  | 0 => obs2 1 3
  | S j => rel (nth j dirs true) (wtys dirs j) (var (4 + 2 * j)) (var (5 + 2 * j)) end.
Definition wctx (dirs : list bool) : Ctx K :=
  let n := length dirs in
  cx ([star; star; obs2 0 1; star] ++ flat_map (fun j => [wtys dirs j; wtys dirs j]) (seq 0 n) ++ [wtys dirs n]).
Fixpoint wlvl (dirs : list bool) (k : nat) : Ty K * (Tm K -> Tm K) := match k with
  | 0 => (obs2 0 3, fun t => comp (var 0) (var 1) (var 2) (var 3) t)
  | S j => let '(R, W) := wlvl dirs j in
      let u := var (4 + 2 * j) in let v := var (5 + 2 * j) in
      if nth j dirs true then
        let R' := arr R (W u) (W v) in
        (R', fun t => coh (wctx (firstn (S j) dirs)) R' (sb ([var 0; var 1; var 2; var 3] ++ map var (seq 4 (2 * S j)) ++ [t])))
      else
        let R' := eqv R (W u) (W v) in
        (R', fun t => ind cell (wctx (firstn j dirs)) (wtys dirs j) u R' false
                        (sub_extend (sub_extend (sub_extend (ids (5 + 2 * j)) v) t) (refl_ cell R (W u)))) end.
(* h ◃ c, the generic whiskering at the arguments *)
Definition whiskN (dirs : list bool) (w x h y : Tm K) (uvs : list (Tm K * Tm K)) (c : Tm K) : Tm K :=
  subst_tm (snd (wlvl dirs (length dirs)) (var (4 + 2 * length dirs))) (sb ([w; x; h; y] ++ flat_map (fun '(u, v) => [u; v]) uvs ++ [c])).

(* The same at a list source ⟪T₁ … Tₙ⟫, where every level is of type ≡. Over a base: the
   context pre, of length m, and the type B₀ of the pairs at level 0; R₀ and W₀ are the type
   and the whiskering at level 0. [etys] are the types of the pairs, [ectx] the context of
   the levels up to k, and each level is induction on ≡ as in [wlvl]. *)
Fixpoint etys (m : nat) (B0 : Ty K) (k : nat) : Ty K := match k with
  | 0 => B0
  | S j => eqv (etys m B0 j) (var (m + 2 * j)) (var (S (m + 2 * j))) end.
Definition ectx (pre : list (Ty K)) (B0 : Ty K) (k : nat) : Ctx K :=
  cx (pre ++ flat_map (fun j => [etys (length pre) B0 j; etys (length pre) B0 j]) (seq 0 k) ++ [etys (length pre) B0 k]).
Fixpoint elvl (pre : list (Ty K)) (B0 R0 : Ty K) (W0 : Tm K -> Tm K) (k : nat) : Ty K * (Tm K -> Tm K) := match k with
  | 0 => (R0, W0)
  | S j => let '(R, W) := elvl pre B0 R0 W0 j in
      let u := var (length pre + 2 * j) in let v := var (S (length pre + 2 * j)) in
      let R' := eqv R (W u) (W v) in
      (R', fun t => ind cell (ectx pre B0 j) (etys (length pre) B0 j) u R' false
                      (sub_extend (sub_extend (sub_extend (ids (S (length pre + 2 * j))) v) t) (refl_ cell R (W u)))) end.
(* The base at a list of n slots: b_i : ⋆ (i < n), a_i : ⋆, h_i : a_i → b_i, Z : ⋆. Level 0
   is lpre at the slots that hold a carrier; the other slots keep b_i. *)
Definition lslots (n : nat) : list (Ty K) := repeat star n ++ repeat star n ++ map (fun i => obs2 (n + i) i) (seq 0 n) ++ [star].
Definition lgen (n : nat) (vs : list (Tm K)) : Tm K := former (mm (Multimap.mm_list (n - 2))) d_nil (sb vs).
Definition lsrc (ps : list part) : list (Tm K) :=
  map (fun i => if carries (nth i ps p_const) then var (length ps + i) else var i) (seq 0 (length ps)).
Definition gparts (ps : list part) : list part :=
  map (fun i => if carries (nth i ps p_const) then p_sort i else p_const) (seq 0 (length ps)).
Definition llvl (ps : list part) (k : nat) : Ty K * (Tm K -> Tm K) :=
  let n := length ps in
  elvl (lslots n) (arr star (lgen n (map var (seq 0 n))) (var (3 * n))) (arr star (lgen n (lsrc ps)) (var (3 * n)))
    (fun t => lpre (gparts ps) (lsrc ps) (map var (seq 0 n)) (fun i => var (2 * n + i)) (var (3 * n)) t) k.
(* The slots at the arguments: sa over σ, sb_ over τ, hs the maps at the slots. A slot
   that holds an object over Γ is read over σ on both sides: it is the same object over τ,
   since every caller passes σ and τ that agree on Γ (and a row that did not would not be
   typed, Typing.v `given`). *)
Definition linst (ps : list part) (sa sb_ : list (Tm K)) (hs : nat -> Tm K) (Z : Tm K) : list (Tm K) :=
  let n := length ps in
  map (fun i => if carries (nth i ps p_const) then nth i sb_ (var 0) else nth i sa (var 0)) (seq 0 n)
      ++ map (fun i => nth i sa (var 0)) (seq 0 n)
      ++ map (fun i => if carries (nth i ps p_const) then hs i else unit_ star (nth i sa (var 0))) (seq 0 n) ++ [Z].
Definition lwhisk (ps : list part) (sa sb_ : list (Tm K)) (hs : nat -> Tm K) (Z : Tm K) (uvs : list (Tm K * Tm K)) (c : Tm K) : Tm K :=
  subst_tm (snd (llvl ps (length uvs)) (var (S (3 * length ps) + 2 * length uvs)))
    (sb (linst ps sa sb_ hs Z ++ flat_map (fun '(u, v) => [u; v]) uvs ++ [c])).
Definition ltype (ps : list part) (sa sb_ : list (Tm K)) (hs : nat -> Tm K) (Z : Tm K) (uvs : list (Tm K * Tm K)) : Ty K :=
  subst_ty (fst (llvl ps (length uvs))) (sb (linst ps sa sb_ hs Z ++ flat_map (fun '(u, v) => [u; v]) uvs)).

(* The levels of a tower: their directions, their ends, and the ends moved along τ *)
Definition dirs_of (ds : list (bool * Tm K * Tm K)) : list bool := map (fun '(d, _, _) => d) ds.
Definition ends_of (ds : list (bool * Tm K * Tm K)) : list (Tm K * Tm K) := map (fun '(_, u, v) => (u, v)) ds.
Definition at_tgt (tgt : Sub K) (ds : list (bool * Tm K * Tm K)) : list (bool * Tm K * Tm K) :=
  map (fun '(d, u, v) => (d, subst_tm u tgt, subst_tm v tgt)) ds.

Definition mk_row ps ar res : row K := {| premises := ps; arity := ar; result := res |}.

(* S(h) ; c for c : A[tgt], where A is the type of an entry of E and hm k is the map at
   the carrier k: composition at an operation, whiskering at a cell, nothing when the
   source is over Γ *)
Definition one (a : Tm K) : Tm K := unit_ star a.
(* S(h) : S(A) → S(B) at a source S: h_X at a carrier, 1⟨h⟩ at an extended carrier (by (nat)
   at C := (S(A) ▸ S(B)) over the entries up to d, at p := 1) and at a former applied to
   carriers (the same, over the entries up to its last variable), nothing over Γ *)
Definition tsub q j : Sub K := extend_sub (ids q) j (j - q).
Definition hv q j k : Tm K := var (j + (j - q) + (k - q)).
Definition prefix_args q (E : Ctx K) e (src tgt : Sub K) (hm hc : nat -> Tm K) (p : Tm K) : Sub K :=
  let comp_at k := match lookup E k with Some star => hm k | _ => hc k end in
  sub_extend
    (fold_left (fun s k => sub_extend s (comp_at k)) (seq q (e - q))
      (fold_left (fun s k => sub_extend s (subst_tm (var k) tgt)) (seq q (e - q))
         (fold_left (fun s k => sub_extend s (subst_tm (var k) src)) (seq q (e - q)) (ids q))))
    p.
Definition ext_index q (E : Ctx K) d (Sr : Tm K) : Data K :=
  let j := S d in d_ctx (Brep.take j E) [] (d_ty (arr star Sr (subst_tm Sr (tsub q j))) d_nil).
(* The naturality prefix includes each free variable of the expression.
   In particular it includes operation entries when the expression depends
   on a map. The prefix also contains the parameter context. *)
Definition open_top q (E : Ctx K) (t : Tm K) : nat :=
  fold_left (fun j k => Nat.max j (S k)) (tm_vars t) q.
Definition open_index q (E : Ctx K) (Sr : Tm K) : Data K :=
  let j := open_top q E Sr in d_ctx (Brep.take j E) [] (d_ty (arr star Sr (subst_tm Sr (tsub q j))) d_nil).
Definition open_action q E (src tgt : Sub K) (hm hc : nat -> Tm K) (t : Tm K) : Tm K :=
  former (st (mk_st s_nat true q 0)) (open_index q E t)
    (prefix_args q E (open_top q E t) src tgt hm hc (one (subst_tm t src))).

Definition open_action_beta q (E : Ctx K) (t : Tm K) : Tm K :=
  former (st (mk_st s_nat_beta true q 0)) (open_index q E t)
    (sub_extend (ids (open_top q E t)) (one t)).

Definition shat q E (src tgt : Sub K) (hm hc : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with
  | Some (p_sort k) => Some (hm k)
  | Some (p_ext k d) =>
      Some (former (st (mk_st s_nat true q 0)) (ext_index q E d t) (prefix_args q E (S d) src tgt hm hc (one (subst_tm t src))))
  | Some p_open => Some (open_action q E src tgt hm hc t)
  | _ => None
  end.
Lemma sub_uses_args q (s : Sub K) : sub_uses q s = existsb (uses_from q) (sub_list s).
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_uses sub_list]. rewrite existsb_app, IH. cbn [existsb]. now rewrite orb_false_r. Qed.
Lemma carrier_leaf_fixed q (E : Ctx K) a : uses_from q a = false -> carrier_leaf q E a = false.
Proof. destruct a as [k| |]; [|reflexivity..]. cbn [uses_from carrier_leaf]. intros u. unfold sort_at. now rewrite u. Qed.
Lemma filter_leaf_map q (E E' : Ctx K) (g : Tm K -> Tm K) l : (forall a, In a l -> carrier_leaf q E' (g a) = carrier_leaf q E a) ->
  length (filter (carrier_leaf q E') (map g l)) = length (filter (carrier_leaf q E) l).
Proof.
  induction l as [|a l IH]; intros h; [reflexivity|]. cbn [map filter]. rewrite (h a (or_introl eq_refl)).
  destruct (carrier_leaf q E a); cbn [length]; rewrite IH; auto; intros b i; exact (h b (or_intror i)).
Qed.
Lemma fold_dependency_ge l j :
  j <= fold_left (fun j k => Nat.max j (S k)) l j.
Proof.
  revert j. induction l as [|a l IH]; intros j; [reflexivity|].
  cbn [fold_left]. etransitivity; [apply Nat.le_max_l|apply IH].
Qed.

Lemma fold_dependency_in l j k : In k l ->
  k < fold_left (fun j k => Nat.max j (S k)) l j.
Proof.
  revert j. induction l as [|a l IH]; intros j i; [contradiction|].
  cbn [fold_left]. destruct i as [->|i]; [|now apply IH].
  eapply Nat.lt_le_trans; [|apply fold_dependency_ge].
  apply Nat.lt_le_trans with (m := S k); [lia|apply Nat.le_max_r].
Qed.

Lemma fold_dependency_le l j n :
  j <= n -> (forall k, In k l -> k < n) ->
  fold_left (fun j k => Nat.max j (S k)) l j <= n.
Proof.
  revert j. induction l as [|a l IH]; intros j jn h; [exact jn|].
  cbn [fold_left]. apply IH.
  - apply Nat.max_lub; [exact jn|]. specialize (h a (or_introl eq_refl)). lia.
  - intros k i. apply h. now right.
Qed.

Lemma sort_at_len q (E : Ctx K) k : sort_at q E k = true -> k < len E.
Proof. unfold sort_at. destruct (lookup E k) eqn:l; [intros _; exact (lookup_below _ _ _ l)|now rewrite andb_false_r]. Qed.

Lemma open_top_le q (E : Ctx K) t : q <= len E ->
  (forall k, In k (tm_vars t) -> k < len E) -> open_top q E t <= len E.
Proof. apply fold_dependency_le. Qed.

Lemma open_top_ge q (E : Ctx K) t : q <= open_top q E t.
Proof. apply fold_dependency_ge. Qed.

Lemma open_top_in q (E : Ctx K) t k : In k (tm_vars t) -> k < open_top q E t.
Proof. apply fold_dependency_in. Qed.

Lemma open_top_lub q (E E' : Ctx K) t t' :
  (forall k, In k (tm_vars t) -> q <= k -> In k (tm_vars t')) ->
  open_top q E t <= open_top q E' t'.
Proof.
  intros h. apply fold_dependency_le; [apply open_top_ge|].
  intros k ik. destruct (Nat.le_gt_cases q k) as [qk|kq].
  - apply open_top_in. now apply h.
  - eapply Nat.lt_le_trans; [exact kq|apply open_top_ge].
Qed.

(* The current grammar accepts only carrier variables in open positions.
   This gives a bound even before a separate term-typing premise is used. *)
Lemma open_source_variables q E t :
  open_head (open_leaf q E) (fun a => negb (uses_from q a)) t = true ->
  forall k, In k (tm_vars t) -> k < q \/ sort_at q E k = true.
Proof.
  intros oh.
  assert (ol : oleaf (carrier_leaf q E) (fun a => negb (uses_from q a)) t = true).
  { destruct t as [|D A r|h ix r]; try discriminate. rewrite oleaf_former. exact oh. }
  apply (oleaf_vars (carrier_leaf q E) (fun a => negb (uses_from q a))
    (fun k => k < q \/ sort_at q E k = true) (fun k l => or_intror l)) with (t := t);
    [|exact ol].
  intros a j fa ja. left. apply negb_true_iff in fa.
  rewrite (proj1 (proj2 (BrepNatural.uses_vars q))) in fa.
  apply Nat.leb_gt. destruct (Nat.leb q j) eqn:e; [|reflexivity].
  assert (existsb (Nat.leb q) (tm_vars a) = true) as e'
    by (apply existsb_exists; now exists j). rewrite e' in fa. discriminate.
Qed.

Lemma classified_open_scope q E t :
  classify q E t = Some p_open -> q <= len E ->
  forall k, In k (tm_vars t) -> k < len E.
Proof.
  intros c qe. destruct (classify_open _ _ _ c) as [_ source].
  apply orb_true_iff in source as [open|pullback].
  - intros k ik. destruct (open_source_variables _ _ _ open k ik) as [l|so]; [lia|].
    now apply (sort_at_len q E).
  - apply PullbackShape.fixed_base_pullback_scoped in pullback.
    apply (proj1 (proj2 Variables.vars_below)) in pullback. now rewrite Forall_forall in pullback.
Qed.

Lemma open_source_top_le q E t : classify q E t = Some p_open ->
  q <= len E -> open_top q E t <= len E.
Proof.
  intros c qe. apply open_top_le; [exact qe|now apply (classified_open_scope q E t)].
Qed.

Lemma open_source_param_le q E t : classify q E t = Some p_open -> q <= len E.
Proof.
  intros c. destruct (classify_open _ _ _ c) as [u source].
  rewrite (proj1 (proj2 (BrepNatural.uses_vars q))) in u.
  apply existsb_exists in u as [k [ik qk]]. apply Nat.leb_le in qk.
  apply orb_true_iff in source as [open|pullback].
  - destruct (open_source_variables q E t open k ik) as [l|sort]; [lia|].
    pose proof (sort_at_len _ _ _ sort). lia.
  - apply PullbackShape.fixed_base_pullback_scoped in pullback.
    apply (proj1 (proj2 Variables.vars_below)) in pullback.
    rewrite Forall_forall in pullback. specialize (pullback k ik). lia.
Qed.
(* The maps at the slots of a list ts: S(h) at each place *)
Definition lmaps q E (src tgt : Sub K) (hm hc : nat -> Tm K) (ts : list (Tm K)) (i : nat) : Tm K :=
  match shat q E src tgt hm hc (nth i ts (var 0)) with Some h => h | None => var 0 end.
Definition whisk q E (src tgt : Sub K) (hm hc : nat -> Tm K) (A : Ty K) (c : Tm K) : Tm K :=
  match cshape_of A with
  | Some (c_op Sr Tg) =>
      match classify q E Sr, list_parts q E Sr, list_args Sr with
      | None, Some ps, Some ts => lpre ps (map (fun t => subst_tm t src) ts) (map (fun t => subst_tm t tgt) ts) (lmaps q E src tgt hm hc ts) (subst_tm Tg tgt) c
      | _, _, _ => pre (subst_tm Sr src) (subst_tm Sr tgt) (shat q E src tgt hm hc Sr) (subst_tm Tg tgt) c
      end
  | Some (c_cells ds Sr Tg) =>
      match classify q E Sr, list_parts q E Sr, list_args Sr with
      | None, Some ps, Some ts =>
          lwhisk ps (map (fun t => subst_tm t src) ts) (map (fun t => subst_tm t tgt) ts) (lmaps q E src tgt hm hc ts) (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c
      | _, _, _ =>
      match shat q E src tgt hm hc Sr with
      | Some h => whiskN (dirs_of ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c
      | None => c
      end end
  | _ => c
  end.
(* Its type C: the sources are over σ (src), the target over τ (tgt) *)
(* The whiskering by h at the levels done so far; nothing over Γ *)
Definition wat (Sa Sb : Tm K) (hS : option (Tm K)) (Tb : Tm K) (done : list (bool * Tm K * Tm K)) (x : Tm K) : Tm K :=
  match hS with Some h => whiskN (dirs_of done) Sa Sb h Tb (ends_of done) x | None => x end.
(* Level by level: the type R so far, the whiskering W at it, and the levels done *)
Fixpoint wtower (Sa Sb : Tm K) (hS : option (Tm K)) (Tb : Tm K) (done rest : list (bool * Tm K * Tm K)) (R : Ty K) (W : Tm K -> Tm K) : Ty K :=
  match rest with
  | [] => R
  | (d, u, v) :: rest => wtower Sa Sb hS Tb (done ++ [(d, u, v)]) rest (rel d R (W u) (W v)) (wat Sa Sb hS Tb (done ++ [(d, u, v)]))
  end.
Definition ctype q E (src tgt : Sub K) (hm hc : nat -> Tm K) (A : Ty K) : Ty K :=
  let ends Sr Tg := (subst_tm Sr src, subst_tm Sr tgt, shat q E src tgt hm hc Sr, subst_tm Tg tgt) in
  match cshape_of A with
  | Some (c_op Sr Tg) => arr star (subst_tm Sr src) (subst_tm Tg tgt)
  | Some (c_cells ds Sr Tg) =>
      match classify q E Sr, list_parts q E Sr, list_args Sr with
      | None, Some ps, Some ts =>
          ltype ps (map (fun t => subst_tm t src) ts) (map (fun t => subst_tm t tgt) ts) (lmaps q E src tgt hm hc ts) (subst_tm Tg tgt) (ends_of (at_tgt tgt ds))
      | _, _, _ =>
      let '(Sa, Sb, hS, Tb) := ends Sr Tg in wtower Sa Sb hS Tb [] (at_tgt tgt ds) (arr star Sa Tb) (pre Sa Sb hS Tb) end
  | _ => star
  end.

(* The context of (nat) at the prefix of length j: Γ, σ, τ, h. σ's entry k is at level k,
   τ's at j + (k − q), h's at j + (j − q) + (k − q). *)
Definition nat_head q (E : Ctx K) e (A : Ty K) : Data K :=
  d_ctx (Brep.take e E) [] (d_ty (ctype q (Brep.take e E) (ids e) (tsub q e) (hv q e) (hv q e) A) d_nil).
(* 1_σ: 1 at a carrier, the (nat-β) cell at another entry; S(1) is S(h) at h := 1_σ, literally *)
Fixpoint one_f (fuel : nat) q (E : Ctx K) k : Tm K :=
  match fuel with
  | 0 => var k
  | S f =>
      match lookup E k with
      | Some star => one (var k)
      | Some A => former (st (mk_st s_nat_beta true q 0)) (nat_head q E k A)
                    (sub_extend (ids k) (whisk q E (ids k) (ids k) (fun m => one (var m)) (one_f f q E) A (var k)))
      | None => var k
      end
  end.
Definition one_at q (E : Ctx K) k : Tm K := one_f (S k) q E k.
(* The type of the component at the entry e of A : (S(1) ; σ_e)⟨h⟩ ≡ S(h) ; τ_e *)
Definition comp_ty q (E : Ctx K) e (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Ty K :=
  let p := whisk q E src src (fun k => one (subst_tm (var k) src)) (fun k => subst_tm (one_at q E k) src) A (subst_tm (var e) src) in
  eqv (ctype q E src tgt hm hc A)
    (former (st (mk_st s_nat true q 0)) (nat_head q E e A) (prefix_args q E e src tgt hm hc p))
    (whisk q E src tgt hm hc A (subst_tm (var e) tgt)).
Definition mor_ty q (E : Ctx K) j k : Ty K :=
  match lookup E k with
  | Some star => arr star (var k) (var (j + (k - q)))
  | Some A => comp_ty q E k A (ids j) (tsub q j) (hv q j) (hv q j)
  | None => star
  end.
Definition ncx q (E : Ctx K) j : Ctx K :=
  let Ej := Brep.take j E in
  fold_left (fun G k => extend G (mor_ty q Ej j k)) (seq q (j - q)) (instantiate Ej q (ids q) Ej).
Definition one_sub q (E : Ctx K) j : Sub K :=
  fold_left (fun s k => sub_extend s (one_at q E k)) (seq q (j - q))
    (fold_left (fun s k => sub_extend s (var k)) (seq q (j - q)) (ids j)).

(* The cell of a morphism at an operation e : S → T in its usual form,
       σ_e ; T(h)  ≡  S(h) ; τ_e,
   derived from h_e by determination (spec/kernel-summary.md §6: p⟨h⟩ ≡ p ; T(h)). It is
   h_e moved along F : (S(1) ; σ_e)⟨h⟩ ≡ σ_e ; T(h), which is (nat) over the entries up to
   e at the type of F, given at 1_σ by (nat-β) and a unit coherence S(1) ; σ_e ≡ σ_e ; T(1).
   At an extended carrier or a former applied to carriers, S(1) or T(1) is 1⟨1_σ⟩ at its
   index, moved to 1 by (nat-β) there ([one_cell], [unit_swap_at]). At a list source it is
   h_e itself. *)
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
  let p := whisk q Ee (ids n) (ids n) (fun k => one (var k)) (one_at q Ee) A (var e) in
  match A with
  | arr star Sr Tg =>
      d_ctx Ee [] (d_ty (eqv (ctype q Ee (ids n) (tsub q n) (hv q n) (hv q n) A)
        (former (st (mk_st s_nat true q 0)) (nat_head q Ee e A) (prefix_args q Ee e (ids n) (tsub q n) (hv q n) (hv q n) p))
        (post Sr Tg (var e) (subst_tm Tg (tsub q n)) (shat q Ee (ids n) (tsub q n) (hv q n) (hv q n) Tg))) d_nil)
  | _ => d_nil
  end.
(* At an extended carrier or a former applied to carriers t, S(1) is 1⟨1_σ⟩ at its index,
   and (nat-β) there is the cell S(1) ≡ 1 *)
Definition one_cell q (E : Ctx K) (t : Tm K) : option (Tm K) :=
  match classify q E t with
  | Some (p_ext k d) => Some (former (st (mk_st s_nat_beta true q 0)) (ext_index q E d t) (sub_extend (ids (S d)) (one t)))
  | Some p_open => Some (open_action_beta q E t)
  | _ => None
  end.
(* x x′ y : ⋆, s u : x → x′, β : s ≡ u, f : x′ → y  ⊢  s ; f ≡ u ; f *)
Definition whiskL_eq x x' y s u be f : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; obs2 0 1; eqv (obs2 0 1) (var 2) (var 3); star; obs2 1 5])
    (eqv (obs2 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 6)) (comp (var 0) (var 1) (var 3) (var 5) (var 6))) (sb [x; x'; s; u; be; y; f]).
(* x y y′ : ⋆, f : x → y, t u : y → y′, β : t ≡ u  ⊢  f ; u ≡ f ; t *)
Definition whiskR_eq x y y' f t u be : Tm K :=
  coh_ cell (cx [star; star; obs2 0 1; star; obs2 1 3; obs2 1 3; eqv (obs2 1 3) (var 4) (var 5)])
    (eqv (obs2 0 3) (comp (var 0) (var 1) (var 2) (var 3) (var 5)) (comp (var 0) (var 1) (var 2) (var 3) (var 4))) (sb [x; y; f; y'; t; u; be]).
(* S(1) ; f ≡ f ; T(1) for f : S → T, where S(1) or T(1) is 1⟨1_σ⟩ (bS, bT its cell to 1):
   moved to 1 ; f ≡ f ; 1 by bS and bT *)
Definition unit_swap_at (S1 T1 bS bT : option (Tm K)) (Sr Tg f : Tm K) : Tm K :=
  let sS := match S1 with Some _ => true | None => false end in let sT := match T1 with Some _ => true | None => false end in
  let L1 := match S1 with Some s => comp Sr Sr s Tg f | None => f end in
  let L := if sS then comp Sr Sr (one Sr) Tg f else f in
  let R := if sT then comp Sr Tg f Tg (one Tg) else f in
  let R1 := match T1 with Some t => comp Sr Tg f Tg t | None => f end in
  let c := unit_swap sS sT Sr Tg f in
  let c := match S1, bS with Some s, Some b => trans_eq Sr Tg L1 L R (whiskL_eq Sr Sr Tg s (one Sr) b f) c | _, _ => c end in
  match T1, bT with Some t, Some b => trans_eq Sr Tg L1 R R1 c (whiskR_eq Sr Tg Tg f t (one Tg) b) | _, _ => c end.
Definition usual_cell q (E : Ctx K) e (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  match A with
  | arr star Sr Tg =>
      if match classify q E Sr with None => true | _ => false end then hc e else
      let n := S e in let Ee := Brep.take n E in
      let p := whisk q Ee (ids n) (ids n) (fun k => one (var k)) (one_at q Ee) A (var e) in
      let S1 := shat q Ee (ids n) (ids n) (fun k => one (var k)) (one_at q Ee) Sr in
      let T1 := shat q Ee (ids n) (ids n) (fun k => one (var k)) (one_at q Ee) Tg in
      let beta := former (st (mk_st s_nat_beta true q 0)) (nat_head q Ee e A) (sub_extend (ids e) p) in
      let p1 := former (st (mk_st s_nat true q 0)) (nat_head q Ee e A) (sub_extend (one_sub q Ee e) p) in
      let w := trans_eq Sr Tg p1 p (post Sr Tg (var e) Tg T1) beta (unit_swap_at S1 T1 (one_cell q Ee Sr) (one_cell q Ee Tg) Sr Tg (var e)) in
      let F := former (st (mk_st s_nat true q 0)) (usual_index q E e A) (prefix_args q Ee n src tgt hm hc (subst_tm w src)) in
      let Sa := subst_tm Sr src in let Tb := subst_tm Tg tgt in
      let a := post Sa (subst_tm Tg src) (subst_tm (var e) src) Tb (shat q E src tgt hm hc Tg) in
      let b := former (st (mk_st s_nat true q 0)) (nat_head q E e A)
                 (prefix_args q E e src tgt hm hc (whisk q E src src (fun k => one (subst_tm (var k) src)) (fun k => subst_tm (one_at q E k) src) A (subst_tm (var e) src))) in
      back_eq Sa Tb a b (whisk q E src tgt hm hc A (subst_tm (var e) tgt)) F (hc e)
  | _ => hc e
  end.
(* The frame of a displayed type C of (nat) or (unit). On paper σ (and τ, in (unit)) is a
   structure over any Γ, and C is over Γ and the generic part (τ, h). So C may use parameters that
   the signature E does not have, and these may depend on σ. Here a frame is a context G with a
   map g from G to the first r entries of E, where r = sub_len g is at least q: to Γ and the first
   r − q entries of σ. The other entries of σ, and τ, h, are instantiated along g after G.
     d_ty C d_nil                               C over Γ, σ, τ, h: G = Γ, g = 1, r = q
     d_ctx G [] (d_sub g (d_ty C d_nil))        C over G, the rest of σ, τ, h
   At r = len E all of σ is a term over G, as on paper: so p⟨h⟩ ≡ p can be stated for a variable
   p : S(A) → Z, which is a parameter that depends on σ (Core/ConstantTargets.v). *)
Definition frame := (Ctx K * Sub K * list (premise K))%type.
Definition framed q (E : Ctx K) (rest : Data K) : option (frame * Ty K) :=
  match rest with
  | d_ty C d_nil => Some (Brep.take q E, ids q, [], C)
  | d_ctx G [] (d_sub g (d_ty C d_nil)) =>
      if Nat.leb q (sub_len g) && Nat.leb (sub_len g) (len E) then Some (G, g, [is_sub G g (Brep.take (sub_len g) E)], C) else None
  | _ => None
  end.
(* The entries n, n + 1, … of s, which is over E, placed over G and the entries of E after the r in the frame *)
Definition place (E : Ctx K) (G : Ctx K) (g : Sub K) (s : Sub K) : Sub K :=
  let m := len E - sub_len g in let v := extend_sub g (len G) m in
  fold_left (fun r j => sub_extend r (subst_tm (sub_lookup s j) v)) (seq (len E) (sub_len s - len E)) (ids (len G + m)).
(* The target of C is covariant in B: the bottom source is over Γ, σ, and the bottom target
   is a carrier of τ or over Γ, σ. The frame has p entries, in the place of the first r of E. *)
Fixpoint bottom_of (A : Ty K) : option (Tm K * Tm K) :=
  match A with
  | arr star s t | eqv star s t => Some (s, t)
  | arr B _ _ | eqv B _ _ => bottom_of B
  | _ => None
  end.
Definition tau_carrier p r q (E : Ctx K) (t : Tm K) : bool :=
  let n := p + (len E - r) in
  match t with var x => Nat.leb n x && Nat.ltb x (n + (len E - q)) && sort_at q E (x - n + q) | _ => false end.
Fixpoint has_map_bottom (A : Ty K) : bool :=
  match A with
  | arr star _ _ => true
  | arrg B _ _ _ | eqv B _ _ => has_map_bottom B
  | star => false
  end.

Definition tau_pullback_leg p r q (E : Ctx K) (A f : Tm K) : bool :=
  negb (uses_from p A || uses_from p f) || tau_carrier p r q E A.

(* The two legs are covariant over a fixed base. As for comma sources,
   ordinary typing checks the maps into the base. *)
Definition tau_pullback p r q (E : Ctx K) (t : Tm K) : bool :=
  match PullbackShape.read_pullback st same t with
  | Some b =>
      negb (uses_from p (PullbackShape.base_object b)) &&
      tau_pullback_leg p r q E (PullbackShape.left_object b) (PullbackShape.left_map b) &&
      tau_pullback_leg p r q E (PullbackShape.right_object b) (PullbackShape.right_map b)
  | None => false
  end.

Definition c_covariant p r q (E : Ctx K) (C : Ty K) : bool :=
  let n := p + (len E - r) in
  match bottom_of C with
  | Some (s, t) =>
      negb (uses_from n s) &&
      (negb (uses_from n t) || tau_carrier p r q E t ||
       (* N ↓ B or B ↓ N, with B a carrier of τ in its open place and N, P, n over Γ (over the
          frame). The map x : B → P is not read: typing fixes its type, and N ↓ – is covariant in
          the pair (B, x) for a fixed P over Γ. N, P, m are asked to be over the frame, and not to use
           entries of σ after it, which is stricter than the sheet, where σ is given over Γ *)
       match ext_args t with
       | Some (N, P, m, X, _) => negb (uses_from p N || uses_from p P || uses_from p m) && tau_carrier p r q E X
       | None => false
       end ||
       (* a former of a first or last structure at leaves (carriers of τ, or such formers) in its open
          parameters and terms over Γ (over the frame) in the others *)
       (open_head (oleaf (tau_carrier p r q E) (fun a => negb (uses_from p a))) (fun a => negb (uses_from p a)) t ||
        (has_map_bottom C && tau_pullback p r q E t)))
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
(* Entries in D use the variables of G followed by earlier entries of D. *)
Fixpoint app_ctx (G D : Ctx K) : Ctx K :=
  match D with empty => G | extend D A => extend (app_ctx G D) A end.

Lemma len_app (G D : Ctx K) : len (app_ctx G D) = len G + len D.
Proof. induction D as [|D IH A]; cbn; lia. Qed.

(* Postcomposition of an equivalence between two maps. The context and
   motive are fixed, with the maps and the equivalence supplied as arguments. *)
Definition post_eq_ctx : Ctx K :=
  cx [star; star; arr star (var 0) (var 1); arr star (var 0) (var 1);
      eqv (arr star (var 0) (var 1)) (var 2) (var 3);
      star; arr star (var 1) (var 5)].

Definition post_eq_ty : Ty K :=
  eqv (arr star (var 0) (var 5))
    (comp (var 0) (var 1) (var 2) (var 5) (var 6))
    (comp (var 0) (var 1) (var 3) (var 5) (var 6)).

Definition post_eq (S X f g e B p : Tm K) : Tm K :=
  coh_ cell post_eq_ctx post_eq_ty (sb [S; X; f; g; e; B; p]).

(* A comparison follows the entry it projects. This gives each entry at
   most one prescribed value and places that value before the entry.
   The projection belongs to a carrier of the original based prefix. *)
Definition projected_entry q (E : Ctx K) (t : Sub K) (entry : nat) (A : Ty K)
    : option (Ty K * Tm K) :=
  let project k make :=
    if sort_at q E k then make (sub_lookup t k) (bang q E k) else None in
  match A with
  | arr star Sr (var k) =>
      project k (fun B p => Some (arr star Sr B, comp Sr (var k) (var entry) B p))
  | eqv (arr star Sr (var k)) f g =>
      project k (fun B p => Some
        (eqv (arr star Sr B) (comp Sr (var k) f B p) (comp Sr (var k) g B p),
         post_eq Sr (var k) f g (var entry) B p))
  | _ => None
  end.

Definition based_comparison q (E : Ctx K) (t : Sub K) (F : Ctx K) j (A : Ty K) : bool :=
  match A, j with
  | eqv C u w, S i =>
      tm_in i w &&
      match lookup F i with
      | Some B =>
          match projected_entry q E t i B with
          | Some (C', u') => eqb_ty K same C C' && eqb_tm K same u u'
          | None => false
          end
      | None => false
      end
  | _, _ => false
  end.

Definition first_suffix q (E : Ctx K) (t : Sub K) (D : Ctx K) : bool :=
  let G := based q E t in
  let F := app_ctx G D in
  forallb (fun j => match lookup F j with
    | Some A => entry_ok true q F A ||
        (Nat.ltb (len G) j && based_comparison q E t F j A)
    | None => false
    end) (seq (len G) (len D)).

Definition based_signature first q (E : Ctx K) (t : Sub K) (D : Ctx K) : option (Ctx K) :=
  let G := based q E t in
  let F := app_ctx G D in
  if first && (Nat.leb q (len E) && base_ok q E t && any_signature false q F && first_suffix q E t D)
  then Some F else None.

(* The signature that the rows of a first or last structure read, if the index is one *)
Definition structure_sig first q (ix : Data K) : option (Ctx K) :=
  match ix with
  | d_ctx E [] d_nil => if signature first q E then Some E else None
  | d_ctx E [] (d_sub t d_nil) => based_signature first q E t empty
  | d_ctx E [] (d_sub t (d_ctx D [] d_nil)) => based_signature first q E t D
  | _ => None
  end.

(* (unit) and (unit-β) (spec/kernel-summary.md §6): over Γ, a structure τ on B (E itself),
   and a generic morphism h : υ → τ (first) or τ → υ (last), with h at level n + (k − q):
     (unit)     p : C[[τ]]  ⟹  p⦃h⦄ : C          (unit-β)  p⦃[τ]⦄ ≡ p
   C is any type over that context, displayed: `d_ctx E [] (d_ty C d_nil)`, or with a base
   `d_ctx E [] (d_sub t (d_ty C d_nil))`, and in both cases with a frame before C.
   A based signature can display the entries D after its generated projection.
   In a unit index D precedes the motive or its frame. The frame of a
   based signature with no D displays its substitution immediately. *)
Definition unit_parts (rest : Data K) : Data K * Data K :=
  match rest with
  | d_sub t (d_ctx D [] (d_ty C r)) => (d_sub t (d_ctx D [] d_nil), d_ty C r)
  | d_sub t (d_ctx D [] (d_ctx G ls r)) => (d_sub t (d_ctx D [] d_nil), d_ctx G ls r)
  | d_sub t r => (d_sub t d_nil, r)
  | _ => (d_nil, rest)
  end.
Definition uh (E : Ctx K) q k : Tm K := var (len E + (k - q)).
Definition ucx first q (sx : Data K) (E : Ctx K) : Ctx K :=
  let gs := gen_sub first q sx E in let n := len E in
  let ent k := match lookup E k with
    | Some star => let U := at_head st s_form first q k sx (ids q) in
                   if first then arr star U (var k) else arr star (var k) U
    | Some A => if first then comp_ty q E k A gs (ids n) (uh E q) (uh E q) else comp_ty q E k A (ids n) gs (uh E q) (uh E q)
    | None => star end in
  fold_left (fun G k => extend G (ent k)) (seq q (n - q)) E.
(* h := [τ], the lift *)
Definition lift_sub first q (sx : Data K) (E : Ctx K) : Sub K :=
  let n := len E in
  fold_left (fun s k => sub_extend s (match lookup E k with
      | Some star => at_head st s_lift first q k sx (ids n)
      | _ => at_head st s_lift_cell first q k sx (ids n) end)) (seq q (n - q)) (ids n).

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
  | s_unit, d_ctx E0 [] rest | s_unit_beta, d_ctx E0 [] rest =>
      let '(base, rest) := unit_parts rest in
      let sx := d_ctx E0 [] base in
      match structure_sig first q sx with
      | Some E =>
          match framed q E rest with
          | Some (G, g, prem, C) =>
              if Nat.eqb i 0 then
                let n := len G + (len E - sub_len g) in let L := place E G g (lift_sub first q sx E) in let C1 := subst_ty C L in
                match s_kind b with
                | s_unit => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ucx first q sx E)) C1) C)
                | _ => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g E) C1)
                               (eqv C1 (former (st (mk_st s_unit first q 0)) ix (sub_extend L (var n))) (var n)))
                end
              else None
          | None => None
          end
      | None => None
      end
  | s_nat, d_ctx E [] rest | s_nat_beta, d_ctx E [] rest =>
      match framed q E rest with
      | Some (G, g, prem, C) =>
          if any_signature true q E && (c_covariant (len G) (sub_len g) q E C && (Nat.eqb i 0 && first)) then
            let n := len G + (len E - sub_len g) in let L := place E G g (one_sub q E (len E)) in let C1 := subst_ty C L in
            match s_kind b with
            | s_nat => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g (ncx q E (len E))) C1) C)
            | _ => Some (mk_row (is_ctx E :: prem) (extend (instantiate G (sub_len g) g E) C1)
                           (eqv C1 (former (st (mk_st s_nat true q 0)) ix (sub_extend L (var n))) (var n)))
            end
          else None
      | None => None
      end
  | _, _ => None
  end.
(* At an entry that is not an operation it is the cell of (lift) itself, and var 0 when the
   index is not a signature (no row answers there).
   The cell of (lift) at an operation in its usual form: υ_e ; T([σ]) ≡ S([σ]) ; σ_e (first)
   or σ_e ; T([σ]) ≡ S([σ]) ; υ_e (last), over the signature that the rows read. At an
   operation whose source is a list it is the cell of (lift) itself, of type
   (S(1) ; σ_e)⟨[σ]⟩ ≡ S([σ]) ; σ_e: no usual form is derived there ([usual_cell]) *)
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
(* The old (unit) at a carrier, [υ]_X ≡ 1, as (unit) at C := ([τ]_X ≡ h_X) with p := refl,
   at τ := υ and h := 1_υ *)
Definition usual_unit first q i (sx : Data K) : Tm K :=
  match structure_sig first q sx, sx with
  | Some E, d_ctx E0 [] base =>
      let n := len E in let gs := gen_sub first q sx E in
      let U := at_head st s_form first q i sx (ids q) in
      let AU := if first then arr star U (var i) else arr star (var i) U in
      let C := eqv AU (at_head st s_lift first q i sx (ids n)) (uh E q i) in
      let motive := d_ty C d_nil in
      let ix := d_ctx E0 [] (match base with
        | d_sub t (d_ctx D [] d_nil) => d_sub t (d_ctx D [] motive)
        | d_sub t _ => d_sub t motive
        | _ => motive
        end) in
      let one_k k := match lookup E k with Some star => one (at_head st s_form first q k sx (ids q)) | _ => subst_tm (one_at q E k) gs end in
      let args := fold_left (fun s k => sub_extend s (one_k k)) (seq q (n - q)) gs in
      let lu := at_head st s_lift first q i sx gs in
      former (st (mk_st s_unit first q 0)) ix (sub_extend args (refl_ cell (arr star U U) lu))
  | _, _ => var 0
  end.
Definition usual_unit_at first q i (sx : Data K) (s : Sub K) : Tm K := subst_tm (usual_unit first q i sx) s.
End Structures.
