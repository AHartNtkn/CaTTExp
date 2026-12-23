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
       of a last Δ′. Δ′ itself is in the simplest form (`nested_sig`, a signature by
       `nested_signature`). Such a former may be the target of a last entry, the source of a
       first entry, and the source of a last entry when it is X × K (`prod_source`: the
       product ∀(Z; p₁ : Z → A, p₂ : Z → B) with one carrier and an object over Γ, X.N of the
       sheet at P := ⊤).
       S(h) at it is 1⟨h⟩ by (nat) over the entries up to its last carrier, anywhere inside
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
From CaTTExp Require Core.Multimap.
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
Definition sort_entry q (E : Ctx K) i := Nat.leb q i && match lookup E i with Some star => true | _ => false end.
(* Formers applied to carriers (spec/kernel-summary.md §6, F ::= K | X | μΔ′ | ∀Δ′): the
   former U of a first or last structure of a signature E′ with q′ parameters, at arguments
   that are objects over Γ, or carriers at the open parameters of E′. A parameter j is open
   if it is in no parameter's type and, in each entry of E′, occurs only in the sources of a
   first E′ or only in the targets of a last E′, as itself or as a place of a list. E′ itself
   is a signature in the simplest form ([nested_sig]): its sources and targets are
   carriers, objects over its parameters, or (sources of operations) lists of those. *)
Definition mentions (j : nat) (t : Tm K) : bool := existsb (Nat.eqb j) (tm_vars t).
Definition ty_mentions (j : nat) (A : Ty K) : bool := existsb (Nat.eqb j) (ty_vars A).
Definition only_at (j : nat) (t : Tm K) : bool :=
  negb (mentions j t) ||
  match t with
  | var i => Nat.eqb i j
  | _ => match list_args t with
         | Some ts => forallb (fun a => negb (mentions j a) || match a with var i => Nat.eqb i j | _ => false end) ts
         | None => false end
  end.
Definition param_open (first' : bool) q' (E' : Ctx K) (j : nat) : bool :=
  forallb (fun k => match lookup E' k with Some A => negb (ty_mentions j A) | None => false end) (seq 0 q') &&
  forallb (fun e => match lookup E' e with
    | Some A => match cshape_of A with
        | Some c_sort => true
        | Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) =>
            if first' then only_at j Sr && negb (mentions j Tg) else negb (mentions j Sr) && only_at j Tg
        | None => false end
    | None => false end) (seq q' (len E' - q')).
Inductive part := p_sort (k : nat) | p_ext (k d : nat) | p_const | p_open.
Definition nbasic q' (E' : Ctx K) (t : Tm K) : option part :=
  match t with
  | var k => if sort_at q' E' k then Some (p_sort k) else if Nat.ltb k q' then Some p_const else None
  | _ => if negb (uses_from q' t) then Some p_const else None
  end.
Fixpoint nparts q' (E' : Ctx K) (ts : list (Tm K)) : option (list part) :=
  match ts with
  | [] => Some []
  | t :: ts => match nbasic q' E' t, nparts q' E' ts with Some p, Some ps => Some (p :: ps) | _, _ => None end
  end.
Definition nsorts (ps : list part) : nat := length (filter (fun p => match p with p_sort _ => true | _ => false end) ps).
Definition nested_entry (first' : bool) q' (E' : Ctx K) (A : Ty K) : bool :=
  match cshape_of A with
  | Some c_sort => true
  | Some (c_op Sr Tg) =>
      match nbasic q' E' Sr, list_args Sr, nbasic q' E' Tg with
      | Some cs, _, Some ct => if first' then match ct with p_sort _ => true | _ => false end else match cs with p_sort _ => true | _ => false end
      | None, Some ts, Some ct =>
          match nparts q' E' ts with
          | Some ps => if first' then match ct with p_sort _ => true | _ => false end else Nat.eqb (nsorts ps) 1
          | None => false end
      | _, _, _ => false end
  | Some (c_cells _ Sr Tg) =>
      match nbasic q' E' Sr, nbasic q' E' Tg with
      | Some cs, Some ct => if first' then match ct with p_sort _ => true | _ => false end else match cs with p_sort _ => true | _ => false end
      | _, _ => false end
  | None => false
  end.
Definition nested_sig (first' : bool) q' (E' : Ctx K) : bool :=
  Nat.leb q' (len E') && forallb (fun j => match lookup E' j with Some A => nested_entry first' q' E' A | None => false end)
                                 (seq q' (len E' - q')).
Definition open_args (leaf fixed : Tm K -> bool) (first' : bool) q' (E' : Ctx K) (ts : list (Tm K)) : bool :=
  forallb (fun ja => fixed (snd ja) || (param_open first' q' E' (fst ja) && leaf (snd ja))) (combine (seq 0 q') ts).
Definition open_head (leaf fixed : Tm K -> bool) (t : Tm K) : bool :=
  match t with
  | former h (d_ctx E' [] d_nil) s =>
      let q' := sub_len s in
      existsb (fun f' => nested_sig f' q' E' &&
        existsb (fun i' => sort_entry q' E' i' && same h (st (mk_st s_form f' q' i'))) (seq q' (len E' - q')) &&
        open_args leaf fixed f' q' E' (sub_list s)) [true; false]
  | _ => false
  end.
(* Formers applied to formers: an argument at an open parameter is a leaf (a carrier) or
   again a former applied to leaves at its open parameters, X ⊗ (X ⊗ V), to any depth
   (spec/kernel-summary.md §6, "Δ′ first or last, with F's in its open places") *)
Fixpoint oleaf (leaf fixed : Tm K -> bool) (t : Tm K) {struct t} : bool :=
  match t with
  | var _ => leaf t
  | former h (d_ctx E' [] d_nil) s =>
      let q' := sub_len s in
      existsb (fun f' => nested_sig f' q' E' &&
        existsb (fun i' => sort_entry q' E' i' && same h (st (mk_st s_form f' q' i'))) (seq q' (len E' - q')) &&
        (fix go (r : Sub K) : bool := match r with
           | sub_empty => true
           | sub_extend r' a => go r' && (fixed a || (param_open f' q' E' (sub_len r') && oleaf leaf fixed a)) end) s) [true; false]
  | _ => false
  end.
(* A source or target of an operation: a carrier k, the carrier k extended at an entry
   d : k → P along n : N → P with N, P, n over the parameters, an object over the
   parameters (comma objects over the parameters included), or a former applied to
   leaves (carriers, or such formers again) at open parameters (p_open, above) *)
Definition carrier_leaf q (E : Ctx K) (a : Tm K) : bool := match a with var k => sort_at q E k | _ => false end.
Definition open_leaf q (E : Ctx K) : Tm K -> bool := oleaf (carrier_leaf q E) (fun a => negb (uses_from q a)).
Definition classify q (E : Ctx K) (t : Tm K) : option part :=
  match t with
  | var j => if sort_at q E j then Some (p_sort j) else if Nat.ltb j q then Some p_const else None
  | _ =>
      if negb (uses_from q t) then Some p_const else
      if open_head (open_leaf q E) (fun a => negb (uses_from q a)) t then Some p_open else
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
  - destruct (negb (uses_from q (former f ix s))); [discriminate|]. destruct (open_head _ _ _); [discriminate|].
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
  - destruct (negb _); [discriminate|]. destruct (open_head _ _ _); [discriminate|].
    destruct (ext_args (former f ix s)) as [[[[[? ?] ?] [k'| |]] [d'| |]]|]; try discriminate.
    destruct (_ && _); discriminate. Qed.
Lemma classify_const_uses q E t : classify q E t = Some p_const -> uses_from q t = false.
Proof.
  unfold classify. destruct t as [j|D A r|h ix r].
  - destruct (sort_at q E j); [discriminate|]. destruct (Nat.ltb_spec j q); [|discriminate]. intros _. cbn [uses_from]. now apply Nat.leb_gt.
  - destruct (uses_from q _); [|reflexivity]. cbn. discriminate.
  - destruct (uses_from q _); [|reflexivity]. cbn [negb]. destruct (open_head _ _ _); [discriminate|].
    destruct (ext_args _) as [[[[[? ?] ?] [| |]] [| |]]|]; try discriminate. destruct (_ && _); discriminate.
Qed.
(* An extended carrier N ↓ X is not a former at an open parameter: X is in the type of x *)
Lemma ext_not_open (sound : forall a b, same a b = true -> a = b) leaf fixed t N P n X x :
  ext_args t = Some (N, P, n, X, x) -> fixed X = false -> open_head leaf fixed t = false.
Proof.
  intros a fX. destruct (ext_args_sound sound _ _ _ _ _ _ a) as [dir ->]. unfold ext_head, open_head.
  cbn [sub_len sub_list app]. apply not_true_iff_false. intros h. apply existsb_exists in h as [f' [_ h]].
  rewrite !andb_true_iff in h. destruct h as [[_ _] o]. unfold open_args in o. rewrite forallb_forall in o.
  specialize (o (3, X)). cbn [seq combine In fst snd] in o. rewrite fX in o. cbn [orb] in o.
  assert (pf : param_open f' 5 (ext_sig dir) 3 = false) by (destruct f', dir; reflexivity).
  rewrite pf in o. cbn [andb] in o. discriminate o. right; right; right; now left. Qed.
(* A former applied to carriers: its head, index and arguments *)
Lemma classify_open q E t : classify q E t = Some p_open ->
  uses_from q t = true /\ open_head (open_leaf q E) (fun a => negb (uses_from q a)) t = true.
Proof. unfold classify. destruct t as [j|D A s|f ix s].
  - destruct (sort_at q E j); [discriminate|]. destruct (Nat.ltb j q); discriminate.
  - destruct (negb _); [discriminate|]. cbn. discriminate.
  - destruct (uses_from q _); [|discriminate]. cbn [negb]. destruct (open_head _ _ _); [now split|].
    destruct (ext_args (former f ix s)) as [[[[[? ?] ?] [k'| |]] [d'| |]]|]; try discriminate.
    destruct (_ && _); discriminate. Qed.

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
Definition is_sort (p : part) : bool := match p with p_sort _ => true | _ => false end.
Definition is_open (p : part) : bool := match p with p_open => true | _ => false end.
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
Lemma open_args_iff leaf fixed f q' E' ts : length ts = q' -> (open_args leaf fixed f q' E' ts = true <->
  forall j a, nth_error ts j = Some a -> fixed a = true \/ (param_open f q' E' j = true /\ leaf a = true)).
Proof.
  intros <-. unfold open_args. rewrite (forallb_combine (fun ja => fixed (snd ja) || (param_open f (length ts) E' (fst ja) && leaf (snd ja))) 0 ts).
  cbn [fst snd Nat.add]. split; intros h j a e; specialize (h j a e).
  - apply orb_true_iff in h as [h|h]; [now left|right; now apply andb_true_iff].
  - apply orb_true_iff. destruct h as [h|h]; [now left|right; now apply andb_true_iff].
Qed.
Lemma open_args_in leaf fixed f q' E' ts a : length ts = q' -> open_args leaf fixed f q' E' ts = true -> In a ts -> fixed a = true \/ leaf a = true.
Proof.
  intros l o i. apply In_nth_error in i as [j e]. destruct (proj1 (open_args_iff leaf fixed f q' E' ts l) o j a e) as [h|[_ h]]; [now left|now right].
Qed.
Lemma open_head_ext leaf leaf' fixed t : (forall a, In a (match t with former _ _ s => sub_list s | _ => [] end) -> leaf a = leaf' a) ->
  open_head leaf fixed t = open_head leaf' fixed t.
Proof.
  intros ag. destruct t as [|D A r|h ix r]; try reflexivity. destruct ix as [|E' [|] [| | | |]| | |]; try reflexivity.
  assert (oa : forall f, open_args leaf fixed f (sub_len r) E' (sub_list r) = open_args leaf' fixed f (sub_len r) E' (sub_list r)).
  2:{ unfold open_head. cbn [existsb]. now rewrite !oa. }
  intros f. unfold open_args.
  assert (e : forall l, (forall ja, In ja l -> In (snd ja) (sub_list r)) ->
    forallb (fun ja => fixed (snd ja) || (param_open f (sub_len r) E' (fst ja) && leaf (snd ja))) l =
    forallb (fun ja => fixed (snd ja) || (param_open f (sub_len r) E' (fst ja) && leaf' (snd ja))) l).
  { induction l as [|ja l IH]; intros hl; [reflexivity|]. cbn [forallb]. rewrite (ag (snd ja) (hl ja (or_introl eq_refl))), IH; [reflexivity|].
    intros x i. exact (hl x (or_intror i)). }
  apply e. intros [j a] i. exact (in_combine_r _ _ _ _ i).
Qed.
Lemma open_head_map leaf fixed leaf' fixed' (g : Tm K -> Tm K) h E' s s' : sub_list s' = map g (sub_list s) ->
  (forall a, fixed a = true -> fixed' (g a) = true) -> (forall a, In a (sub_list s) -> leaf a = true -> leaf' (g a) = true) ->
  open_head leaf fixed (former h (d_ctx E' [] d_nil) s) = true -> open_head leaf' fixed' (former h (d_ctx E' [] d_nil) s') = true.
Proof.
  intros e hf hl. assert (l : sub_len s' = sub_len s) by (rewrite <- !length_sub_list, e; apply length_map).
  assert (oa : forall f, open_args leaf fixed f (sub_len s) E' (sub_list s) = true -> open_args leaf' fixed' f (sub_len s') E' (sub_list s') = true).
  { intros f o. rewrite l. apply open_args_iff; [rewrite e, length_map; apply length_sub_list|]. intros j a ea.
    rewrite e, nth_error_map in ea. destruct (nth_error (sub_list s) j) as [a0|] eqn:e0; [|discriminate]. injection ea as <-.
    destruct (proj1 (open_args_iff leaf fixed f (sub_len s) E' (sub_list s) (length_sub_list s)) o j a0 e0) as [fa|[po la]];
      [left; now apply hf|right; split; [exact po|apply hl; [exact (nth_error_In _ _ e0)|exact la]]]. }
  unfold open_head. rewrite l. intros x. apply existsb_exists in x as [f [i x]]. apply existsb_exists. exists f. split; [exact i|].
  rewrite !andb_true_iff in x |- *. destruct x as [[x y] z]. repeat split; [exact x|exact y|]. rewrite <- l. apply oa. exact z.
Qed.
Lemma open_head_mono leaf fixed leaf' fixed' t : (forall a, fixed a = true -> fixed' a = true) -> (forall a, leaf a = true -> leaf' a = true) ->
  open_head leaf fixed t = true -> open_head leaf' fixed' t = true.
Proof.
  intros hf hl. destruct t as [|D A r|h ix r]; try discriminate. destruct ix as [|E' [|] [| | | |]| | |]; try discriminate.
  apply (open_head_map leaf fixed leaf' fixed' (fun a => a)); [symmetry; apply map_id|exact hf|intros a _; exact (hl a)].
Qed.
Lemma sub_list_compose r s : sub_list (compose r s) = map (fun t => subst_tm t s) (sub_list r).
Proof. induction r as [|r IH t]; [reflexivity|]. cbn [compose sub_list]. now rewrite IH, map_app. Qed.
Lemma open_head_elim (sound : forall a b, same a b = true -> a = b) leaf fixed t : open_head leaf fixed t = true ->
  exists f i E' s, t = former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s /\ nested_sig f (sub_len s) E' = true /\
    sort_entry (sub_len s) E' i = true /\ open_args leaf fixed f (sub_len s) E' (sub_list s) = true.
Proof.
  destruct t as [|D A r|h ix r]; try discriminate. destruct ix as [|E' [|] [| | | |]| | |]; try discriminate.
  unfold open_head. intros e. apply existsb_exists in e as [f [_ e]]. rewrite !andb_true_iff in e. destruct e as [[ns e] oa].
  apply existsb_exists in e as [i [_ e]]. apply andb_true_iff in e as [se sh]. apply sound in sh as ->. exists f, i, E', r. now repeat split.
Qed.
Lemma open_head_intro (refl : forall a, same a a = true) leaf fixed f i E' s : i < len E' -> sub_len s <= i ->
  nested_sig f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true -> open_args leaf fixed f (sub_len s) E' (sub_list s) = true ->
  open_head leaf fixed (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = true.
Proof.
  intros il qi ns se oa. unfold open_head. apply existsb_exists. exists f. split; [destruct f; cbn; auto|].
  rewrite ns, oa, andb_true_r. cbn [andb]. apply existsb_exists. exists i. split; [apply in_seq; lia|]. now rewrite se, refl.
Qed.
Lemma combine_app_l {A B : Type} (l1 l2 : list A) (m1 m2 : list B) : length l1 = length m1 ->
  combine (l1 ++ l2) (m1 ++ m2) = combine l1 m1 ++ combine l2 m2.
Proof. revert m1. induction l1 as [|a l1 IH]; intros [|b m1] e; try discriminate; [reflexivity|]. cbn. f_equal. apply IH. now injection e. Qed.
Lemma oleaf_go leaf fixed f' q' E' s :
  (fix go (r : Sub K) : bool := match r with
     | sub_empty => true
     | sub_extend r' a => go r' && (fixed a || (param_open f' q' E' (sub_len r') && oleaf leaf fixed a)) end) s =
  forallb (fun ja => fixed (snd ja) || (param_open f' q' E' (fst ja) && oleaf leaf fixed (snd ja))) (combine (seq 0 (sub_len s)) (sub_list s)).
Proof.
  induction s as [|r IH a]; [reflexivity|]. cbn [sub_len sub_list]. rewrite IH, seq_S, combine_app_l by (rewrite length_seq, length_sub_list; reflexivity).
  rewrite forallb_app. cbn [combine forallb fst snd Nat.add]. now rewrite andb_true_r.
Qed.
(* oleaf at a former is open_head with oleaf at its arguments *)
Lemma oleaf_eq leaf fixed t : oleaf leaf fixed t = match t with var _ => leaf t | _ => open_head (oleaf leaf fixed) fixed t end.
Proof.
  destruct t as [k|D A r|h ix r]; [reflexivity..|]. destruct ix as [|E' [|] [| | | |]| | |]; try reflexivity.
  unfold open_head, open_args. cbn [oleaf existsb]. rewrite !oleaf_go. reflexivity.
Qed.
Lemma oleaf_former leaf fixed h ix r : oleaf leaf fixed (former h ix r) = open_head (oleaf leaf fixed) fixed (former h ix r).
Proof. apply oleaf_eq. Qed.
Lemma oleaf_var leaf fixed k : oleaf leaf fixed (var k) = leaf (var k).
Proof. reflexivity. Qed.
(* Induction over the leaves *)
Lemma oleaf_ind leaf fixed (P : Tm K -> Prop) :
  (forall k, leaf (var k) = true -> P (var k)) ->
  (forall h E' r, open_head (oleaf leaf fixed) fixed (former h (d_ctx E' [] d_nil) r) = true ->
     (forall a, In a (sub_list r) -> oleaf leaf fixed a = true -> P a) -> P (former h (d_ctx E' [] d_nil) r)) ->
  forall t, oleaf leaf fixed t = true -> P t.
Proof.
  intros hv hf. apply (Tm_ind_mut K (fun _ => True) (fun t => oleaf leaf fixed t = true -> P t) (fun _ => True)
    (fun r => forall a, In a (sub_list r) -> oleaf leaf fixed a = true -> P a) (fun _ => True)); auto.
  - intros D _ A _ r _ e. discriminate e.
  - intros h ix _ r IH e. rewrite oleaf_former in e. destruct ix as [|E' [|] [| | | |]| | |]; try discriminate. exact (hf h E' r e IH).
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
Lemma open_head_args leaf fixed h E' r : open_head leaf fixed (former h (d_ctx E' [] d_nil) r) = true ->
  exists f, open_args leaf fixed f (sub_len r) E' (sub_list r) = true.
Proof.
  unfold open_head. intros e. apply existsb_exists in e as [f [_ e]]. rewrite !andb_true_iff in e. destruct e as [_ oa]. now exists f.
Qed.
(* An open_head with oleaf at the arguments: every variable of it is a leaf or in a fixed argument *)
Lemma oleaf_vars leaf fixed (V : nat -> Prop) : (forall k, leaf (var k) = true -> V k) -> (forall a k, fixed a = true -> In k (tm_vars a) -> V k) ->
  forall t, oleaf leaf fixed t = true -> forall k, In k (tm_vars t) -> V k.
Proof.
  intros hv hfx. apply (oleaf_ind leaf fixed (fun t => forall k, In k (tm_vars t) -> V k)).
  - intros k l j [<-|[]]. now apply hv.
  - intros h E' r oh IH k ik. cbn [tm_vars] in ik. destruct (open_head_args _ _ _ _ _ oh) as (f & oa).
    apply sub_vars_list in ik as (a & ia & ka).
    destruct (open_args_in (oleaf leaf fixed) fixed f (sub_len r) E' (sub_list r) a (length_sub_list r) oa ia) as [fa|la];
      [exact (hfx a k fa ka)|exact (IH a ia la k ka)].
Qed.
(* oleaf reads the leaf test at the variables of t only *)
Lemma oleaf_ext leaf leaf' fixed t : (forall k, In k (tm_vars t) -> leaf (var k) = leaf' (var k)) -> oleaf leaf fixed t = oleaf leaf' fixed t.
Proof.
  revert t. apply (Tm_ind_mut K (fun _ => True) (fun t => (forall k, In k (tm_vars t) -> leaf (var k) = leaf' (var k)) -> oleaf leaf fixed t = oleaf leaf' fixed t)
    (fun _ => True) (fun r => forall a, In a (sub_list r) -> (forall k, In k (tm_vars a) -> leaf (var k) = leaf' (var k)) -> oleaf leaf fixed a = oleaf leaf' fixed a)
    (fun _ => True)); auto.
  - intros k h. exact (h k (or_introl eq_refl)).
  - intros h ix _ r IH ag. rewrite !oleaf_former. apply open_head_ext. intros a ia. apply IH; [exact ia|].
    intros k ka. apply ag. cbn [tm_vars]. exact (sub_list_vars r a k ia ka).
  - intros a [].
  - intros r IH a IHa b i. cbn [sub_list] in i. apply in_app_or in i as [i|[<-|[]]]; [now apply IH|exact IHa].
Qed.
Lemma oleaf_mono leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' a = true) ->
  forall t, oleaf leaf fixed t = true -> oleaf leaf' fixed' t = true.
Proof.
  intros hv hf. apply (oleaf_ind leaf fixed (fun t => oleaf leaf' fixed' t = true)); [exact hv|].
  intros h E' r oh IH. rewrite oleaf_former. revert oh. apply (open_head_map _ _ _ _ (fun t => t)); [symmetry; apply map_id|exact hf|exact IH].
Qed.
(* under a substitution that sends the leaves to leaves and the fixed arguments to fixed ones *)
Lemma oleaf_subst leaf fixed leaf' fixed' (sg : Sub K) : (forall k, leaf (var k) = true -> oleaf leaf' fixed' (subst_tm (var k) sg) = true) ->
  (forall a, fixed a = true -> fixed' (subst_tm a sg) = true) ->
  forall t, oleaf leaf fixed t = true -> oleaf leaf' fixed' (subst_tm t sg) = true.
Proof.
  intros hv hf. apply (oleaf_ind leaf fixed (fun t => oleaf leaf' fixed' (subst_tm t sg) = true)); [exact hv|].
  intros h E' r oh IH. cbn [subst_tm]. rewrite oleaf_former. revert oh.
  apply (open_head_map _ _ _ _ (fun t => subst_tm t sg)); [apply sub_list_compose|exact hf|exact IH].
Qed.
(* A map g of terms that keeps variables and the formers of nested signatures, with their
   arguments mapped (the map of a table of definitions, and D) *)
Section OleafMap.
Context (sound : forall a b, same a b = true -> a = b) (refl : forall a, same a a = true).
Context (g : Tm K -> Tm K) (gC : Ctx K -> Ctx K) (gv : forall k, g (var k) = var k).
Context (gf : forall f i E' s, nested_sig f (sub_len s) E' = true -> sort_entry (sub_len s) E' i = true ->
  exists s', g (former (st (mk_st s_form f (sub_len s) i)) (d_ctx E' [] d_nil) s) = former (st (mk_st s_form f (sub_len s) i)) (d_ctx (gC E') [] d_nil) s' /\
    sub_list s' = map g (sub_list s)).
Context (gn : forall f q' E', nested_sig f q' E' = true -> nested_sig f q' (gC E') = true)
  (gp : forall f q' E' j, param_open f q' E' j = true -> param_open f q' (gC E') j = true)
  (gs : forall q' E' i, sort_entry q' E' i = true -> sort_entry q' (gC E') i = true) (gl : forall E', len (gC E') = len E').
Lemma g_open_head leaf fixed leaf' fixed' t : open_head leaf fixed t = true ->
  (forall a, fixed a = true -> fixed' (g a) = true) ->
  (forall a, In a (match t with former _ _ r => sub_list r | _ => [] end) -> leaf a = true -> leaf' (g a) = true) ->
  open_head leaf' fixed' (g t) = true.
Proof.
  intros oh hf hl. destruct (open_head_elim sound _ _ _ oh) as (f & i & E' & r & -> & ns & se & oa).
  destruct (gf f i E' r ns se) as (r' & -> & lr). assert (ll : sub_len r' = sub_len r) by (rewrite <- !length_sub_list, lr; apply length_map).
  assert (se0 := se). unfold sort_entry in se0. apply andb_true_iff in se0 as [qi li].
  assert (il : i < len E') by (destruct (lookup E' i) eqn:e; [now apply lookup_below in e|discriminate]).
  rewrite <- ll. apply open_head_intro; [exact refl|rewrite gl; exact il|rewrite ll; now apply Nat.leb_le|rewrite ll; now apply gn|rewrite ll; now apply gs|].
  rewrite ll, lr. apply open_args_iff; [now rewrite length_map, length_sub_list|]. intros j a e.
  rewrite nth_error_map in e. destruct (nth_error (sub_list r) j) as [a0|] eqn:e0; [|discriminate]. injection e as <-.
  destruct (proj1 (open_args_iff _ _ _ _ _ _ (length_sub_list r)) oa j a0 e0) as [fa|[po la]];
    [left; now apply hf|right; split; [now apply gp|apply hl; [exact (nth_error_In _ _ e0)|exact la]]].
Qed.
Lemma g_oleaf leaf fixed leaf' fixed' : (forall k, leaf (var k) = true -> leaf' (var k) = true) -> (forall a, fixed a = true -> fixed' (g a) = true) ->
  forall t, oleaf leaf fixed t = true -> oleaf leaf' fixed' (g t) = true.
Proof.
  intros hv hf. apply (oleaf_ind leaf fixed (fun t => oleaf leaf' fixed' (g t) = true)).
  - intros k l. rewrite gv. exact (hv k l).
  - intros h E' r oh IH. destruct (open_head_elim sound _ _ _ oh) as (f & i & E'' & r' & e & ns & se & _). rewrite e in oh |- *.
    destruct (gf f i E'' r' ns se) as (r'' & ge & _). pose proof (g_open_head _ _ (oleaf leaf' fixed') fixed' _ oh hf) as G.
    rewrite ge in G |- *. rewrite oleaf_former. apply G. injection e as _ _ <-. exact IH.
Qed.
(* the leaves of t are variables of g t *)
Lemma g_oleaf_vars leaf fixed (apart : forall a k, fixed a = true -> In k (tm_vars a) -> leaf (var k) = false) t :
  oleaf leaf fixed t = true -> forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (g t)).
Proof.
  revert t. apply (oleaf_ind leaf fixed (fun t => forall k, In k (tm_vars t) -> leaf (var k) = true -> In k (tm_vars (g t)))).
  - intros k _ j [<-|[]] _. rewrite gv. now left.
  - intros h E' r oh IH k ik lk. destruct (open_head_elim sound _ _ _ oh) as (f & i & E'' & r' & e & ns & se & oa).
    injection e as -> -> ->. destruct (gf f i E'' r' ns se) as (r'' & -> & lr). cbn [tm_vars] in ik |- *.
    apply sub_vars_list in ik as (a & ia & ka).
    destruct (open_args_in _ _ _ _ _ _ a (length_sub_list r') oa ia) as [fa|la].
    + rewrite (apart a k fa ka) in lk. discriminate.
    + apply sub_list_vars with (g a); [rewrite lr; now apply in_map|exact (IH a ia la k ka lk)].
Qed.
End OleafMap.


Lemma nbasic_const q' E' t : uses_from q' t = false -> nbasic q' E' t = Some p_const.
Proof.
  destruct t as [j| |]; cbn [nbasic]; intros u; [|now rewrite u..].
  cbn [uses_from] in u. unfold sort_at. rewrite u. cbn [andb]. apply Nat.leb_gt in u. destruct (Nat.ltb_spec j q'); [reflexivity|lia].
Qed.
Lemma nbasic_classify q' E' t p : nbasic q' E' t = Some p -> classify q' E' t = Some p.
Proof.
  destruct t as [j|D A r|h ix r]; cbn [nbasic classify]; [now intros ->|..]; destruct (uses_from q' _); cbn [negb]; try discriminate; now intros ->.
Qed.
Lemma nbasic_parts q' E' t p : nbasic q' E' t = Some p -> p = p_const \/ exists k, p = p_sort k.
Proof.
  destruct t as [j| |]; cbn [nbasic]; [destruct (sort_at q' E' j); [intros [= <-]; right; now exists j|destruct (Nat.ltb j q'); [intros [= <-]; now left|discriminate]]|..];
    destruct (negb _); try discriminate; intros [= <-]; now left.
Qed.
Lemma nparts_all q' E' ts ps : nparts q' E' ts = Some ps -> all_parts q' E' ts = Some ps.
Proof.
  revert ps. induction ts as [|t ts IH]; intros ps h; [exact h|]. cbn [nparts all_parts] in h |- *.
  destruct (nbasic q' E' t) as [p|] eqn:c; [|discriminate]. destruct (nparts q' E' ts) as [ps'|]; [|discriminate]. injection h as <-.
  rewrite (nbasic_classify _ _ _ _ c), (IH _ eq_refl). destruct (nbasic_parts _ _ _ _ c) as [->|[k ->]]; reflexivity.
Qed.
Lemma nparts_var q' E' ts ps t : nparts q' E' ts = Some ps -> In t ts -> uses_from q' t = true -> exists k, t = var k.
Proof.
  revert ps. induction ts as [|t' ts IH]; intros ps h i u; [destruct i|]. cbn [nparts] in h.
  destruct (nbasic q' E' t') as [p|] eqn:c; [|discriminate]. destruct (nparts q' E' ts) eqn:a; [|discriminate].
  destruct i as [<-|i]; [|exact (IH _ eq_refl i u)].
  destruct t' as [k| |]; [now exists k|..]; cbn [nbasic] in c; rewrite u in c; discriminate.
Qed.
Lemma list_former t ts : list_args t = Some ts -> exists h s, t = former h d_nil s.
Proof. destruct t as [|D A s|h ix s]; try discriminate. destruct ix; try discriminate. intros _. now exists h, s. Qed.
Lemma list_not_classified q' E' t ts : list_args t = Some ts -> nbasic q' E' t = None -> classify q' E' t = None.
Proof.
  intros la. destruct (list_former _ _ la) as [h [s ->]]. cbn [nbasic classify]. destruct (negb _); [discriminate|]. reflexivity.
Qed.
Lemma nested_entry_ok first q' E' A : nested_entry first q' E' A = true -> entry_ok first q' E' A = true.
Proof.
  unfold nested_entry, entry_ok. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|]; try discriminate; [reflexivity| |].
  - unfold op_ends_ok. destruct (nbasic q' E' Sr) as [cs|] eqn:bs.
    + rewrite (nbasic_classify _ _ _ _ bs). destruct (nbasic q' E' Tg) as [ct|] eqn:bt; [|destruct (list_args Sr); discriminate].
      unfold ends_ok. rewrite (nbasic_classify _ _ _ _ bs), (nbasic_classify _ _ _ _ bt).
      destruct (nbasic_parts _ _ _ _ bs) as [->|[k ->]], (nbasic_parts _ _ _ _ bt) as [->|[k' ->]]; destruct first; auto.
    + destruct (list_args Sr) as [ts|] eqn:la; [|discriminate]. rewrite (list_not_classified _ _ _ _ la bs).
      unfold list_parts. rewrite la. destruct (nbasic q' E' Tg) as [ct|] eqn:bt; [|discriminate].
      destruct (nparts q' E' ts) as [ps|] eqn:np; [|discriminate]. rewrite (nparts_all _ _ _ _ np), (nbasic_classify _ _ _ _ bt).
      assert (no : forallb (fun p => negb (is_open p)) ps = true).
      { clear -np. revert ps np. induction ts as [|t ts IH]; intros ps np; cbn [nparts] in np; [now injection np as <-|].
        destruct (nbasic q' E' t) as [p|] eqn:bp; [|discriminate]. destruct (nparts q' E' ts) as [ps'|]; [|discriminate]. injection np as <-.
        cbn [forallb]. rewrite (IH _ eq_refl). now destruct (nbasic_parts _ _ _ _ bp) as [->|[k ->]]. }
      unfold list_ok. rewrite no. destruct (nbasic_parts _ _ _ _ bt) as [->|[k ->]]; destruct first; cbn [orb andb negb]; auto; unfold nsorts; intros h; rewrite ?andb_true_r; exact h.
  - destruct (nbasic q' E' Sr) as [cs|] eqn:bs; [|discriminate]. destruct (nbasic q' E' Tg) as [ct|] eqn:bt; [|discriminate].
    unfold cell_source_ok, op_ends_ok. rewrite (nbasic_classify _ _ _ _ bs). cbn [andb].
    unfold ends_ok. rewrite (nbasic_classify _ _ _ _ bs), (nbasic_classify _ _ _ _ bt).
    destruct (nbasic_parts _ _ _ _ bs) as [->|[k ->]], (nbasic_parts _ _ _ _ bt) as [->|[k' ->]]; destruct first; auto.
Qed.
Lemma nested_signature first q' E' : nested_sig first q' E' = true -> signature first q' E' = true.
Proof.
  unfold nested_sig, signature. rewrite !andb_true_iff, !forallb_forall. intros [l h]. split; [exact l|]. intros j i. specialize (h j i).
  destruct (lookup E' j); [now apply nested_entry_ok|exact h].
Qed.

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
(* At a former applied to carriers, over the entries up to its last carrier *)
Definition vtop q (E : Ctx K) (j k : nat) : nat := if sort_at q E k then Nat.max j (S k) else j.
Definition open_top q (E : Ctx K) (t : Tm K) : nat := fold_left (vtop q E) (tm_vars t) q.
Definition open_index q (E : Ctx K) (Sr : Tm K) : Data K :=
  let j := open_top q E Sr in d_ctx (Brep.take j E) [] (d_ty (arr star Sr (subst_tm Sr (tsub q j))) d_nil).
Definition shat q E (src tgt : Sub K) (hm hc : nat -> Tm K) (t : Tm K) : option (Tm K) :=
  match classify q E t with
  | Some (p_sort k) => Some (hm k)
  | Some (p_ext k d) =>
      Some (former (st (mk_st s_nat true q 0)) (ext_index q E d t) (prefix_args q E (S d) src tgt hm hc (one (subst_tm t src))))
  | Some p_open =>
      Some (former (st (mk_st s_nat true q 0)) (open_index q E t) (prefix_args q E (open_top q E t) src tgt hm hc (one (subst_tm t src))))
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
Lemma fold_vtop_ge q E l j : j <= fold_left (vtop q E) l j.
Proof.
  revert j. induction l as [|a l IH]; intros j; [reflexivity|]. cbn [fold_left]. etransitivity; [|apply IH].
  unfold vtop. destruct (sort_at q E a); lia.
Qed.
Lemma fold_vtop_in q E l j k : In k l -> sort_at q E k = true -> k < fold_left (vtop q E) l j.
Proof.
  revert j. induction l as [|a l IH]; intros j i so; [destruct i|]. cbn [fold_left]. destruct i as [->|i]; [|now apply IH].
  eapply Nat.lt_le_trans; [|apply fold_vtop_ge]. unfold vtop. rewrite so. lia.
Qed.
Lemma fold_vtop_le q E l j n : j <= n -> (forall k, In k l -> sort_at q E k = true -> k < n) -> fold_left (vtop q E) l j <= n.
Proof.
  revert j. induction l as [|a l IH]; intros j jn h; [exact jn|]. cbn [fold_left]. apply IH; [|intros k i; apply h; now right].
  unfold vtop. destruct (sort_at q E a) eqn:so; [specialize (h a (or_introl eq_refl) so); lia|exact jn].
Qed.
Lemma sort_at_len q (E : Ctx K) k : sort_at q E k = true -> k < len E.
Proof. unfold sort_at. destruct (lookup E k) eqn:l; [intros _; exact (lookup_below _ _ _ l)|now rewrite andb_false_r]. Qed.
Lemma open_top_le q (E : Ctx K) t : q <= len E -> open_top q E t <= len E.
Proof. intros qe. apply fold_vtop_le; [exact qe|]. intros k _. apply sort_at_len. Qed.
Lemma open_top_ge q (E : Ctx K) t : q <= open_top q E t.
Proof. apply fold_vtop_ge. Qed.
Lemma open_top_in q (E : Ctx K) t k : In k (tm_vars t) -> sort_at q E k = true -> k < open_top q E t.
Proof. apply fold_vtop_in. Qed.
Lemma open_top_lub q (E E' : Ctx K) t t' : (forall k, In k (tm_vars t) -> sort_at q E k = true -> In k (tm_vars t') /\ sort_at q E' k = true) ->
  open_top q E t <= open_top q E' t'.
Proof.
  intros h. apply fold_vtop_le; [apply open_top_ge|]. intros k ik so. destruct (h k ik so) as [ik' so']. exact (open_top_in _ _ _ _ ik' so').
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
   At a source that is an extended carrier or a list, and at a target that is a former
   applied to carriers, it is h_e itself. *)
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
        (post Sr Tg (var e) (subst_tm Tg (tsub q n)) (hat q Ee (hv q n) Tg))) d_nil)
  | _ => d_nil
  end.
Definition usual_cell q (E : Ctx K) e (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K) : Tm K :=
  match A with
  | arr star Sr Tg =>
      if match classify q E Sr with Some (p_ext _ _) | Some p_open | None => true | _ => false end ||
         match classify q E Tg with Some p_open => true | _ => false end then hc e else
      let n := S e in let Ee := Brep.take n E in
      let p := whisk q Ee (ids n) (ids n) (fun k => one (var k)) (one_at q Ee) A (var e) in
      let sS := match classify q E Sr with Some (p_sort _) => true | _ => false end in
      let sT := match classify q E Tg with Some (p_sort _) => true | _ => false end in
      let beta := former (st (mk_st s_nat_beta true q 0)) (nat_head q Ee e A) (sub_extend (ids e) p) in
      let p1 := former (st (mk_st s_nat true q 0)) (nat_head q Ee e A) (sub_extend (one_sub q Ee e) p) in
      let w := trans_eq Sr Tg p1 p (post Sr Tg (var e) Tg (if sT then Some (one Tg) else None)) beta (unit_swap sS sT Sr Tg (var e)) in
      let F := former (st (mk_st s_nat true q 0)) (usual_index q E e A) (prefix_args q Ee n src tgt hm hc (subst_tm w src)) in
      let Sa := subst_tm Sr src in let Tb := subst_tm Tg tgt in
      let a := post Sa (subst_tm Tg src) (subst_tm (var e) src) Tb (hat q E hm Tg) in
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
       open_head (oleaf (tau_carrier p r q E) (fun a => negb (uses_from p a))) (fun a => negb (uses_from p a)) t)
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
      if first && (base_ok q E t && any_signature false q (based q E t)) then Some (based q E t) else None
  | _ => None
  end.

(* (unit) and (unit-β) (spec/kernel-summary.md §6): over Γ, a structure τ on B (E itself),
   and a generic morphism h : υ → τ (first) or τ → υ (last), with h at level n + (k − q):
     (unit)     p : C[[τ]]  ⟹  p⦃h⦄ : C          (unit-β)  p⦃[τ]⦄ ≡ p
   C is any type over that context, displayed: `d_ctx E [] (d_ty C d_nil)`, or with a base
   `d_ctx E [] (d_sub t (d_ty C d_nil))`, and in both cases with a frame before C. *)
Definition unit_parts (rest : Data K) : Data K * Data K :=
  match rest with d_sub t rest => (d_sub t d_nil, rest) | _ => (d_nil, rest) end.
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
   operation whose source is an extended carrier or a list it is the cell of (lift) itself,
   of type (S(1) ; σ_e)⟨[σ]⟩ ≡ S([σ]) ; σ_e: no usual form is derived there ([usual_cell]) *)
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
      let ix := d_ctx E0 [] (match base with d_sub t _ => d_sub t (d_ty C d_nil) | _ => d_ty C d_nil end) in
      let one_k k := match lookup E k with Some star => one (at_head st s_form first q k sx (ids q)) | _ => subst_tm (one_at q E k) gs end in
      let args := fold_left (fun s k => sub_extend s (one_k k)) (seq q (n - q)) gs in
      let lu := at_head st s_lift first q i sx gs in
      former (st (mk_st s_unit first q 0)) ix (sub_extend args (refl_ cell (arr star U U) lu))
  | _, _ => var 0
  end.
Definition usual_unit_at first q i (sx : Data K) (s : Sub K) : Tm K := subst_tm (usual_unit first q i sx) s.
End Structures.
