(* Defs 1–3. Raw syntax, substitution and gaps (spec/kernel-summary.md §§1, 5).

   Variables are de Bruijn indices, and a context is the list of its types, the last entry first.
   There is one syntax. The mutual parts are types, terms, the telescopes E of contraction (§§4, 6),
   signatures and their entries (§6), values over ⋆ (§8), and contraction motives. An argument list s for a context D has
   one term for each entry of D, in the same order, so the last entry first.

   Displayed boundaries (§1): a former carries the types that its other arguments do not fix. *)
From Stdlib Require Export Arith.PeanoNat Bool.Bool Lists.List Lia.
Export ListNotations.

Inductive kind := To | Eq.                       (* t → u and t ≡ u *)
Inductive dir := First | Last.                   (* μ and ∀ *)
Inductive side := After | Before.                (* families at ◁ and at ▷: where their cells stand *)
Inductive sign := Cocart | Cart.                 (* cocartesian and cartesian families (§7, Variance) *)

Inductive ty :=
| star
| maps (Xs : list tm) (Z : tm)                   (* (X₁, …, Xₙ ▸ Z), the first input first; X → Z is n = 1 *)
| cell (k : kind) (g : nat) (A : ty) (t u : tm)  (* t →_A u and t ≡_A u. Between multimaps g is the gap: the number of
                                                    inputs before the cell (§5). It is 0 between objects *)
with tm :=
| var (n : nat)
| coh (D : list ty) (A : ty) (s : list tm)       (* coh_{D,A}[s] (§§2, 4, 5); D and A are closed *)
| op (h : nat) (s : list tm)                     (* h[s], an operation symbol (§10) *)
| con (M : contraction_motive) (C : ty) (p : tm) (e : list tm)  (* C is over Γ and the telescope of M *)
| conb (M : contraction_motive) (C : ty) (p : tm)
| inv (b : bool) (g : nat) (A : ty) (x y t s s' l r : tm)   (* eqv(t; s, s′; l, r) for b = false, eqv° for b = true;
                                                               t : x → y over A, in the gap g *)
| gen (S : sg) (i : nat)                         (* U_X(Φ) and υ_e(Φ): the entry i of the context of Φ, the first one is 0 *)
| lft (S : sg) (s : list tm) (i : nat)           (* [s]_e(Φ): the component i of the lift *)
| arr (Xs Ys : list tm) (A : tm) (bs : list (tm * tm)) (p q r : tm) (i : nat)
                                                 (* [p, q, r], e₀, e₁, eᵢ at i = 0, 1, 2, 3 (§6, (arrow)) between multimaps
                                                    (Xs, I, Ys ▸ A). bs are the ends s, t of the cell and of its boundary,
                                                    those of the lowest dimension first; j is the length of bs *)
| res (left : bool) (A C : tm) (Ws : list tm) (t : tm) (i : nat)
                                                 (* [t] : (Ws ▸ A\C) or C/A and [t] ; υ ≡ t, at i = 0, 1 (§6) *)
with tel :=                                      (* the telescopes that contract to a point *)
| ePt (left : bool) (g : nat) (A : ty) (u : tm)  (* (y : A, c : u ≡ y), or (y : A, c : y ≡ u) if left is false *)
| eLift (S : sg) (s : list tm)                   (* h : υ → s, or h : s → υ *)
| eMor (S : sg) (s : list tm)                    (* (B, τ, h : s → τ) *)
| eArr (Xs Ys : list tm) (A : tm) (bs : list (tm * tm)) (p q r : tm)    (* (c, κ₀, κ₁, κᵢ) *)
| eRes (left : bool) (A C : tm) (Ws : list tm) (t : tm)                 (* (f, κ : f ; υ ≡ t) *)
with sg := Sg (d : dir) (es : list entry)        (* a signature; the last entry first, as in a context *)
with entry :=                                    (* §6. A declaration "d over w" is the entry d followed by the entry o_d *)
| carrier                                        (* X : ⋆ *)
| proj (B : tm)                                  (* p : X → B, for the carrier X just before it: X over B *)
| el (v : sign) (s : side)                       (* El : Fib(X), one entry of eight parts for the carrier X just before it *)
| field (A : ty) (r : list (option nat))         (* an operation or a cell of type A. For each source of A, r records the
                                                    initial part of the signature over which it is typed, as a number of
                                                    entries, or None if it is over Γ *)
| over (w : tm)                                  (* o : d ▹ p ≡ w, for the operation or cell d before it, over an object *)
| over_value (w : value) (r : option nat)
                                                 (* o : d ; El ≡ w, for the operation d before it: a map from the total object of w
                                                    to E with its cell over X, and inverse data. One entry of four parts.
                                                    r records the total object of w *)
| over_cell (w c : tm) (i : list tm) (r : option nat)
                                                 (* o : r ▹ El ≡ (w, c), for the cell r before it: two parts. If r is u ≡ v
                                                    between multimaps, i is inverse data for the value (w, c) *)
| star_cell (k : kind) (F G : value) (r : option nat) (bs : list (tm * tm))
                                                 (* a cell between families over the apex of a cone: a map of total objects with
                                                    its cell over the apex, and inverse data if k is ≡. If bs is not empty it is
                                                    a cell of type ≡ between two such cells, the last two of bs. r records the
                                                    total object of F *)
(* First parts at the end of a morphism signature. Only the total-object data remain.
   At each level [bs] gives the two total-object faces, from the bottom up. *)
| over_value_first (w : value) (r : option nat)
| over_cell_first (w : tm) (r : option nat)
| star_cell_first (F G : value) (r : option nat) (bs : list (tm * tm))
with value :=                                    (* terms of ⋆ (§8), over the object S *)
| pulled (S t N : tm) (F : family)               (* t ; F for t : S → N and F over N *)
| itself (N : tm) (F : family)                   (* F over N *)
| structure (Z : tm) (P : sg)                    (* U(Ψ) → Core(Z), the second entry of Ψ *)
with family :=
| Fam (v : sign) (s : side) (G : list tm)        (* G : Fib(N): over Γ, or the El of a carrier *)
| Val (w : value)                                (* N = Core(Z) and a term of ⋆ over it: inside another term of ⋆ *)
with contraction_motive :=
| ordinary_motive (E : tel)
| family_motive (P : sg) (sigma : list tm)       (* the telescope is eMor P sigma *)
    (sources : list tm) (variance : option (sign * side)) (F G : motive_value)
    (* The source list and both values are under the telescope. The source list fixes their common
       base and the domain of each additional pullback. A displayed orientation must agree
       with each value that fixes one. Two structures over a core permit any orientation,
       including an unspecified orientation. *)
with motive_value :=
| motive_direct (w : value)
| motive_after (w : value) (f : tm).            (* pullback of w along f from the shared base *)

(* ** Sizes *)
Definition fib_size := 8.                        (* E, p, α, o, ℓ, c and the two entries of j (§7) *)
Definition entry_size (e : entry) : nat := match e with
  | el _ _ => fib_size
  | over_value _ _ => 4
  | over_cell _ _ _ _ => 2
  | star_cell Eq _ _ _ [] => 4
  | star_cell _ _ _ _ _ => 2
  | _ => 1 end.
(* At El a morphism has two components and the inverse data of the square. *)
Definition mor_size (e : entry) : nat := match e with
  | el _ _ => 4
  | over_value _ _ | over_cell _ _ _ _ | star_cell _ _ _ _ _ => 2
  | _ => 1 end.
Definition entries (P : sg) : list entry := let '(Sg _ es) := P in es.
Definition dir_of (P : sg) : dir := let '(Sg d _) := P in d.
Fixpoint total (f : entry -> nat) (es : list entry) : nat := match es with [] => 0 | e :: es => f e + total f es end.
Definition sg_size (P : sg) : nat := total entry_size (entries P).
Definition sg_mor (P : sg) : nat := total mor_size (entries P).
Definition tel_size (E : tel) : nat := match E with
  | ePt _ _ _ _ => 2 | eLift P _ => sg_mor P | eMor P _ => sg_size P + sg_mor P | eArr _ _ _ _ _ _ _ => 4 | eRes _ _ _ _ _ => 2 end.
Definition motive_tel (M : contraction_motive) : tel := match M with
  | ordinary_motive E => E
  | family_motive P sigma _ _ _ _ => eMor P sigma
  end.
Coercion ordinary_motive : tel >-> contraction_motive.

(* ** Substitution. A map f sends the variables that are free to terms; [up] is how it goes under m binders. The same
   traversal is used for renaming, with f ending in variables. *)
Section Traverse.
Context (V : Type) (at_var : V -> nat -> tm) (up : nat -> V -> V).
Fixpoint tr_ty (f : V) (A : ty) {struct A} : ty := match A with
  | star => star
  | maps Xs Z => maps (map (tr_tm f) Xs) (tr_tm f Z)
  | cell k g A t u => cell k g (tr_ty f A) (tr_tm f t) (tr_tm f u) end
with tr_tm (f : V) (t : tm) {struct t} : tm := match t with
  | var n => at_var f n
  | coh D A s => coh D A (map (tr_tm f) s)
  | op h s => op h (map (tr_tm f) s)
  | con M C p e => con (tr_motive f M) (tr_ty (up (tel_size (motive_tel M)) f) C) (tr_tm f p) (map (tr_tm f) e)
  | conb M C p => conb (tr_motive f M) (tr_ty (up (tel_size (motive_tel M)) f) C) (tr_tm f p)
  | inv b g A x y t s s' l r => inv b g (tr_ty f A) (tr_tm f x) (tr_tm f y) (tr_tm f t) (tr_tm f s) (tr_tm f s') (tr_tm f l) (tr_tm f r)
  | gen P i => gen (tr_sg f P) i
  | lft P s i => lft (tr_sg f P) (map (tr_tm f) s) i
  | arr Xs Ys A bs p q r i => arr (map (tr_tm f) Xs) (map (tr_tm f) Ys) (tr_tm f A) (map (fun b => (tr_tm f (fst b), tr_tm f (snd b))) bs) (tr_tm f p) (tr_tm f q) (tr_tm f r) i
  | res b A C Ws t i => res b (tr_tm f A) (tr_tm f C) (map (tr_tm f) Ws) (tr_tm f t) i end
with tr_tel (f : V) (E : tel) {struct E} : tel := match E with
  | ePt b g A u => ePt b g (tr_ty f A) (tr_tm f u)
  | eLift P s => eLift (tr_sg f P) (map (tr_tm f) s)
  | eMor P s => eMor (tr_sg f P) (map (tr_tm f) s)
  | eArr Xs Ys A bs p q r => eArr (map (tr_tm f) Xs) (map (tr_tm f) Ys) (tr_tm f A) (map (fun b => (tr_tm f (fst b), tr_tm f (snd b))) bs) (tr_tm f p) (tr_tm f q) (tr_tm f r)
  | eRes b A C Ws t => eRes b (tr_tm f A) (tr_tm f C) (map (tr_tm f) Ws) (tr_tm f t) end
with tr_sg (f : V) (P : sg) {struct P} : sg := match P with Sg d es =>
  Sg d ((fix go (es : list entry) : list entry := match es with [] => [] | e :: es' => tr_entry (up (total entry_size es') f) e :: go es' end) es) end
with tr_entry (f : V) (e : entry) {struct e} : entry := match e with
  | carrier => carrier | proj B => proj (tr_tm f B) | el v s => el v s
  | field A r => field (tr_ty f A) r | over w => over (tr_tm f w)
  | over_value w r => over_value (tr_value f w) r
  | over_cell w c i r => over_cell (tr_tm f w) (tr_tm f c) (map (tr_tm f) i) r
  | star_cell k F G r bs => star_cell k (tr_value f F) (tr_value f G) r (map (fun b => (tr_tm f (fst b), tr_tm f (snd b))) bs)
  | over_value_first w r => over_value_first (tr_value f w) r
  | over_cell_first w r => over_cell_first (tr_tm f w) r
  | star_cell_first F G r bs => star_cell_first (tr_value f F) (tr_value f G) r (map (fun b => (tr_tm f (fst b), tr_tm f (snd b))) bs) end
with tr_value (f : V) (w : value) {struct w} : value := match w with
  | pulled X t N F => pulled (tr_tm f X) (tr_tm f t) (tr_tm f N) (tr_fam f F)
  | itself N F => itself (tr_tm f N) (tr_fam f F)
  | structure Z P => structure (tr_tm f Z) (tr_sg f P) end
with tr_fam (f : V) (F : family) {struct F} : family := match F with Fam v s G => Fam v s (map (tr_tm f) G) | Val w => Val (tr_value f w) end
with tr_motive (f : V) (M : contraction_motive) {struct M} : contraction_motive := match M with
  | ordinary_motive E => ordinary_motive (tr_tel f E)
  | family_motive P sigma sources variance F G =>
      let under := up (tel_size (eMor P sigma)) f in
      family_motive (tr_sg f P) (map (tr_tm f) sigma) (map (tr_tm under) sources) variance
        (tr_motive_value under F) (tr_motive_value under G)
  end
with tr_motive_value (f : V) (w : motive_value) {struct w} : motive_value := match w with
  | motive_direct w => motive_direct (tr_value f w)
  | motive_after w t => motive_after (tr_value f w) (tr_tm f t)
  end.
End Traverse.
Definition up_ren (m : nat) (f : nat -> nat) (n : nat) : nat := if Nat.ltb n m then n else m + f (n - m).
Definition ren := tr_tm (nat -> nat) (fun f n => var (f n)) up_ren.
Definition ren_ty := tr_ty (nat -> nat) (fun f n => var (f n)) up_ren.
Definition wk (m : nat) : tm -> tm := ren (Nat.add m).
Definition wk_ty (m : nat) : ty -> ty := ren_ty (Nat.add m).
Definition up_sub (m : nat) (f : nat -> tm) (n : nat) : tm := if Nat.ltb n m then var n else wk m (f (n - m)).
Definition sub := tr_tm (nat -> tm) (fun f n => f n) up_sub.
Definition sub_ty := tr_ty (nat -> tm) (fun f n => f n) up_sub.
Definition sub_tel := tr_tel (nat -> tm) (fun f n => f n) up_sub.
Definition sub_sg := tr_sg (nat -> tm) (fun f n => f n) up_sub.
Definition sub_entry := tr_entry (nat -> tm) (fun f n => f n) up_sub.
Definition sub_value := tr_value (nat -> tm) (fun f n => f n) up_sub.
Definition sub_fam := tr_fam (nat -> tm) (fun f n => f n) up_sub.
Definition sub_motive := tr_motive (nat -> tm) (fun f n => f n) up_sub.
Definition sub_motive_value := tr_motive_value (nat -> tm) (fun f n => f n) up_sub.
Definition wk_sg (m : nat) := tr_sg (nat -> nat) (fun f n => var (f n)) up_ren (Nat.add m).
Definition wk_value (m : nat) := tr_value (nat -> nat) (fun f n => var (f n)) up_ren (Nat.add m).
(* Each context entry binds a variable in the entries to its left. *)
Fixpoint sub_ctx (f : nat -> tm) (Γ : list ty) : list ty := match Γ with
  | [] => []
  | A :: Δ => sub_ty (up_sub (length Δ) f) A :: sub_ctx f Δ
  end.
Definition sub_args (f : nat -> tm) (s : list tm) : list tm := map (sub f) s.
Definition compose_sub (s t : nat -> tm) : nat -> tm := fun n => sub t (s n).
(* A list s for the last entries, before the rest of the context *)
Definition at_ (s : list tm) (n : nat) : tm := nth n s (var (n - length s)).
Notation "t [! s ]" := (sub (at_ s) t) (at level 1, left associativity, format "t [! s ]").
Notation "A [^ s ]" := (sub_ty (at_ s) A) (at level 1, left associativity, format "A [^ s ]").
Definition ids (n : nat) : list tm := map var (seq 0 n).
(* First apply [s], then [t]. Both are complete finite substitutions for their domains. *)
Definition compose_args (s t : list tm) : list tm := sub_args (at_ t) s.
