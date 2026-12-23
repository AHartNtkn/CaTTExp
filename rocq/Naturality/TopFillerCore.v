From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax PastingCheck GraySupport
  Naturality.Glue Naturality.Cylinder Naturality.Cells.
Import ListNotations.

(* A filler family for moving one cell (port parts R4 and R10).

   Cylinder.v computes t↑ from a family Kf of fillers, one for each coherence
   and selection. [top_filler] is such a family for selections made of one cell
   that is not in the boundary of another variable, in every dimension. Then
   t↑ is the action of t on a cell: its type is t⁻ ⇛ t⁺ up to the actions of
   the boundary of t.

   - Q↑Y is then a pasting context, and the filler is one coherence, or an
     opposite of one (see [coherent]).
   - Inside t, a composite can have an argument that is selected together with
     its boundary. For composites of two discs the filler is written out: the
     whiskers p ∗ θ and θ ∗ q along every cut with θ, its source and its target
     selected; the vertical composite with everything from some dimension up
     selected; and p ∗ θ along j with everything from dimension j up selected,
     when θ is one dimension above p.
   Any other coherence and selection gives junk, which the kernel rejects at
   the type asked for. Nothing is proved about the family; the checker is run on
   what it gives (TopFillerTest.v). *)
Section TopFiller.
Context {K : Type} (eqk : K -> K -> bool).
(* A cell a ⇛ b from a coherence b ⇛ a, where only the latter exists *)
Context (opposite : cell_over K -> Tm K).
Local Notation cell := (cell_over K).

(* Vertical composites along dimension k, as lists of (k+1)-cells, and
   rewriting in them. Triangle.v is the case k = 1. *)
Definition no_cell : cell := (var 0, star).
Definition along k (cs : list cell) : cell :=
  match cs with [] => no_cell | c :: rest => fold_left (cc k) rest c end.
Fixpoint stack_ctx k n : Ctx K * list cell :=
  match n with
  | 0 => (disc k, [])
  | S m =>
      let '(G, cs) := stack_ctx k m in
      let e := len G in
      let from := match m with 0 => 2 * k | S i => 2 * k + 2 * i + 1 end in
      let A := arr (sph k) (var from) (var e) in
      (extend (extend G (sph k)) A, cs ++ [(var (S e), A)])
  end.
Definition stack_args (cs : list cell) : list (Tm K) :=
  bd (base (hd no_cell cs)) ++ from (hd no_cell cs) :: flat_map (fun c => [to c; fst c]) cs.
Definition coherence (G : Ctx K) (args : list (Tm K)) (s t : cell) (s' t' : cell) : cell :=
  (coh G (arr (snd s) (fst s) (fst t)) (of_list sub_empty args), arr (snd s') (fst s') (fst t')).
Definition stack_coh k (cs : list cell) (S T : list cell -> cell) : cell :=
  let '(G, vars) := stack_ctx k (length cs) in coherence G (stack_args cs) (S vars) (T vars) (S cs) (T cs).

Definition grouped_at k pre n (cs : list cell) : cell :=
  let mid := along k (firstn n (skipn pre cs)) in
  let left := match pre with 0 => mid | _ => cc k (along k (firstn pre cs)) mid end in
  match skipn (pre + n) cs with [] => left | post => cc k left (along k post) end.
Definition inside_at k pre n (cs : list cell) (theta : cell) : cell :=
  let left := match pre with 0 => theta | _ => cc k (along k (firstn pre cs)) theta end in
  match skipn (pre + n) cs with [] => left | post => cc k left (along k post) end.
Definition rewrite_at k pre n (step : cell * list cell) (s : list cell * list cell) : list cell * list cell :=
  let '(cs, done) := s in
  let next := firstn pre cs ++ snd step ++ skipn (pre + n) cs in
  (next, done ++ [stack_coh k cs (along k) (grouped_at k pre n); inside_at k pre n cs (fst step);
                  stack_coh k next (grouped_at k pre (length (snd step))) (along k)]).

(* The cells of Q↑Y that belong to variable i of Q *)
Definition ctx_cell (D : Ctx K) i : cell := (var i, match lookup D i with Some A => A | None => star end).

(* θ ∗ q and p ∗ θ along j distribute over vertical composites of two
   (k+1)-cells, j < k. The flag gives the direction: true from the composite of
   the whiskers to the whisker of the composite. *)
Definition distribute (G : Ctx K) args k (whisker whisker' : cell -> cell) (vars cs : list cell) (gather : bool) : cell :=
  let S f (l : list cell) := cc k (f (nth 0 l no_cell)) (f (nth 1 l no_cell)) in
  let T f (l : list cell) := f (along k l) in
  if gather then coherence G args (S whisker' vars) (T whisker' vars) (S whisker cs) (T whisker cs)
  else coherence G args (T whisker' vars) (S whisker' vars) (T whisker cs) (S whisker cs).

Definition distribute_left j k (p : cell) (cs : list cell) : bool -> cell :=
  let G0 := glue (S j) (S k) j in
  let l := len G0 in
  let A := base (ctx_cell G0 (l - 1)) in
  let G := extend (extend G0 A) (arr A (var (l - 2)) (var l)) in
  let B := bd (snd (hd no_cell cs)) in
  distribute G
    (bd (snd p) ++ [fst p; nth (2 * j + 1) B (var 0)] ++ skipn (2 * j + 2) B ++ [fst (hd no_cell cs)]
      ++ flat_map (fun c => [to c; fst c]) (tl cs))
    k (cc j p) (cc j (ctx_cell G (2 * S j))) [ctx_cell G (l - 1); ctx_cell G (S l)] cs.

Definition distribute_right j k (q : cell) (cs : list cell) : bool -> cell :=
  let '(G0, vars) := stack_ctx k 2 in
  let l := len G0 in
  let G := extend (extend G0 (sph j)) (arr (sph j) (var (2 * j + 1)) (var l)) in
  distribute G (stack_args cs ++ [to q; fst q])
    k (fun c => cc j c q) (fun c => cc j c (ctx_cell G (S l))) vars cs.

(* Two squares u₁ ∗ m ⇛ s ∗ w₁ and u₂ ∗ t ⇛ m ∗ w₂ along k, each given as
   (u, w, square), make (u₁ ∗ u₂) ∗ t ⇛ s ∗ (w₁ ∗ w₂), as a list to compose. *)
Definition exchange k (one two : cell * cell * cell) (s m t : cell) : list cell :=
  let '(u1, w1, sq1) := one in let '(u2, w2, sq2) := two in
  let first := rewrite_at k 1 2 (sq2, [m; w2]) ([u1; u2; t], []) in
  let both := rewrite_at k 0 2 (sq1, [s; w1]) first in
  snd both ++ [stack_coh k (fst both) (along k) (grouped_at k 1 2)].

(* A coherence S ⇛ T between groupings of a composite of (k+1)-cells along k is
   natural in the cell at position pos, for φ : w ⇛ w′ there:
   S(φ) ∗ coh(w′) ⇛ coh(w) ∗ T(φ) along k + 1. *)
Fixpoint stack_ctx_at k pos n : Ctx K * list cell * cell * cell :=
  match n with
  | 0 => (disc k, [], no_cell, no_cell)
  | S m =>
      let '(G, cs, w', phi) := stack_ctx_at k pos m in
      let e := len G in
      let source := match m with 0 => 2 * k | S i => if i =? pos then e - 4 else e - 2 end in
      let A := arr (sph k) (var source) (var e) in
      let G := extend (extend G (sph k)) A in
      if m =? pos then
        let P := arr A (var (S e)) (var (e + 2)) in
        (extend (extend G A) P, cs ++ [(var (S e), A)], (var (e + 2), A), (var (e + 3), P))
      else (G, cs ++ [(var (S e), A)], w', phi)
  end.
Definition put pos (c : cell) (cs : list cell) := firstn pos cs ++ c :: skipn (S pos) cs.
Definition natural k pos (S T : list cell -> cell) (cs : list cell) (w' phi : cell) : cell :=
  let '(G, vs, v', psi) := stack_ctx_at k pos (length cs) in
  let args := bd (base (hd no_cell cs)) ++ from (hd no_cell cs) ::
    concat (map (fun '(i, c) => if i =? pos then [to c; fst c; fst w'; fst phi] else [to c; fst c])
      (combine (seq 0 (length cs)) cs)) in
  let source cs w' phi : cell := cc (Datatypes.S k) (S (put pos phi cs)) (stack_coh k (put pos w' cs) S T) in
  let target cs phi := cc (Datatypes.S k) (stack_coh k cs S T) (T (put pos phi cs)) in
  coherence G args (source vs v' psi) (target vs psi) (source cs w' phi) (target cs phi).

(* The interchange of two (k+1)-cells p, q along j < k: q first, then p, to p
   first, then q. *)
Definition interchange j k (p q : cell) : cell :=
  let G := glue (S k) (S k) j in
  let l := len G in
  let B := bd (snd q) in
  let source p q := cc k (cc j (from p, base p) q) (cc j p (to q, base q)) in
  let target p q := cc k (cc j p (from q, base q)) (cc j (to p, base p) q) in
  let vp := ctx_cell G (2 * S k) in let vq := ctx_cell G (l - 1) in
  coherence G (bd (snd p) ++ [fst p; nth (2 * j + 1) B (var 0)] ++ skipn (2 * j + 2) B ++ [fst q])
    (source vp vq) (target vp vq) (source p q) (target p q).

Section Family.
Context (Kf : filler (K:=K)).
Variables (Q : Ctx K) (Y : Sel).
Let D := cyl_ctx Kf Q Y.
Let minus i := ctx_cell D (base_of Y i).
Let plus i := ctx_cell D (base_of Y i + 1).
Let up i := ctx_cell D (base_of Y i + 2).

(* θ₁ ∗ θ₂ along k, for (k+1)-cells selected with their boundary from
   dimension m up, m ≤ k: the whiskers along m, …, k − 1 distribute over the
   composite, then the square of θ₂, the square of θ₁, and back. *)
Definition vertical m k : cell :=
  let dims := seq m (k - m) in
  let right i c := cc i c (up (2 * i + 1)) in
  let left i c := cc i (up (2 * i)) c in
  let all (f : nat -> cell -> cell) js c := fold_left (fun c i => f i c) js c in
  let one := 2 * k + 2 in let two := 2 * k + 4 in
  let s := up (2 * k) in let t := up (2 * k + 3) in
  let part (f : nat -> cell -> cell) i (step : cell) := all f (seq (S i) (k - S i)) step in
  let ends f v i := map (all f (seq m (i - m))) [v one; v two] in
  along (S k) (map (fun i => cc k (part right i (distribute_right i k (up (2 * i + 1)) (ends right minus i) false)) t) dims
  ++ exchange k (all right dims (minus one), all left dims (plus one), up one)
       (all right dims (minus two), all left dims (plus two), up two) s (up (2 * k + 1)) t
  ++ map (fun i => cc k s (part left i (distribute_left i k (up (2 * i)) (ends left plus i) true))) (rev dims)).

(* p ∗ θ and θ ∗ q along j, for a (k+1)-cell θ selected with its k-boundary,
   j < k: the whiskered square of θ. *)
Definition whisker_left j k : cell :=
  let p := minus (2 * j + 2) in
  let l := len Q in
  let theta := l - 1 in let s := l - 3 in let t := l - 2 in
  along (S k) [distribute_left j k p [minus theta; up t] true; cc j p (up theta);
               distribute_left j k p [up s; plus theta] false].
Definition whisker_right j k : cell :=
  let q := minus (len Q - 1) in
  let theta := 2 * k + 2 in let s := 2 * k in let t := 2 * k + 1 in
  along (S k) [distribute_right j k q [minus theta; up t] true; cc j (up theta) q;
               distribute_right j k q [up s; plus theta] false].

(* p ∗ θ along j, for a (j+1)-cell p and a (j+2)-cell θ, everything from
   dimension j up selected. With θ : b ⇛ b′ the ends contain the squares of p ∗ b and
   p ∗ b′, which [exchange] gives as lists. The cell p⁻ ∗ θ⁻ moves through the
   second list one entry at a time: each entry is natural in θ, except that
   the square of b′ becomes the square of b by θ↑, and the square of p passes
   θ by an interchange. *)
Definition whisker_left_all j : cell :=
  let k := S j in
  let f := up (2 * j) in let g := up (2 * j + 1) in let h := up (2 * j + 3) in
  let pp := 2 * j + 2 in let b := 2 * j + 4 in let b' := 2 * j + 5 in let th := 2 * j + 6 in
  let low b := exchange j (minus pp, plus pp, up pp) (minus b, plus b, up b) f g h in
  let p := minus pp in
  let theta := cc j (minus th) h in let theta' := cc j g (plus th) in
  let squares := [
    natural j 1 (along j) (grouped_at j 1 2) [p; minus b; h] (minus b') (minus th);
    along (S k) [distribute_left j k p [theta; up b'] true; cc j p (up th); distribute_left j k p [up b; theta'] false];
    natural j 2 (grouped_at j 1 2) (along j) [p; g; plus b] (plus b') (plus th);
    natural j 2 (along j) (grouped_at j 0 2) [p; g; plus b] (plus b') (plus th);
    interchange j k (up pp) (plus th);
    natural j 2 (grouped_at j 0 2) (along j) [f; plus pp; plus b] (plus b') (plus th);
    natural j 2 (along j) (grouped_at j 1 2) [f; plus pp; plus b] (plus b') (plus th)] in
  let u := plus th in let q := plus pp in
  let passing := [cc j p theta; cc j p theta'; cc j (cc j p g) u; cc j (cc j p g) u;
                  cc j (cc j f q) u; cc j (cc j f q) u; cc j f (cc j q u)] in
  let start := cc j (cc j p (minus th)) h :: low b' in
  let moved := fold_left (fun '(i, s) '(square, e) =>
      (S i, rewrite_at k i 2 (square, [e; nth i passing no_cell]) s))
    (combine squares (low b)) (0, (start, [])) in
  along (S k) (stack_coh k start (grouped_at k 1 7) (along k) :: snd (snd moved)).

(* The coherence is a composite of two discs. *)
Definition same_sel (Z : Sel) := (length Y =? length Z) && forallb (fun p => Bool.eqb (fst p) (snd p)) (combine Y Z).
Definition only (chosen : list nat) : Sel := map (fun i => existsb (Nat.eqb i) chosen) (seq 0 (len Q)).
Definition composite (B : Ty K) p q k := eqb_ctx K eqk Q (glue p q k) && eqb_ty K eqk B (glue_ty p q k).
Definition by_shape (B : Ty K) : Tm K :=
  let k := dim K B - 1 in
  let l := len Q in
  match (if composite B (S k) (S k) k then find (fun m => same_sel (only (seq (2 * m) (l - 2 * m)))) (seq 0 (S k)) else None) with
  | Some m => fst (vertical m k)
  | None =>
  if (1 <=? k) && composite B k (S k) (k - 1) && same_sel (only (seq (2 * (k - 1)) (l - 2 * (k - 1))))
  then fst (whisker_left_all (k - 1)) else
  match find (fun j => composite B (S j) (S k) j && same_sel (only [l-3; l-2; l-1])) (seq 0 k) with
  | Some j => fst (whisker_left j k)
  | None => match find (fun j => composite B (S k) (S j) j && same_sel (only [2*k; 2*k+1; 2*k+2])) (seq 0 k) with
    | Some j => fst (whisker_right j k)
    | None => junk
    end
  end
  end.
End Family.

(* If Q↑Y is itself a pasting context, for instance when only top cells are
   selected, the filler is one coherence. The Gray side condition can allow
   only its reverse: the interchanger of ρ and G is natural in G in one
   direction. Then the filler is [opposite] of the reverse. In the kernel this is the
   (DES) inverse, which is typed when the kernel finds the reverse inv, for
   instance when ρ is inv. *)
Definition coherent (D : Ctx K) (T : Ty K) : Tm K :=
  match T with
  | arr A a b =>
      if gray_side D A a b then coh D T (id_sub_n K (len D))
      else opposite (coh D (arr A b a) (id_sub_n K (len D)), arr A b a)
  | star => junk
  end.
Fixpoint top_filler (n : nat) : filler (K:=K) := fun Q B Y =>
  match n with
  | 0 => junk
  | S m =>
      let Kf := top_filler m in
      let D := cyl_ctx Kf Q Y in
      if check_pasting eqk D
      then coherent D (cyl_ty Kf (gen Y) (coh_id Q B) B)
      else by_shape Kf Q Y B
  end.
End TopFiller.

