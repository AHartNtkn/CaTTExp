From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax PastingCheck GraySupport Kernel.Names
  Naturality.Glue Naturality.Cylinder Naturality.Lid.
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
     its source and target. For composites of two discs the filler is written
     out: the whiskers p ∗ θ and θ ∗ q along every cut, and the vertical
     composite.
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

Section Family.
Context (Kf : filler (K:=K)).
Variables (Q : Ctx K) (Y : Sel).
Let D := cyl_ctx Kf Q Y.
Let minus i := ctx_cell D (base_of Y i).
Let plus i := ctx_cell D (base_of Y i + 1).
Let up i := ctx_cell D (base_of Y i + 2).

(* θ₁ ∗ θ₂ along k, for (k+1)-cells selected with their k-boundaries: the square
   of θ₂, then the square of θ₁. *)
Definition vertical k : cell :=
  let one := 2 * k + 2 in let two := 2 * k + 4 in
  let s := 2 * k in let m := 2 * k + 1 in let t := 2 * k + 3 in
  let first := rewrite_at k 1 2 (up two, [up m; plus two]) ([minus one; minus two; up t], []) in
  let both := rewrite_at k 0 2 (up one, [up s; plus one]) first in
  along (S k) (snd both ++ [stack_coh k (fst both) (along k) (grouped_at k 1 2)]).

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

(* The coherence is a composite of two discs. *)
Definition same_sel (Z : Sel) := (length Y =? length Z) && forallb (fun p => Bool.eqb (fst p) (snd p)) (combine Y Z).
Definition only (chosen : list nat) : Sel := map (fun i => existsb (Nat.eqb i) chosen) (seq 0 (len Q)).
Definition composite (B : Ty K) p q k := eqb_ctx K eqk Q (glue p q k) && eqb_ty K eqk B (glue_ty p q k).
Definition by_shape (B : Ty K) : Tm K :=
  let k := dim K B - 1 in
  let l := len Q in
  if composite B (S k) (S k) k && same_sel (only [2*k; 2*k+1; 2*k+2; 2*k+3; 2*k+4]) then fst (vertical k) else
  match find (fun j => composite B (S j) (S k) j && same_sel (only [l-3; l-2; l-1])) (seq 0 k) with
  | Some j => fst (whisker_left j k)
  | None => match find (fun j => composite B (S k) (S j) j && same_sel (only [2*k; 2*k+1; 2*k+2])) (seq 0 k) with
    | Some j => fst (whisker_right j k)
    | None => junk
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

(* In the kernel, opposites are (DES) inverses. *)
Definition kernel_filler : nat -> filler (K:=kernel_name) :=
  top_filler kernel_name_eqb (fun c => fst (linv c)).
