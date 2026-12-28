(* Contraction, pasting and coherence checks for the executable rule checker. *)
From CaTTExp.Kernel Require Export Coherence Equal.

(* ** Contraction *)
Definition drop_var (y n : nat) : nat := if n <=? y then n else n - 1.
Definition misses_b (y : nat) (u : tm) : bool := eqtm (ren (skip y) (ren (drop_var y) u)) u &&
  (* u = var y would survive the round trip only if skip fixed y, which it does not *) true.
Definition mem (x : nat) := existsb (Nat.eqb x).
Definition try_step (D : list ty) (st : state) : option state :=
  let T := map (fun x => (x, now D st x)) (rest st) in
  let eqs := filter (fun p => match snd p with cell Eq _ _ _ _ => true | _ => false end) T in
  let top := fold_right (fun p n => Nat.max (levels (snd p)) n) 0 eqs in
  let good y u := mem y (rest st) && misses_b y u && match u with var z => y <? z | _ => true end in
  let go c y u g B := State (fun x => sub (fun n => if n =? y then u else if n =? c then refl_at g B u else var n) (kappa st x)) (without c y (rest st)) in
  fold_right (fun p r => match p with
    | (c, cell Eq g B l r') => if levels (snd p) =? top then
        match r' with var y => if good y l then Some (go c y l g B) else match l with var y => if good y r' then Some (go c y r' g B) else r | _ => r end
        | _ => match l with var y => if good y r' then Some (go c y r' g B) else r | _ => r end end else r
    | _ => r end) None eqs.
Fixpoint run_ct (n : nat) (D : list ty) (st : state) : option state := match n with 0 => None | S n =>
  match try_step D st with Some st' => run_ct n D st'
  | None => if forallb (fun x => match now D st x with cell Eq _ _ _ _ => false | _ => true end) (rest st) then Some st else None end end.
Definition contract (D : list ty) : option state := run_ct (S (length D)) D (State var (seq 0 (length D))).

(* ** Pasting contexts: the tree is found from its root *)
Section Tree.
Context (D : list (nat * ty)).
Definition typed (A : ty) : list nat := map fst (filter (fun p => eqty (snd p) A) D).
Fixpoint glob_along (next : ty -> option (list nat)) (g : nat) (A : ty) (points : list nat)
    (m x : nat) (acc : list nat) {struct m} : option (list nat) := match m with 0 => None | S m =>
  match flat_map (fun p => match snd p with cell To g' A' (var a) (var y) => if (g' =? g) && eqty A' A && (a =? x) then [y] else [] | _ => [] end) D with
  | [] => Some (acc ++ [x])
  | y :: _ => if mem y points then
      match next (cell To g A (var x) (var y)) with
      | Some P => glob_along next g A points m y (acc ++ x :: P)
      | None => None end
    else None end end.

(* the globular context that starts at a point of type A which is no target, by following cells out of it *)
Fixpoint glob (n : nat) (g : nat) (A : ty) (used : list nat) : option (list nat) := match n with 0 => None | S n =>
  let points := typed A in let pts := filter (fun x => negb (mem x used)) points in
  let targets := flat_map (fun p => match snd p with cell To g' A' _ (var y) => if (g' =? g) && eqty A' A then [y] else [] | _ => [] end) D in
  match filter (fun x => negb (mem x targets)) pts with
  | [x] => glob_along (fun B => glob n g B used) g A points (S (length D)) x []
  | _ => None end end.
Fixpoint grow (n : nat) (Y : nat) : option (list nat) := match n with 0 => None | S n =>
  if mem Y (typed star) then
  match nodup Nat.eq_dec (flat_map (fun p => match snd p with maps _ (var Z) => if Z =? Y then [fst p] else [] | _ => [] end) D) with
  | [] => Some [Y]
  | c :: _ => match find (fun p => fst p =? c) D with
      | Some (_, maps Xs Z) =>
          let g := fold_right (fun p r => match snd p with cell To g' (maps Xs' Z') _ _ => if eqty (maps Xs' Z') (maps Xs Z) then g' else r | _ => r end) 0 D in
          match glob (S (length D)) g (maps Xs Z) [], fold_right (fun X r => match X, r with var X, Some l => match grow n X with Some l' => Some (l' ++ l) | None => None end | _, _ => None end) (Some []) Xs with
          | Some P, Some l => if g <=? length Xs then Some (Y :: P ++ l) else None | _, _ => None end
      | _ => None end end else None end.
Definition is_pasting : bool :=
  let used := flat_map (fun p => match snd p with maps Xs _ => flat_map (fun X => match X with var X => [X] | _ => [] end) Xs | _ => [] end) D in
  match filter (fun Y => negb (mem Y used)) (typed star) with
  | [Y] => match grow (S (length D)) Y with
      | Some l => (length l =? length D) && forallb (fun p => mem (fst p) l) D && (length (nodup Nat.eq_dec l) =? length l) | None => false end
  | _ => false end.
End Tree.

Definition pasting_b (D : look) (xs : list nat) : bool :=
  is_pasting (map (fun x => (x, D x)) xs).

(* All inputs must be variables, in their given order. *)
Fixpoint names (Xs : list tm) : option (list nat) := match Xs with
  | [] => Some []
  | var X :: Xs => option_map (cons X) (names Xs)
  | _ => None
  end.

Fixpoint all_to_b (A : ty) : bool := match A with
  | cell k _ A _ _ => eqk k To && all_to_b A
  | maps _ _ => true
  | star => false
  end.

(* ** Generators and the one cell *)
Fixpoint eqg (G H : gcell) : bool := match G, H with GE X, GE Y => X =? Y
  | GN c Gs, GN d Hs => if c =? d then leqb eqg Gs Hs else false | _, _ => false end.
Fixpoint remove1 (G : gcell) (l : list gcell) : option (list gcell) := match l with [] => None
  | H :: l => if eqg G H then Some l else option_map (cons H) (remove1 G l) end.
Fixpoint minus (l m : list gcell) : list gcell := match m with [] => l | G :: m => match remove1 G l with Some l => minus l m | None => minus l m end end.
Fixpoint perm (l m : list gcell) : bool := match l with [] => match m with [] => true | _ => false end
  | G :: l => match remove1 G m with Some m => perm l m | None => false end end.

Definition tree_arguments (parse : nat -> list nat -> list (gcell * list nat))
    (ins Xs : list nat) : list (list gcell * list nat) :=
  fold_right (fun Y k Xs =>
    flat_map (fun p => map (fun q => (fst p :: fst q, snd q)) (k (snd p))) (parse Y Xs))
    (fun Xs => [([], Xs)]) ins Xs.

Section Find.
Context (D : look) (xs : list nat).
(* all generators with output Z whose leaves are a prefix of Xs, with the leaves that are left *)
Fixpoint trees (n : nat) (Z : nat) (Xs : list nat) : list (gcell * list nat) := match n with 0 => [] | S n =>
  if mem Z xs then
  match D Z, Xs with star, X :: Xs' => if X =? Z then [(GE X, Xs')] else [] | _, _ => [] end ++
  flat_map (fun c => if all_to_b (D c) then match base_of (view (D c)) with
    | Some (Ys, var Y) => if Y =? Z then match names Ys with
        | Some ins => map (fun p => (GN c (fst p), snd p)) (tree_arguments (trees n) ins Xs)
        | None => [] end else []
    | _ => [] end else []) xs else [] end.
Definition gens_of (Z : nat) (Xs : list nat) : list gcell :=
  flat_map (fun p => match snd p with [] => [fst p] | _ => [] end) (trees (S (length xs)) Z Xs).
Fixpoint stands_b (g o : nat) (G : gcell) : bool := match G with GE _ => true | GN c Gs =>
  let h := gap_of (view (D c)) in ((levels (D c) =? 0) || (o + sum leaves (firstn h Gs) =? g)) &&
  (fix go o Gs := match Gs with [] => true | G :: Gs => stands_b g o G && go (o + leaves G) Gs end) o Gs end.
(* all z with ∂z = b − a. A generator that ends in a part of a that b does not have, or starts there, is in every z *)
Fixpoint solve (n : nat) (Gs : list (gcell * list gcell * list gcell)) (a b : list gcell) (z : list gcell) : list (list gcell) :=
  let a' := minus a b in let b' := minus b a in
  match a', b' with
  | [], [] => [z]
  | x :: _, _ => match n with 0 => [z; GE 0 :: z] | S n =>                    (* some G starts at x *)
      flat_map (fun '(G, s, t) => match remove1 x s with Some _ => solve n Gs (a' ++ t) (b' ++ s) (G :: z) | None => [] end) Gs end
  | [], y :: _ => match n with 0 => [z; GE 0 :: z] | S n =>
      flat_map (fun '(G, s, t) => match remove1 y t with Some _ => solve n Gs (a' ++ t) (b' ++ s) (G :: z) | None => [] end) Gs end end.
Definition all_same (zs : list (list gcell)) : option (list gcell) := match zs with z :: zs => if forallb (perm z) zs then Some z else None | [] => None end.
Definition find_cell (g : nat) (Xs : list nat) (Z n : nat) (a b : list gcell) : option (list gcell) :=
  if mem Z xs && forallb (fun X => mem X xs) Xs then
  let Gs := filter (fun G => (degree D G =? n) && stands_b g 0 G) (gens_of Z Xs) in
  all_same (solve (length Gs * 2) (map (fun G => (G, part D true [G], part D false [G])) Gs) a b []) else None.
Definition find_map (Xs : list nat) (Z : nat) : option (list gcell) := match filter (fun G => degree D G =? 0) (gens_of Z Xs) with [G] => Some [G] | _ => None end.
End Find.
Fixpoint eval (n : nat) (D : look) (xs : list nat) (t : tm) : option (list gcell) := match n with 0 => None | S n => match t with
  | var x => if mem x xs then match D x with star => Some [GE x] | A =>
      if all_to_b A then match base_of (view A) with
      | Some (Xs, var Y) => match names Xs with
          | Some ins => if mem Y xs && forallb (fun X => mem X xs) ins
                        then Some [GN x (map GE ins)] else None
          | None => None end
      | _ => None end else None end else None
  | coh Θ A s => match contract Θ with None => None | Some st =>
      let D0 := now Θ st in
      if pasting_b D0 (rest st) then
        match one n D0 (rest st) (sub_ty (kappa st) A) with None => None | Some z =>
          let vs := map (fun x => if mem x (rest st) then eval n D xs (nth x s (var 0)) else Some []) (seq 0 (length Θ)) in
          if forallb (fun v => match v with Some _ => true | None => false end) vs
          then Some (flat_map (image (fun x => match nth x vs None with Some v => v | None => [] end)) z) else None end
      else None end
  | _ => None end end
with one (n : nat) (D : look) (xs : list nat) (A : ty) : option (list gcell) := match n with 0 => None | S n => match A with
  | star => None
  | maps Xs (var Z) => match names Xs with Some ins => find_map D xs ins Z | None => None end
  | maps _ _ => None
  | cell k g A t u => match eval n D xs t, eval n D xs u with
      | Some a, Some b => match k with Eq => if perm a b then Some [] else None
          | To => match base_of (view A) with
              | Some (Xs, var Z) => match names Xs with
                  | Some ins => find_cell D xs g ins Z (S (levels A)) a b
                  | None => None end
              | _ => None end end
      | _, _ => None end end end.
Fixpoint free_tm (t : tm) : bool := match t with var _ => true | coh D A s => forallb free_ty D && free_ty A && forallb free_tm s | _ => false end
with free_ty (A : ty) : bool := match A with star => true | maps Xs Z => forallb free_tm Xs && free_tm Z | cell _ _ A t u => free_ty A && free_tm t && free_tm u end.
Definition coherent_b (fuel : nat) (Θ : list ty) (A : ty) : bool :=
  match A with star => false | _ => true end && forallb free_ty Θ && free_ty A &&
  match contract Θ with None => false | Some st =>
    let D := now Θ st in
    pasting_b D (rest st) && match one fuel D (rest st) (sub_ty (kappa st) A) with Some _ => true | None => false end end.
