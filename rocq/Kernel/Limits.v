(* The last structures that §7 names: pullbacks, lax commas and the objects L and R of χ; Inv; and Fib(X), with its variance
   and its side. Nothing here is a rule. *)
From CaTTExp.Kernel Require Export Named Equal.

(* ** Writing a signature. Its entries are given with levels, first the parameters and then the entries, and without
   records. [sig] writes the shortest record of each source, as the elaborator does (§6). *)
Definition unwk (k : nat) (t : tm) : tm := ren (fun n => n - k) t.
Definition over_last (k : nat) (t : tm) : bool := eqtm (wk k (unwk k t)) t.       (* t does not mention the last k entries *)
Fixpoint shortest (es : list entry) (t : tm) : option nat := match es with
  | [] => None | e :: es' => if over_last (entry_size e) t then shortest es' (unwk (entry_size e) t) else Some (length es) end.
Definition record (es : list entry) (e : entry) : entry := match e with
  | field A _ => field A (map (shortest es) (inputs (view A))) | e => e end.
Definition lower_entry (k : nat) := tr_entry (nat -> nat) (fun f n => var (f n)) up_ren (fun n => k - 1 - n).
Definition sig_with (rec : list entry -> entry -> entry) (d : dir) (params : nat) (es : list entry) (args : list tm) : sg :=
  sub_sg (at_ (rev args)) (Sg d (fold_left (fun es e => rec es (lower_entry (params + total entry_size es) e) :: es) es [])).
Definition sig := sig_with record.
Definition op_ (A : ty) : entry := field A [].

(* t ≡ u at a type of cells or of multimaps. For multimaps the gap is the last one *)
Definition last_gap (H : hom) : hom := match faces H with [] => set_gap (length (inputs H)) H | _ => H end.
Definition eqT (A : ty) (t u : tm) : ty := eq_ (last_gap (view A)) t u.
Definition arrT (A : ty) (t u : tm) : ty := to_ (last_gap (view A)) t u.
Definition reflT (A : ty) (t : tm) : tm := refl (last_gap (view A)) t.
Definition one_map (X Y : tm) (f : tm) : cel := map_cel [X] Y f.
Definition cong_T (A : ty) (t u c : tm) : tm := arrow_of (last_gap (view A)) t u c.          (* |c| *)
(* Inv(t) for a map t : X → Y: the entries c : X ≡ Y and d : |c| ≡ t *)
Definition Inv1 (X Y : tm) : ty := eqT star X Y.
Definition Inv2 (X Y t c : tm) : ty := eqT (maps [X] Y) (cong_T star X Y c) t.

(* ** E ×_X S for p : E → X and f : S → X *)
Definition pull_sg (E S_ X p f : tm) : sg := let v := var in
  sig Last 5 [carrier; op_ (maps [v 5] (v 0)); op_ (maps [v 5] (v 1));
    op_ (eqT (maps [v 5] (v 2)) (thenm (v 5) (v 0) (v 2) (v 6) (v 3)) (thenm (v 5) (v 1) (v 2) (v 7) (v 4)))] [E; S_; X; p; f].
Definition pull (E S_ X p f : tm) : tm := gen (pull_sg E S_ X p f) 0.
Definition into_pull (E S_ X p f : tm) (W e x i : tm) : tm := lft (pull_sg E S_ X p f) [i; x; e; W] 0.

(* ** Fibrations (§7). A cell between maps W → Z stands in the gap 1 for the side ◁ and 0 for the side ▷ *)
Definition gap_at (s : side) : nat := match s with After => 1 | Before => 0 end.
Section Fib.
Context (v : sign) (s : side).
Definition cellT (W Z t u : tm) : ty := cell To (gap_at s) (maps [W] Z) t u.
(* t → u for cocartesian families and u → t for cartesian ones, and the composites of such cells *)
Definition arrv (W Z t u : tm) : ty := match v with Cocart => cellT W Z t u | Cart => cellT W Z u t end.
Definition celv (W Z t u a : tm) : cel := Cel (view (arrv W Z t u)) a.
Definition thenv (a b : cel) : cel := match v with Cocart => seqc a b | Cart => seqc b a end.
Definition eqc (a b : cel) : ty := eq_ (hom_of a) (term a) (term b).
(* the comma T E of p : E → X, a point e with an arrow p(e) → x, or x → p(e) *)
Definition comma_sg (E X p : tm) : sg := let v := var in
  sig Last 3 [carrier; op_ (maps [v 3] (v 0)); op_ (maps [v 3] (v 1)); op_ (arrv (v 3) (v 1) (thenm (v 3) (v 0) (v 1) (v 4) (v 2)) (v 5))] [E; X; p].
Definition comma (E X p : tm) (i : nat) : tm := gen (comma_sg E X p) i.
(* L over T, E and an end u of the arrow; and R over E, X, p, T, u, u′ and a : u → u′ (u′ → u for cartesian families).
   L(u′): w : t ; u′ → e.  R(a): m : t ; u → e,  k : (t ; u′) ; p → e ; p,  r : m ▹ p ≡ ((t ◃ a) ▹ p) ; k *)
Definition Lsg (T E u : tm) : sg := let v := var in
  sig Last 3 [carrier; op_ (maps [v 3] (v 0)); op_ (maps [v 3] (v 1)); op_ (arrv (v 3) (v 1) (thenm (v 3) (v 0) (v 1) (v 4) (v 2)) (v 5))] [T; E; u].
Definition Rsg (E X p T u u' a : tm) : sg := let v := var in
  let W := v 7 in let t := v 8 in let e := v 9 in
  let tu := thenm W (v 3) (v 0) t (v 4) in let tu' := thenm W (v 3) (v 0) t (v 5) in let on g := thenm W (v 0) (v 1) g (v 2) in
  let m := celv W (v 0) tu e (v 10) in let k := celv W (v 1) (on tu') (on e) (v 11) in let ta := pre W t (celv (v 3) (v 0) (v 4) (v 5) (v 6)) in
  sig Last 7 [carrier; op_ (maps [W] (v 3)); op_ (maps [W] (v 0)); op_ (arrv W (v 0) tu e); op_ (arrv W (v 1) (on tu') (on e));
    op_ (eqc (postc m (v 1) (v 2)) (thenv (postc ta (v 1) (v 2)) k))] [E; X; p; T; u; u'; a].
(* (x ; y) ▹ p ≡ (x ▹ p) ; (y ▹ p), for x : g₀ → g₁ and y : g₁ → g₂ between maps A → B and p : B → X *)
Definition distr (A B g0 g1 x g2 y X p : tm) : tm := let v := var in
  let cx := celv (v 0) (v 1) (v 2) (v 3) (v 4) in let cy := celv (v 0) (v 1) (v 3) (v 5) (v 6) in
  gencoh [star; star; maps [v 0] (v 1); maps [v 0] (v 1); arrv (v 0) (v 1) (v 2) (v 3); maps [v 0] (v 1); arrv (v 0) (v 1) (v 3) (v 5); star; maps [v 1] (v 7)]
    (eqc (postc (thenv cx cy) (v 7) (v 8)) (thenv (postc cx (v 7) (v 8)) (postc cy (v 7) (v 8)))) [A; B; g0; g1; x; g2; y; X; p].
(* χ(a) : L(u′) → R(a), w ↦ ((t ◃ a) ; w, w ▹ p, a coherence). a is cocartesian (cartesian) if it is invertible *)
Section Chi.
Context (E X p T u u' a : tm).
Definition chi : tm :=
  let P := Lsg T E u' in let W := gen P 0 in let t := gen P 1 in let e := gen P 2 in
  let tu := thenm W T E t u in let tu' := thenm W T E t u' in
  let w := celv W E tu' e (gen P 3) in let ta := pre W t (celv T E u u' a) in
  lft (Rsg E X p T u u' a) [distr W E tu tu' (term ta) e (gen P 3) X p; term (postc w X p); term (thenv ta w); e; t; W] 0.
Definition cart1 : ty := Inv1 (gen (Lsg T E u') 0) (gen (Rsg E X p T u u' a) 0).
Definition cart2 (c : tm) : ty := Inv2 (gen (Lsg T E u') 0) (gen (Rsg E X p T u u' a) 0) chi c.
End Chi.
(* A lift of a cell φ from g ; p to f (from f to g ; p for cartesian families), for g : T → E and f : T → X: the types of
   α, o, ℓ, c and of the two entries of j, each over the earlier ones *)
Definition lift_ty (E X p T g f phi : tm) (i : nat) (al o l c j : tm) : ty :=
  let on h := thenm T E X h p in
  let o_ := Cel (view (cellT T X (on al) f)) (arrow_in (gap_at s) (last_gap (view (maps [T] X))) (on al) f o) in
  match i with
  | 0 => maps [T] E | 1 => eqT (maps [T] X) (on al) f | 2 => arrv T E g al
  | 3 => let l_ := postc (celv T E g al l) X p in match v with
      | Cocart => eqc (seqc l_ o_) (celv T X (on g) f phi)
      | Cart => eqc (seqc o_ (celv T X (on g) f phi)) l_ end
  | 4 => cart1 E X p T g al l | _ => cart2 E X p T g al l j end.
(* Fib(X): E, p : E → X, and a lift of the cell of the comma T E *)
Definition fib_ty (X E p : tm) (i : nat) (al o l c j : tm) : ty := match i with
  | 0 => star | 1 => maps [E] X
  | S (S i) => let T := comma E X p in lift_ty E X p (T 0) (T 1) (T 2) (T 3) i al o l c j end.
End Fib.
(* the parts of G : Fib(X), given as E, p, α, o, ℓ, c, j₁, j₂ with the last one first *)
Definition part_of (G : list tm) (i : nat) : tm := nth (7 - i) G (var 0).
Definition fib_ty_at (v : sign) (s : side) (X : tm) (G : list tm) (i : nat) : ty :=
  fib_ty v s X (part_of G 0) (part_of G 1) i (part_of G 2) (part_of G 3) (part_of G 4) (part_of G 5) (part_of G 6).
