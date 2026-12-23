(* Tests for the definition of a fibration (spec/kernel-summary.md §7;
   notes/fibrations-by-lifts.md), in bicategories. The definition is a context of the kernel;
   its reading in a 2-category is what is tested here, not the kernel.

   PROVED
   - [old_form_not_a_property]: the form (E, p, α, o, u, v, Inv(η ◃ u), Inv(u ▹ α)) is not a
     property of (E, p). At p = 1_X, for X = [two_objects] (two objects, types as maps between
     them, functions as cells), there are two lax units u over X, both with inverses on
     identities, and no invertible cell over X joins them. The second one comes from
     G A = A × {0,1}. It corrects F1 of notes/reviews/fib-as-adjunction-check-2026-12-23.md,
     whose second unit is not lax natural.
   - [comma_component_refuses]: asking that the comma component of u is invertible excludes it.
   - [P_onto_points], [P_onto_arrows], [P_onto_cells]: the new form accepts p = 1_X for every
     bicategory X, with α = cod and the cell of the comma as the lift. P : L → Q is onto on
     points up to an invertible arrow, a bijection on arrows over each pair (w, q), and it
     reflects and preserves the condition on the cells over it. The fillers of squares need
     not be invertible.
   - [endo_lift_at_points], [endo_lift_refused]: over ⊤, a lift with component 1 and a
     non-invertible naturality cell is refused, and it would pass if P were tested at single
     points only.

   NOT PROVED, or only modelled
   - The three tests are at p = 1_X and at E → ⊤ only. There is no general p : E → X, no proof
     that the new form is a property, and nothing in dimension above 2.
   - The entries are the 2-categorical readings. In [unit_over] the entry v is built in: the
     second side of u at an arrow is an identity, and the second part of its naturality cell is
     the coherence. Inv(u ▹ α) is then automatic and is not stated. That these
     readings are what the kernel's entries mean in a 2-category is not proved.
   - The lax cotensor is given by its arrows, squares, cells of squares and composition; that
     these form a bicategory is not proved, and neither is that P preserves composition.
   No axioms. *)
From Stdlib Require Import Bool.Bool.
Set Primitive Projections.

(* 1. Bicategories. Composites are written in the order of the arrows. *)
Record bicat := {
  Ob : Type;
  H : Ob -> Ob -> Type;
  C : forall {a b}, H a b -> H a b -> Type;
  one : forall a, H a a;
  m : forall {a b c}, H a b -> H b c -> H a c;
  i : forall {a b} (f : H a b), C f f;
  v : forall {a b} {f g h : H a b}, C f g -> C g h -> C f h;
  wl : forall {a b c} (f : H a b) {g g' : H b c}, C g g' -> C (m f g) (m f g');
  wr : forall {a b c} {f f' : H a b}, C f f' -> forall g : H b c, C (m f g) (m f' g);
  ass : forall {a b c d} (f : H a b) (g : H b c) (h : H c d), C (m (m f g) h) (m f (m g h));
  ass' : forall {a b c d} (f : H a b) (g : H b c) (h : H c d), C (m f (m g h)) (m (m f g) h);
  lu : forall {a b} (f : H a b), C (m (one a) f) f;
  lu' : forall {a b} (f : H a b), C f (m (one a) f);
  ru : forall {a b} (f : H a b), C (m f (one b)) f;
  ru' : forall {a b} (f : H a b), C f (m f (one b));
  v_il : forall a b (f g : H a b) (x : C f g), v (i f) x = x;
  v_ir : forall a b (f g : H a b) (x : C f g), v x (i g) = x;
  v_ass : forall a b (f g h k : H a b) (x : C f g) (y : C g h) (z : C h k), v (v x y) z = v x (v y z);
  wl_i : forall a b c (f : H a b) (g : H b c), wl f (i g) = i (m f g);
  wr_i : forall a b c (f : H a b) (g : H b c), wr (i f) g = i (m f g);
  wl_v : forall a b c (f : H a b) (g h k : H b c) (x : C g h) (y : C h k), wl f (v x y) = v (wl f x) (wl f y);
  wr_v : forall a b c (f g h : H a b) (k : H b c) (x : C f g) (y : C g h), wr (v x y) k = v (wr x k) (wr y k);
  exch : forall a b c (f f' : H a b) (g g' : H b c) (x : C f f') (y : C g g'), v (wr x g) (wl f' y) = v (wl f y) (wr x g');
  ass_inv : forall a b c d (f : H a b) (g : H b c) (h : H c d), v (ass f g h) (ass' f g h) = i _;
  inv_ass : forall a b c d (f : H a b) (g : H b c) (h : H c d), v (ass' f g h) (ass f g h) = i _;
  lu_inv : forall a b (f : H a b), v (lu f) (lu' f) = i _;
  inv_lu : forall a b (f : H a b), v (lu' f) (lu f) = i _;
  ru_inv : forall a b (f : H a b), v (ru f) (ru' f) = i _;
  inv_ru : forall a b (f : H a b), v (ru' f) (ru f) = i _;
  ass_l : forall a b c d (f f' : H a b) (g : H b c) (h : H c d) (x : C f f'), v (wr (wr x g) h) (ass f' g h) = v (ass f g h) (wr x (m g h));
  ass_m : forall a b c d (f : H a b) (g g' : H b c) (h : H c d) (x : C g g'), v (wr (wl f x) h) (ass f g' h) = v (ass f g h) (wl f (wr x h));
  ass_r : forall a b c d (f : H a b) (g : H b c) (h h' : H c d) (x : C h h'), v (wl (m f g) x) (ass f g h') = v (ass f g h) (wl f (wl g x));
  lu_nat : forall a b (f g : H a b) (x : C f g), v (wl (one a) x) (lu g) = v (lu f) x;
  ru_nat : forall a b (f g : H a b) (x : C f g), v (wr x (one b)) (ru g) = v (ru f) x;
  triangle : forall a b c (f : H a b) (g : H b c), v (ass f (one b) g) (wl f (lu g)) = wr (ru f) g;
  pentagon : forall a b c d e (f : H a b) (g : H b c) (h : H c d) (k : H d e),
    v (wr (ass f g h) k) (v (ass f (m g h) k) (wl f (ass g h k))) = v (ass (m f g) h k) (ass f g (m h k))
}.
Arguments H {b} _ _ : rename. Arguments C {b a b0} _ _ : rename. Arguments one {b} a : rename. Arguments m {b a b0 c} _ _ : rename. Arguments i {b a b0} f : rename.
Arguments v {b a b0 f g h} _ _ : rename. Arguments wl {b a b0 c} f {g g'} _ : rename. Arguments wr {b a b0 c f f'} _ g : rename.
Arguments ass {b a b0 c d} f g h : rename. Arguments ass' {b a b0 c d} f g h : rename.
Arguments lu {b a b0} f : rename. Arguments lu' {b a b0} f : rename. Arguments ru {b a b0} f : rename. Arguments ru' {b a b0} f : rename.
Definition is_iso {X : bicat} {a b : Ob X} {f g : H a b} (x : C f g) := { y : C g f & (v x y = i f) * (v y x = i g) }%type.

(* 2. The lax cotensor [I, X]: arrows f, squares f ; w1 → w0 ; f', and cells of squares *)
Section Arrows.
Context {X : bicat}.
Record arrow := { src : Ob X; tgt : Ob X; map : H src tgt }.
Record square (s t : arrow) := { w0 : H (src s) (src t); w1 : H (tgt s) (tgt t); fill : C (m (map s) w1) (m w0 (map t)) }.
Arguments w0 {s t}. Arguments w1 {s t}. Arguments fill {s t}.
Record square_cell {s t : arrow} (w w' : square s t) := {
  t0 : C (w0 w) (w0 w'); t1 : C (w1 w) (w1 w');
  fits : v (fill w) (wr t0 (map t)) = v (wl (map s) t1) (fill w') }.
Definition square_one (s : arrow) : square s s := {| w0 := one (src s); w1 := one (tgt s); fill := v (ru (map s)) (lu' (map s)) |}.
Definition square_comp {r s t : arrow} (w : square r s) (w' : square s t) : square r t :=
  {| w0 := m (w0 w) (w0 w'); w1 := m (w1 w) (w1 w');
     fill := v (ass' (map r) (w1 w) (w1 w')) (v (wr (fill w) (w1 w')) (v (ass (w0 w) (map s) (w1 w'))
       (v (wl (w0 w) (fill w')) (ass' (w0 w) (w0 w') (map t))))) |}.
(* η, on objects and on maps *)
Definition eta (b : Ob X) : arrow := {| src := b; tgt := b; map := one b |}.
Definition eta_map {b b' : Ob X} (g : H b b') : square (eta b) (eta b') := Build_square (eta b) (eta b') g g (v (lu g) (ru' g)).

(* 3. The unit u : 1 → cod ; η over X, a lax transformation. u at f is a square from f to
   the identity of its end, whose second side is an identity (this is v). At a square w
   it has a cell of squares u(s) ; η(cod w) → w ; u(t), whose second part is
   the coherence 1 ; w1 → w1 ; 1 (v again). *)
Definition at_obj (u0 : forall s, H (src s) (tgt s)) (u1 : forall s, C (m (map s) (one (tgt s))) (m (u0 s) (one (tgt s)))) s : square s (eta (tgt s)) :=
  Build_square s (eta (tgt s)) (u0 s) (one (tgt s)) (u1 s).
Record unit_over := {
  u0 : forall s, H (src s) (tgt s);
  u1 : forall s, C (m (map s) (one (tgt s))) (m (u0 s) (one (tgt s)));
  n0 : forall s t (w : square s t), C (m (u0 s) (w1 w)) (m (w0 w) (u0 t));
  n_fits : forall s t (w : square s t),
    v (fill (square_comp (at_obj u0 u1 s) (eta_map (w1 w)))) (wr (n0 s t w) (one (tgt t)))
    = v (wl (map s) (v (lu (w1 w)) (ru' (w1 w)))) (fill (square_comp w (at_obj u0 u1 t)));
  n_one : forall s, n0 s s (square_one s) = v (ru (u0 s)) (lu' (u0 s));
  n_comp : forall r s t (w : square r s) (w' : square s t),
    n0 r t (square_comp w w') = v (ass' (u0 r) (w1 w) (w1 w')) (v (wr (n0 r s w) (w1 w')) (v (ass (w0 w) (u0 s) (w1 w'))
      (v (wl (w0 w) (n0 s t w')) (ass' (w0 w) (w0 w') (u0 t)))));
  n_nat : forall s t (w w' : square s t) (x : square_cell w w'), v (n0 s t w) (wr (t0 _ _ x) (u0 t)) = v (wl (u0 s) (t1 _ _ x)) (n0 s t w') }.

(* 4. The other entries. Inv(η ◃ u): on identities, u is joined to the identity transformation.
   Inv(u ▹ α) holds for every u, because the second parts of u are coherences. *)
Record unit_at_eta (u : unit_over) := {
  z : forall b, C (u0 u (eta b)) (one b);
  z_iso : forall b, is_iso (z b);
  z_fill : forall b, v (u1 u (eta b)) (wr (z b) (one b)) = i (m (one b) (one b));
  z_nat : forall b b' (g : H b b'), v (n0 u _ _ (eta_map g)) (wl g (z b')) = v (wr (z b) g) (v (lu g) (ru' g)) }.
(* Two units are joined by an invertible cell over X *)
Record joined (u u' : unit_over) := {
  j0 : forall s, C (u0 u s) (u0 u' s);
  j_iso : forall s, is_iso (j0 s);
  j_fill : forall s, v (u1 u s) (wr (j0 s) (one (tgt s))) = u1 u' s;
  j_nat : forall s t (w : square s t), v (n0 u _ _ w) (wl (w0 w) (j0 t)) = v (wr (j0 s) (w1 w)) (n0 u' _ _ w) }.
End Arrows.
Arguments arrow : clear implicits. Arguments unit_over : clear implicits. Arguments w0 {X s t}. Arguments w1 {X s t}. Arguments fill {X s t}. Arguments t0 {X s t w w'}. Arguments t1 {X s t w w'}. Arguments fits {X s t w w'}.

(* 5. The suspension of the category of types: two objects, one map from an object to
   itself, types as maps from the first to the second, and functions as cells. *)
Definition hom (a b : bool) : Type := match a, b with false, true => Set | true, false => Empty_set | _, _ => unit end.
Definition cell (a b : bool) : hom a b -> hom a b -> Type :=
  match a, b with false, true => fun A B : Set => A -> B | true, false => fun _ _ => unit | _, _ => fun _ _ => unit end.
Definition idm (a : bool) : hom a a := match a with true => tt | false => tt end.
Definition comp (a b c : bool) : hom a b -> hom b c -> hom a c :=
  match a, b, c with
  | false, false, false => fun _ _ => tt | true, true, true => fun _ _ => tt
  | false, false, true => fun _ A => A | false, true, true => fun A _ => A
  | true, false, _ => fun x _ => match x with end | _, true, false => fun _ x => match x with end end.
Definition cell_id a b : forall f : hom a b, cell a b f f :=
  match a, b with false, true => fun _ x => x | true, false => fun _ => tt | true, true => fun _ => tt | false, false => fun _ => tt end.
Definition cell_v a b : forall f g h : hom a b, cell a b f g -> cell a b g h -> cell a b f h :=
  match a, b with false, true => fun _ _ _ p q x => q (p x) | true, false => fun _ _ _ _ _ => tt | true, true => fun _ _ _ _ _ => tt | false, false => fun _ _ _ _ _ => tt end.
Definition cell_wl a b c : forall (f : hom a b) (g g' : hom b c), cell b c g g' -> cell a c (comp a b c f g) (comp a b c f g') :=
  match a, b, c with
  | false, false, true => fun _ _ _ p => p | false, true, true => fun _ _ _ _ x => x
  | false, false, false => fun _ _ _ _ => tt | true, true, true => fun _ _ _ _ => tt | true, true, false => fun _ _ _ _ => tt
  | true, false, _ => fun f _ _ _ => match f with end | false, true, false => fun _ g _ _ => match g with end end.
Definition cell_wr a b c : forall (f f' : hom a b), cell a b f f' -> forall g : hom b c, cell a c (comp a b c f g) (comp a b c f' g) :=
  match a, b, c with
  | false, false, true => fun _ _ _ _ x => x | false, true, true => fun _ _ p _ => p
  | false, false, false => fun _ _ _ _ => tt | true, true, true => fun _ _ _ _ => tt | true, true, false => fun _ _ _ _ => tt
  | true, false, _ => fun f _ _ _ => match f with end | false, true, false => fun _ _ _ g => match g with end end.
Ltac cases := cbn in *; repeat match goal with
  | x : unit |- _ => destruct x | x : Empty_set |- _ => destruct x | f : bool |- _ => destruct f; cbn in * end.
(* It is strict: the coherences are identities, or cells of an empty type *)
Definition two_objects : bicat.
Proof.
  refine {| Ob := bool; H := hom; C := cell; one := idm; m := comp; i := cell_id; v := cell_v; wl := cell_wl; wr := cell_wr;
    ass := fun a b c d => match a, b, c, d with
      | false, false, false, true => fun _ _ _ x => x | false, false, true, true => fun _ _ _ x => x | false, true, true, true => fun _ _ _ x => x
      | false, false, false, false => fun _ _ _ => tt | true, true, true, true => fun _ _ _ => tt
      | true, false, _, _ => fun f _ _ => match f with end | _, true, false, _ => fun _ g _ => match g with end | _, _, true, false => fun _ _ h => match h with end end;
    ass' := fun a b c d => match a, b, c, d with
      | false, false, false, true => fun _ _ _ x => x | false, false, true, true => fun _ _ _ x => x | false, true, true, true => fun _ _ _ x => x
      | false, false, false, false => fun _ _ _ => tt | true, true, true, true => fun _ _ _ => tt
      | true, false, _, _ => fun f _ _ => match f with end | _, true, false, _ => fun _ g _ => match g with end | _, _, true, false => fun _ _ h => match h with end end;
    lu := fun a b => match a, b with false, true => fun _ x => x | true, false => fun _ => tt | true, true => fun _ => tt | false, false => fun _ => tt end;
    lu' := fun a b => match a, b with false, true => fun _ x => x | true, false => fun _ => tt | true, true => fun _ => tt | false, false => fun _ => tt end;
    ru := fun a b => match a, b with false, true => fun _ x => x | true, false => fun _ => tt | true, true => fun _ => tt | false, false => fun _ => tt end;
    ru' := fun a b => match a, b with false, true => fun _ x => x | true, false => fun _ => tt | true, true => fun _ => tt | false, false => fun _ => tt end |}.
  all: intros; cases; reflexivity.
Defined.

(* 6. A functor G on types with natural maps 1 → G → 1 composing to 1 gives a unit *)
Record retract := {
  G : Set -> Set; G_map : forall A B : Set, (A -> B) -> G A -> G B;
  gamma : forall A : Set, A -> G A; sigma : forall A : Set, G A -> A;
  G_one : forall A, G_map A A (fun x => x) = fun x => x;
  G_comp : forall (A B D : Set) (p : A -> B) (q : B -> D), G_map A D (fun x => q (p x)) = fun x => G_map B D q (G_map A B p x);
  gamma_nat : forall (A B : Set) (p : A -> B), (fun x => G_map A B p (gamma A x)) = fun x => gamma B (p x);
  sigma_nat : forall (A B : Set) (p : A -> B), (fun x => sigma B (G_map A B p x)) = fun x => p (sigma A x);
  split : forall A, (fun x => sigma A (gamma A x)) = fun x => x }.
Section Unit.
Context (g : retract).
Definition side0 (a b : bool) : hom a b -> hom a b := match a, b with false, true => G g | true, false => fun f => f | _, _ => fun f => f end.
Definition side1 (a b : bool) : forall f : hom a b, cell a b (comp a b b f (idm b)) (comp a b b (side0 a b f) (idm b)) :=
  match a, b with false, true => gamma g | true, false => fun _ => tt | true, true => fun _ => tt | false, false => fun _ => tt end.
Definition side_n (a b a' b' : bool) : forall (f : hom a b) (f' : hom a' b') (h : hom a a') (k : hom b b'),
  cell a b' (comp a b b' f k) (comp a a' b' h f') -> cell a b' (comp a b b' (side0 a b f) k) (comp a a' b' h (side0 a' b' f')) :=
  match a, b, a', b' with
  | false, true, false, true => fun f f' _ _ p => G_map g f f' p
  | false, false, false, true => fun _ f' _ h p x => gamma g f' (p x)
  | false, true, true, true => fun f _ h _ p x => p (sigma g f x)
  | false, false, true, true => fun _ _ _ _ p => p
  | false, false, false, false => fun _ _ _ _ _ => tt | true, true, true, true => fun _ _ _ _ _ => tt
  | true, false, _, _ => fun f _ _ _ _ => match f with end | _, _, true, false => fun _ f' _ _ _ => match f' with end
  | _, true, _, false => fun _ _ _ k _ => match k with end | true, _, false, _ => fun _ _ h _ _ => match h with end end.
Local Notation X := two_objects.
Definition unit_from : unit_over X.
Proof.
  refine (@Build_unit_over X (fun s => side0 (src s) (tgt s) (map s)) (fun s => side1 (src s) (tgt s) (map s))
    (fun s t w => side_n (src s) (tgt s) (src t) (tgt t) (map s) (map t) (w0 w) (w1 w) (fill w)) _ _ _ _).
  - intros [a b f] [a' b' f'] [h k p]. destruct a, b, a', b'; cbn in *; cases; try reflexivity.
    + exact (f_equal (fun q x => p (q x)) (split g f)).
    + exact (gamma_nat g f f' p).
  - intros [a b f]. destruct a, b; cbn in *; cases; try reflexivity. exact (G_one g f).
  - intros [a b f] [a' b' f'] [a'' b'' f''] [h k p] [h' k' p']. destruct a, b, a', b', a'', b''; cbn in *; cases; try reflexivity.
    + exact (f_equal (fun q x => p' (q x)) (eq_sym (sigma_nat g f f' p))).
    + exact (G_comp g f f' f'' p p').
    + exact (f_equal (fun q x => p' (q (p x))) (eq_sym (split g f'))).
    + exact (f_equal (fun q x => q (p x)) (eq_sym (gamma_nat g f' f'' p'))).
  - intros [a b f] [a' b' f'] [h k p] [h' k' p'] [q r e]. destruct a, b, a', b'; cbn in *; cases; try reflexivity; try congruence.
    + exact (f_equal (fun q' x => q' (sigma g f x)) e).
    + exact (f_equal (G_map g f f') e).
    + exact (f_equal (fun q' x => gamma g f' (q' x)) e).
Defined.
Theorem unit_from_at_eta : unit_at_eta unit_from.
Proof.
  unshelve refine (@Build_unit_at_eta X unit_from (fun b => match b with true => tt | false => tt end) _ _ _).
  - intros []; exists tt; split; reflexivity.
  - intros []; reflexivity.
  - intros [] [] h; cbn in *; cases; reflexivity.
Defined.
End Unit.

(* The canonical unit is G = 1 *)
Definition trivial_retract : retract.
Proof. refine {| G := fun A => A; G_map := fun _ _ p => p; gamma := fun _ x => x; sigma := fun _ x => x |}; reflexivity. Defined.
Definition unit_canonical := unit_from trivial_retract.
(* G A = A × {0, 1} *)
Record tagged (A : Set) : Set := tag { val : A; bit : bool }.
Definition tagged_retract : retract.
Proof.
  refine {| G := tagged; G_map := fun A B p x => tag B (p (val A x)) (bit A x); gamma := fun A x => tag A x false; sigma := val |}; reflexivity.
Defined.
(* So the entries (α, o, u, v, Inv(η ◃ u), Inv(u ▹ α)) have two elements that are not joined *)
Theorem joined_gives_inverse g : joined (unit_from g) unit_canonical -> forall A (y : G g A), { x | gamma g A x = y }.
Proof.
  intros [j iso f _] A y. set (s := @Build_arrow two_objects false true A). exists (j s y).
  destruct (iso s) as [back [there _]]. pose proof (f s) as e. cbn in *.
  pose proof (f_equal (fun q => q (gamma g A (j s y))) there) as one. pose proof (f_equal (fun q => q y) there) as two. cbn in one, two.
  pose proof (f_equal (fun q => q (j s y)) e) as three. cbn in three. rewrite three in one. congruence.
Qed.
Theorem old_form_not_a_property : unit_at_eta (unit_from tagged_retract) * unit_at_eta unit_canonical * (joined (unit_from tagged_retract) unit_canonical -> False).
Proof.
  repeat split; try apply unit_from_at_eta. intros h. destruct (joined_gives_inverse _ h unit (tag unit tt true)) as [x e]. discriminate (f_equal (bit unit) e).
Qed.
(* An invertible comma component excludes it *)
Theorem comma_component_refuses : (forall s, is_iso (u1 (unit_from tagged_retract) s)) -> False.
Proof.
  intros h. destruct (h (@Build_arrow two_objects false true unit)) as [back [_ e]]. cbn in *.
  pose proof (f_equal (fun q => bit unit (q (tag unit tt true))) e) as f. discriminate f.
Qed.

(* 7. The new form at p = 1_X, for every bicategory X: α = cod, and the lift is the
   cell uni of the lax comma. At f it is f, and at a square its filler. The points of L are (t, e, x : tgt t → e),
   those of Q are (t, e, a : src t → e, k : tgt t → e, r : a ≡ t ; k), and P x = (t ; x, x, 1).
   An arrow of L or of Q lies over a square w of t and an arrow q of e. *)
Section Identity.
Context {X : bicat}.
Definition L_arrow {s t : arrow X} {e e' : Ob X} (w : square s t) (q : H e e') (x : H (tgt s) e) (x' : H (tgt t) e') := C (m x q) (m (w1 w) x').
Record Q_point (t : arrow X) (e : Ob X) := { q_a : H (src t) e; q_k : H (tgt t) e; q_r : C q_a (m (map t) q_k); q_iso : is_iso q_r }.
Arguments q_a {t e}. Arguments q_k {t e}. Arguments q_r {t e}.
(* k first, then the lift: the composite of t ; k ; q → t ; w1 ; k′ → w0 ; t′ ; k′ *)
Definition along {s t : arrow X} {e e' : Ob X} (w : square s t) (q : H e e') (k : H (tgt s) e) (k' : H (tgt t) e') (tk : C (m k q) (m (w1 w) k')) :
  C (m (m (map s) k) q) (m (w0 w) (m (map t) k')) :=
  v (ass (map s) k q) (v (wl (map s) tk) (v (ass' (map s) (w1 w) k') (v (wr (fill w) k') (ass (w0 w) (map t) k')))).
Record Q_arrow {s t : arrow X} {e e' : Ob X} (w : square s t) (q : H e e') (x : Q_point s e) (x' : Q_point t e') := {
  on_a : C (m (q_a x) q) (m (w0 w) (q_a x')); on_k : C (m (q_k x) q) (m (w1 w) (q_k x'));
  on_r : v on_a (wl (w0 w) (q_r x')) = v (wr (q_r x) q) (along w q (q_k x) (q_k x') on_k) }.
Arguments on_a {s t e e' w q x x'}. Arguments on_k {s t e e' w q x x'}.
Lemma iso_id {a b : Ob X} (f : H a b) : is_iso (i f). Proof. exists (i f). split; apply v_il. Qed.
Definition P_point {t : arrow X} {e : Ob X} (x : H (tgt t) e) : Q_point t e := {| q_a := m (map t) x; q_k := x; q_r := i _; q_iso := iso_id _ |}.
Definition P_arrow {s t : arrow X} {e e' : Ob X} (w : square s t) (q : H e e') (x : H (tgt s) e) (x' : H (tgt t) e') (z : L_arrow w q x x') : Q_arrow w q (P_point x) (P_point x').
Proof. refine (Build_Q_arrow s t e e' w q (P_point x) (P_point x') (along w q x x' z) z _). cbn. now rewrite wl_i, wr_i, v_il, v_ir. Defined.
(* Every point of Q is P of its k, by an invertible arrow over the identities of (t, e) *)
Theorem P_onto_points t e (y : Q_point t e) : { r : C (q_a y) (q_a (P_point (q_k y))) & (is_iso r * (v r (q_r (P_point (q_k y))) = v (q_r y) (wl (map t) (i (q_k y)))))%type }.
Proof. exists (q_r y). split; [apply q_iso|]. cbn. now rewrite wl_i, !v_ir. Qed.
(* Over each (w, q), P is a bijection from the arrows x → x' to the arrows P x → P x' *)
Theorem P_onto_arrows s t e e' (w : square s t) (q : H e e') x x' (y : Q_arrow w q (P_point x) (P_point x')) :
  { z : L_arrow w q x x' & (on_a (P_arrow w q x x' z) = on_a y) * (on_k (P_arrow w q x x' z) = on_k y) * (forall z', on_k (P_arrow w q x x' z') = on_k y -> z' = z) }%type.
Proof.
  exists (on_k y). repeat split; [|auto]. cbn. pose proof (on_r _ _ _ _ y) as e0. cbn in e0. rewrite wl_i, wr_i, v_il, v_ir in e0. now symmetry.
Qed.
(* … and on the cells over (d, ε), for a cell of squares d and ε : q → q′: the condition in L is the one in Q *)
Definition L_cell {s t : arrow X} {e e' : Ob X} {w w' : square s t} {q q' : H e e'} (d : square_cell w w') (eps : C q q') x x' (z : L_arrow w q x x') (z' : L_arrow w' q' x x') :=
  v z (wr (t1 d) x') = v (wl x eps) z'.
Definition Q_cell {s t : arrow X} {e e' : Ob X} {w w' : square s t} {q q' : H e e'} (d : square_cell w w') (eps : C q q') x x' (z : Q_arrow w q x x') (z' : Q_arrow w' q' x x') :=
  (v (on_a z) (wr (t0 d) (q_a x')) = v (wl (q_a x) eps) (on_a z') /\ v (on_k z) (wr (t1 d) (q_k x')) = v (wl (q_k x) eps) (on_k z')).
Lemma ass_l' {a b c d : Ob X} (f f' : H a b) (g : H b c) (h : H c d) (x : C f f') : v (ass f g h) (wr x (m g h)) = v (wr (wr x g) h) (ass f' g h).
Proof. symmetry. apply ass_l. Qed.
Lemma ass_m' {a b c d : Ob X} (f : H a b) (g g' : H b c) (h : H c d) (x : C g g') : v (ass' f g h) (wr (wl f x) h) = v (wl f (wr x h)) (ass' f g' h).
Proof.
  rewrite <- (v_ir _ _ _ _ _ (v (ass' f g h) _)), <- (ass_inv _ _ _ _ _ f g' h), <- v_ass, (v_ass _ _ _ _ _ _ _ (ass' f g h)), ass_m, <- (v_ass _ _ _ _ _ _ _ (ass' f g h)), inv_ass, v_il. reflexivity.
Qed.
Theorem P_onto_cells s t e e' (w w' : square s t) (q q' : H e e') (d : square_cell w w') (eps : C q q') x x' (z : L_arrow w q x x') (z' : L_arrow w' q' x x') :
  L_cell d eps x x' z z' <-> Q_cell d eps (P_point x) (P_point x') (P_arrow w q x x' z) (P_arrow w' q' x x' z').
Proof.
  split; [|now intros [_ h]]. intros h. split; [|exact h]. unfold L_cell in h. cbn. unfold along.
  rewrite !v_ass, ass_l', <- (v_ass _ _ _ _ _ _ _ (wr (fill w) x')), <- wr_v, (fits d), wr_v, !v_ass, <- (v_ass _ _ _ _ _ _ _ (ass' (map s) (w1 w) x')), ass_m', !v_ass.
  rewrite <- (v_ass _ _ _ _ _ _ _ (wl (map s) z)), <- wl_v, h, wl_v, !v_ass, <- (v_ass _ _ _ _ _ _ _ (ass (map s) x q)), <- ass_r, !v_ass. reflexivity.
Qed.
End Identity.

(* 8. The endo-cell over ⊤: E has one object, the arrows 1 and x with x ; x = x, and
   the cells id, z : x → x with z ; z = z. α = 1 and the lift has component 1 and
   naturality cell z at x. Over X = ⊤ the k and r of Q are trivial, and P composes with the lift. *)
Definition one_x_cell (f g : bool) : Type := match f, g with true, true => bool | false, false => unit | _, _ => Empty_set end.
Definition ox_id (f : bool) : one_x_cell f f := match f with true => true | false => tt end.
Definition ox_v (f g h : bool) : one_x_cell f g -> one_x_cell g h -> one_x_cell f h :=
  match f, g, h with true, true, true => andb | false, false, false => fun _ _ => tt
  | true, false, _ => fun p _ => match p with end | false, true, _ => fun p _ => match p with end
  | _, true, false => fun _ q => match q with end | _, false, true => fun _ q => match q with end end.
Definition ox_wl (f g g' : bool) : one_x_cell g g' -> one_x_cell (f || g) (f || g') :=
  match f, g, g' with false, _, _ => fun p => p | true, true, true => fun p => p | true, false, false => fun _ => true
  | true, true, false => fun p => match p with end | true, false, true => fun p => match p with end end.
Definition ox_wr (f f' : bool) (p : one_x_cell f f') (g : bool) : one_x_cell (f || g) (f' || g) :=
  match f, f', g return one_x_cell f f' -> one_x_cell (f || g) (f' || g) with
  | true, true, _ => fun p => p | false, false, _ => fun _ => ox_id _
  | true, false, _ => fun p => match p with end | false, true, _ => fun p => match p with end end p.
Ltac ox := intros; repeat match goal with | x : unit |- _ => destruct x | f : bool |- _ => destruct f | x : Empty_set |- _ => destruct x | x : one_x_cell _ _ |- _ => progress cbn in x end; try reflexivity.
Definition one_x : bicat.
Proof.
  refine {| Ob := unit; H := fun _ _ => bool; C := fun _ _ => one_x_cell; one := fun _ => false; m := fun _ _ _ => orb; i := fun _ _ => ox_id; v := fun _ _ => ox_v;
    wl := fun _ _ _ => ox_wl; wr := fun _ _ _ => ox_wr;
    ass := fun _ _ _ _ f g h => match f, g, h with true, _, _ => true | false, true, _ => true | false, false, true => true | false, false, false => tt end;
    ass' := fun _ _ _ _ f g h => match f, g, h with true, _, _ => true | false, true, _ => true | false, false, true => true | false, false, false => tt end;
    lu := fun _ _ => ox_id; lu' := fun _ _ => ox_id; ru := fun _ _ f => match f with true => true | false => tt end; ru' := fun _ _ f => match f with true => true | false => tt end |}.
  all: ox.
Defined.
(* A lax transformation from 1 to 1, the lift over ⊤ *)
Record lift_over_point (E : bicat) := {
  l0 : forall e : Ob E, H e e;
  ln : forall (e e' : Ob E) (w : H e e'), C (m (l0 e) w) (m w (l0 e'));
  ln_one : forall e, ln e e (one e) = v (ru (l0 e)) (lu' (l0 e));
  ln_comp : forall d e f (w : H d e) (w' : H e f), ln d f (m w w') = v (ass' (l0 d) w w') (v (wr (ln d e w) w') (v (ass w (l0 e) w') (v (wl w (ln e f w')) (ass' w w' (l0 f)))));
  ln_nat : forall e e' (w w' : H e e') (x : C w w'), v (wl (l0 e) x) (ln e e' w') = v (ln e e' w) (wr x (l0 e')) }.
(* P on the arrows of L over (w, q) *)
Definition after {E : bicat} (l : lift_over_point E) {s t e e' : Ob E} (w : H s t) (q : H e e') (x : H s e) (x' : H t e') (z : C (m x q) (m w x')) : C (m (m (l0 E l s) x) q) (m w (m (l0 E l t) x')) :=
  v (ass _ x q) (v (wl _ z) (v (ass' _ w x') (v (wr (ln E l s t w) x') (ass w _ x')))).
Definition onto_arrows {E : bicat} (l : lift_over_point E) (s t : Ob E) (w : H s t) := forall e e' (q : H e e') x x' y, { z | after l w q x x' z = y }.
Definition endo_lift : lift_over_point one_x.
Proof.
  refine (Build_lift_over_point one_x (fun _ => false) (fun _ _ w => match w with true => false | false => tt end) _ _ _); cbn; ox.
Defined.
(* Over the identity arrow P is onto (the reading at single points), and at the arrow x it is not onto *)
Theorem endo_lift_at_points : onto_arrows endo_lift tt tt (one (b := one_x) tt).
Proof. intros [] [] q a b y. exists y. destruct q, a, b; cbn in *; try destruct y; reflexivity. Qed.
Theorem endo_lift_refused : onto_arrows endo_lift tt tt true -> False.
Proof. intros h. destruct (h tt tt true false false true) as [z e]. destruct z; discriminate e. Qed.
Print Assumptions old_form_not_a_property.
Print Assumptions comma_component_refuses.
Print Assumptions P_onto_arrows.
Print Assumptions P_onto_cells.
Print Assumptions endo_lift_refused.
