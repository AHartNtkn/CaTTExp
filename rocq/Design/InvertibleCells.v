(* Invertible cells as a type of their own (notes/kernel-without-marks.md).

   This file is a test of the design, not a part of the kernel. It works with
   the types of Rocq in place of the contexts of the kernel. The four pieces
   of data about invertible cells are section variables:

     Id, rf      the type  a ≡ b  of invertible cells and its identity;
     J, Jb       induction on invertible cells; its computation is a cell
                 (Jb), and nothing reduces;
     path, path_co   the one rule that makes an invertible cell from finite
                 two-sided inverse data.

   C, H, u1, cp are one level of cells: H a b are the cells a → b. Only the
   unit and associativity laws up to Id are assumed.

   Results: the coercion co : a ≡ b → H a b is derived; "t is invertible"
   (some c with co c ≡ t) is a property (Inv_prop); it holds exactly when t
   has inverse data (Inv_of_data, data_of_Inv); the coercion is an embedding
   whose lifts come with their comparison (co_lift, co_lift_co); a supplied
   inverse is joined to the derived one (supplied_inverse), and when the same
   inverse is supplied on both sides it is the coercion read backwards
   (co'_path). *)
Set Implicit Arguments.
Unset Strict Implicit.

Section Weak.
Variable Id : forall A : Type, A -> A -> Type.
Variable rf : forall (A : Type) (a : A), Id a a.
Variable J : forall (A : Type) (a : A) (P : forall b, Id a b -> Type), P a (rf a) -> forall b c, P b c.
Variable Jb : forall (A : Type) (a : A) (P : forall b, Id a b -> Type) (d : P a (rf a)), Id (J d (rf a)) d.
Notation "a == b" := (Id a b) (at level 70).

(* Groupoid laws, all by J *)
Definition sy A (a b : A) (p : a == b) : b == a := J (P := fun b _ => b == a) (rf a) p.
Definition tr A (a b c : A) (p : a == b) (q : b == c) : a == c := J (P := fun c _ => a == c) p q.
Definition ap A B (f : A -> B) (a b : A) (p : a == b) : f a == f b := J (P := fun b _ => f a == f b) (rf (f a)) p.
Definition tp A (P : A -> Type) (a b : A) (p : a == b) : P a -> P b := J (P := fun b _ => P a -> P b) (fun x => x) p.
Lemma tr_r A (a b : A) (p : a == b) : tr p (rf b) == p.
Proof. apply (Jb (P := fun c _ => a == c)). Defined.
Lemma tr_l A (a b : A) (p : a == b) : tr (rf a) p == p.
Proof. exact (J (P := fun b p => tr (rf a) p == p) (tr_r (rf a)) p). Defined.
Lemma sy_rf A (a : A) : sy (rf a) == rf a.
Proof. apply (Jb (P := fun b _ => b == a)). Defined.
Lemma ap_rf A B (f : A -> B) (a : A) : ap f (rf a) == rf (f a).
Proof. apply (Jb (P := fun b _ => f a == f b)). Defined.
Lemma tr_sy A (a b : A) (p : a == b) : tr (sy p) p == rf b.
Proof.
  refine (J (P := fun b p => tr (sy p) p == rf b) _ p).
  exact (tr (tr_r _) (sy_rf a)).
Defined.
(* p · (p⁻ · q) == q *)
Lemma tr_cancel A (a b c : A) (p : a == b) (q : a == c) : tr p (tr (sy p) q) == q.
Proof.
  refine (J (P := fun c q => tr p (tr (sy p) q) == q) _ q).
  refine (tr (ap (fun z => tr p z) (tr_r (sy p))) _).
  refine (J (P := fun b p => tr p (sy p) == rf a) _ p).
  exact (tr (ap (fun z => tr (rf a) z) (sy_rf a)) (tr_r _)).
Defined.

Definition prop (A : Type) := forall x y : A, x == y.
Definition contr (A : Type) := {x : A & forall y, x == y}.
Definition retract (A B : Type) := {f : A -> B & {g : B -> A & forall a, g (f a) == a}}.
Lemma contr_prop A : contr A -> prop A.
Proof. intros [x h] y z. exact (tr (sy (h y)) (h z)). Defined.
Lemma retract_contr A B : retract A B -> contr B -> contr A.
Proof. intros [f [g e]] [x h]. exists (g x). intros a. exact (tr (ap g (h (f a))) (e a)). Defined.
Lemma retract_prop A B : retract A B -> prop B -> prop A.
Proof. intros [f [g e]] h x y. exact (tr (sy (e x)) (tr (ap g (h (f x) (f y))) (e y))). Defined.
(* cells between two points of a property are a property *)
Lemma prop_cells A (x y : A) : prop A -> prop (x == y).
Proof.
  intros h.
  assert (k : forall z (p : x == z), tr (sy (h x x)) (h x z) == p).
  { intros z p. exact (J (P := fun z p => tr (sy (h x x)) (h x z) == p) (tr_sy (h x x)) p). }
  intros p q. exact (tr (sy (k y p)) (k y q)).
Defined.
Lemma single A (a : A) : contr {b : A & a == b}.
Proof.
  exists (existT (fun b => a == b) a (rf a)). intros [b p].
  exact (J (P := fun b p => existT (fun b => a == b) a (rf a) == existT (fun b => a == b) b p) (rf _) p).
Defined.
Lemma prop_prod A B : prop A -> prop B -> prop (A * B).
Proof.
  intros h k [a b] [a' b'].
  exact (tr (ap (fun x => (x, b)) (h a a')) (ap (fun y => (a', y)) (k b b'))).
Defined.
Lemma sig_ap A (P : A -> Type) (a : A) (x y : P a) : x == y -> existT P a x == existT P a y.
Proof. exact (fun p => ap (existT P a) p). Defined.
(* if f x == x for all x, then the points x with f x == y are one *)
Lemma near_single A (f : A -> A) (e : forall x, x == f x) (y : A) : prop {x : A & f x == y}.
Proof.
  apply retract_prop with (B := {x : A & y == x}); [|exact (contr_prop (single y))].
  exists (fun z => existT (fun x => y == x) (projT1 z) (sy (tr (e (projT1 z)) (projT2 z)))).
  exists (fun z => existT (fun x => f x == y) (projT1 z) (tr (sy (e (projT1 z))) (sy (projT2 z)))).
  intros [x l]; cbn. apply sig_ap.
  assert (ss : forall (p : x == y), sy (sy p) == p).
  { intros p. refine (J (P := fun y p => sy (sy p) == p) _ p).
    exact (tr (ap (fun z => sy z) (sy_rf x)) (sy_rf x)). }
  refine (tr (ap (fun z => tr (sy (e x)) z) (ss _)) _).
  (* e⁻ · (e · l) == l *)
  refine (J (P := fun y l => tr (sy (e x)) (tr (e x) l) == l) _ l).
  exact (tr (ap (fun z => tr (sy (e x)) z) (tr_r (e x))) (tr_sy (e x))).
Defined.

(* One level of cells *)
Variable C : Type.
Variable H : C -> C -> Type.
Variable u1 : forall a, H a a.
Variable cp : forall a b c, H a b -> H b c -> H a c.
Variable ul : forall a b (t : H a b), t == cp (u1 a) t.
Variable ur : forall a b (t : H a b), t == cp t (u1 b).
Variable as_ : forall a b c d (s : H a b) (t : H b c) (w : H c d), cp (cp s t) w == cp s (cp t w).

(* The coercion a ≡ b → (a → b) *)
Definition co a b (c : a == b) : H a b := J (P := fun b _ => H a b) (u1 a) c.
Lemma co_rf a : co (rf a) == u1 a.
Proof. apply (Jb (P := fun b _ => H a b)). Defined.

(* Finite inverse data: s ; t ≡ 1 and t ; s′ ≡ 1 *)
Definition data a b (t : H a b) : Type :=
  ({s : H b a & cp s t == u1 b} * {s' : H b a & cp t s' == u1 a})%type.
Definition data1 a : data (u1 a) :=
  (existT (fun s => cp s (u1 a) == u1 a) (u1 a) (sy (ur (u1 a))),
   existT (fun s => cp (u1 a) s == u1 a) (u1 a) (sy (ul (u1 a)))).

(* Every invertible cell has inverse data: (DES), (DES-inv), (COH-inv) at
   units need no rule *)
Lemma co_data a b (c : a == b) : data (co c).
Proof. refine (J (P := fun b c => data (co c)) _ c). exact (tp (P := @data a a) (sy (co_rf a)) (data1 a)). Defined.

(* The rule *)
Variable path : forall a b (t : H a b), data t -> a == b.
Variable path_co : forall a b (t : H a b) (D : data t), co (path D) == t.

(* t is invertible *)
Definition Inv a b (t : H a b) : Type := {c : a == b & co c == t}.
Definition Inv_of_data a b (t : H a b) (D : data t) : Inv t :=
  existT (fun c => co c == t) (path D) (path_co D).
Definition data_of_Inv a b (t : H a b) (i : Inv t) : data t :=
  tp (P := @data a b) (projT2 i) (co_data (projT1 i)).

(* The inverse data of one cell are a property *)
Lemma data1_prop a : prop (data (u1 a)).
Proof.
  apply prop_prod.
  - exact (@near_single _ (fun s => cp s (u1 a)) (fun s => ur s) (u1 a)).
  - exact (@near_single _ (fun s => cp (u1 a) s) (fun s => ul s) (u1 a)).
Defined.
Lemma prop_tp A (P : A -> Type) (a b : A) (p : a == b) : prop (P a) -> prop (P b).
Proof. intros h. exact (J (P := fun b _ => prop (P b)) h p). Defined.
Lemma data_co_prop a b (c : a == b) : prop (data (co c)).
Proof. exact (J (P := fun b c => prop (data (co c))) (prop_tp (sy (co_rf a)) (@data1_prop a)) c). Defined.
Arguments data_co_prop {a b} c x y : rename.
Theorem data_prop a b (t : H a b) : prop (data t).
Proof. intros D. exact (@prop_tp _ (@data a b) _ _ (path_co D) (data_co_prop (path D)) D). Defined.

(* The cells out of a with inverse data are contractible to 1_a *)
Definition Out a : Type := {b : C & {t : H a b & data t}}.
Definition out a b (t : H a b) (D : data t) : Out a :=
  existT (fun b => {t : H a b & data t}) b (existT (fun t => data t) t D).
Lemma out_data a b (t : H a b) (D D' : data t) : out D == out D'.
Proof. exact (ap (fun D => out D) (data_prop D D')). Defined.
Lemma out_tm a b (t t' : H a b) (p : t == t') (D : data t) (D' : data t') : out D == out D'.
Proof.
  refine (J (P := fun t' _ => forall D' : data t', out D == out D') _ p D').
  intros E. apply out_data.
Defined.
Lemma out_co a b (c : a == b) (D : data (co c)) : out (data1 a) == out D.
Proof.
  refine (J (P := fun b c => forall D : data (co c), out (data1 a) == out D) _ c D).
  intros E. exact (out_tm (sy (co_rf a)) _ _).
Defined.
Lemma Out_contr a : contr (Out a).
Proof.
  exists (out (data1 a)). intros [b [t D]].
  exact (tr (out_co (co_data (path D))) (out_tm (path_co D) _ _)).
Defined.

(* Being invertible is a property *)
Definition Inv1 a : Inv (u1 a) := existT (fun c => co c == u1 a) (rf a) (co_rf a).
Definition decode a (y : Out a) (p : out (data1 a) == y) : Inv (projT1 (projT2 y)) :=
  @J (Out a) (out (data1 a)) (fun y _ => Inv (projT1 (projT2 y))) (Inv1 a) y p.
Lemma decode_data a (D : data (u1 a)) (q : data1 a == D) :
  decode (ap (fun D => out D) q) == Inv1 a.
Proof.
  refine (J (P := fun D q => @decode a (out D) (ap (fun D => out D) q) == Inv1 a) _ q).
  refine (tr (ap (fun p => @decode a (out (data1 a)) p) (ap_rf (fun D => out D) (data1 a))) _).
  exact (@Jb (Out a) (out (data1 a)) (fun y _ => Inv (projT1 (projT2 y))) (Inv1 a)).
Defined.
Lemma decode_onto a b (t : H a b) (D : data t) (i : Inv t) :
  {p : out (data1 a) == out D & decode p == i}.
Proof.
  destruct i as [c e]. revert D.
  refine (J (P := fun t e => forall D : data t,
    {p : out (data1 a) == out D & decode p == existT (fun c => co c == t) c e}) _ e).
  clear t e.
  refine (J (P := fun b c => forall D : data (co c),
    {p : out (data1 a) == out D & decode p == existT (fun c0 => co c0 == co c) c (rf (co c))}) _ c).
  (* co (rf a) moved to 1_a along co_rf *)
  assert (k : forall t (e : co (rf a) == t) (D : data t),
    {p : out (data1 a) == out D & decode p == existT (fun c => co c == t) (rf a) e}).
  { intros t e.
    (* e is co_rf followed by some e' : 1_a == t *)
    assert (k' : forall t (e' : u1 a == t) (D : data t),
      {p : out (data1 a) == out D & decode p == existT (fun c => co c == t) (rf a) (tr (co_rf a) e')}).
    { intros t0 e'. refine (J (P := fun t e' => forall D : data t,
        {p : out (data1 a) == out D & decode p == existT (fun c => co c == t) (rf a) (tr (co_rf a) e')}) _ e').
      intros D. exists (ap (fun D => out D) (data_prop (data1 a) D)).
      refine (tr (decode_data _) _). apply sig_ap. exact (sy (tr_r _)). }
    intros D. destruct (k' t (tr (sy (co_rf a)) e) D) as [p q]. exists p.
    refine (tr q _). apply sig_ap. apply tr_cancel. }
  intros D. apply k.
Defined.
Theorem Inv_prop a b (t : H a b) : prop (Inv t).
Proof.
  intros i j. pose (D := data_of_Inv i).
  destruct (decode_onto D i) as [p hp], (decode_onto D j) as [q hq].
  refine (tr (sy hp) (tr (ap (fun p => decode p) _) hq)).
  apply prop_cells. exact (contr_prop (Out_contr a)).
Defined.

(* The coercion is an embedding: a cell between |p| and |q| lifts, and the lift
   comes with its comparison *)
Lemma fst_lift a b (t : H a b) (i j : Inv t) (z : i == j) :
  {l : projT1 i == projT1 j & tr (ap (fun c => co c) l) (projT2 j) == projT2 i}.
Proof.
  refine (J (P := fun j _ => {l : projT1 i == projT1 j & tr (ap (fun c => co c) l) (projT2 j) == projT2 i}) _ z).
  exists (rf _). exact (tr (ap (fun x => tr x (projT2 i)) (ap_rf _ _)) (tr_l _)).
Defined.
Definition co_lift_full a b (p q : a == b) (th : co p == co q) :
  {l : p == q & ap (fun c => co c) l == th}.
Proof.
  destruct (fst_lift (Inv_prop (existT (fun c => co c == co q) p th) (existT (fun c => co c == co q) q (rf (co q)))))
    as [l h]. cbn in *. exists l. exact (tr (sy (tr_r _)) h).
Defined.
Definition co_lift a b (p q : a == b) (th : co p == co q) : p == q := projT1 (co_lift_full th).
Definition co_lift_co a b (p q : a == b) (th : co p == co q) : ap (fun c => co c) (co_lift th) == th :=
  projT2 (co_lift_full th).

(* The rule at the inverse data of a unit gives the unit: no rule is needed for it *)
Corollary path_unit a : path (data1 a) == rf a.
Proof. exact (co_lift (tr (path_co _) (sy (co_rf a)))). Defined.

(* Closure rules of the mark `inv`, now derived *)
Lemma Inv_comp a b c (t : H a b) (w : H b c) : Inv t -> Inv w -> Inv (cp t w).                (* (OP-inv) *)
Proof.
  intros [p hp] [q hq]. exists (tr p q).
  refine (tr _ (tr (ap (fun x => cp x (co q)) hp) (ap (fun y => cp t y) hq))).
  refine (J (P := fun c q => co (tr p q) == cp (co p) (co q)) _ q).
  refine (tr (ap (fun x => co x) (tr_r p)) (tr (ur (co p)) (ap (fun y => cp (co p) y) (sy (co_rf b))))).
Defined.
Lemma Inv_conj a b (t t' : H a b) : t == t' -> Inv t -> Inv t'.                              (* (S-conj) *)
Proof. exact (fun p => tp (P := @Inv a b) p). Defined.
Definition inverse a b (t : H a b) (i : Inv t) : H b a := co (sy (projT1 i)).
Lemma Inv_inverse a b (t : H a b) (i : Inv t) : Inv (inverse i).                             (* (DES-inv) *)
Proof. exact (existT (fun c => co c == inverse i) (sy (projT1 i)) (rf _)). Defined.
Lemma inverse_l a b (t : H a b) (i : Inv t) : cp (inverse i) t == u1 b.                      (* λ *)
Proof.
  destruct i as [p hp]. unfold inverse; cbn.
  refine (tr (ap (fun x => cp (co (sy p)) x) (sy hp)) _).
  refine (J (P := fun b p => cp (co (sy p)) (co p) == u1 b) _ p).
  refine (tr (ap (fun x => cp (co x) (co (rf a))) (sy_rf a)) _).
  refine (tr (ap (fun x => cp x (co (rf a))) (co_rf a)) (tr (sy (ul _)) (co_rf a))).
Defined.

(* An inverse that the user supplied is joined to the derived one, by a cell
   and not by computation *)
Theorem supplied_inverse a b (t : H a b) (s s' : H b a) (l : cp s t == u1 b) (r : cp t s' == u1 a) (i : Inv t) :
  inverse i == s.
Proof.
  assert (k : forall x y : H b a, cp x t == u1 b -> cp y t == u1 b -> x == y).
  { intros x y hx hy.
    assert (z : forall x : H b a, cp x t == u1 b -> x == s').
    { intros w hw. refine (tr (ur w) (tr (ap (fun v => cp w v) (sy r)) _)).
      refine (tr (sy (as_ _ _ _)) (tr (ap (fun v => cp v s') hw) (sy (ul s')))). }
    exact (tr (z x hx) (sy (z y hy))). }
  exact (k _ _ (inverse_l i) l).
Defined.

(* (INV-fac): any operation G on cells, natural in the sense that it has a source
   and a target that agree at a unit, sends invertible cells to invertible cells *)
Theorem Inv_factor (a : C) (S T : forall b, H a b -> C)
  (G : forall b (x : H a b), H (S b x) (T b x))
  (unit_case : Inv (G a (u1 a))) b (x : H a b) (i : Inv x) : Inv (G b x).
Proof.
  destruct i as [c e]. refine (J (P := fun x _ => Inv (G b x)) _ e).
  refine (J (P := fun b c => Inv (G b (co c))) _ c).
  exact (tp (P := fun x => Inv (G a x)) (sy (co_rf a)) unit_case).
Defined.
(* A constant motive, such as ⋆ in the kernel, gives nothing new *)
Lemma const_motive (T : Type) (d : T) (A : Type) (a b : A) (c : a == b) : J (P := fun _ _ => T) d c == d.
Proof. refine (J (P := fun b c => J (P := fun _ _ => T) d c == d) _ c). apply (Jb (P := fun _ _ => T)). Defined.

(* The coercion read backwards. At a cell made from inverse data it is the
   supplied inverse. The duality of the kernel needs this. *)
Definition co' a b (c : a == b) : H b a := J (P := fun b _ => H b a) (u1 a) c.
Lemma co'_inv a b (c : a == b) : co' c == co (sy c).
Proof.
  refine (J (P := fun b c => co' c == co (sy c)) _ c).
  refine (tr (Jb (P := fun b _ => H b a) (u1 a)) _).
  exact (tr (sy (co_rf a)) (ap (fun z => co z) (sy (sy_rf a)))).
Defined.
Theorem co'_path a b (t : H a b) (s : H b a) (l : cp s t == u1 b) (r : cp t s == u1 a) :
  co' (path (existT _ s l, existT _ s r)) == s.
Proof.
  pose (D := (existT (fun s => cp s t == u1 b) s l, existT (fun s => cp t s == u1 a) s r) : data t).
  exact (tr (co'_inv (path D)) (supplied_inverse l r (Inv_of_data D))).
Defined.
End Weak.

Print Assumptions data_prop.
Print Assumptions Inv_prop.
Print Assumptions Inv_of_data.
Print Assumptions data_of_Inv.
Print Assumptions co_lift_full.
Print Assumptions Inv_comp.
Print Assumptions Inv_conj.
Print Assumptions Inv_inverse.
Print Assumptions supplied_inverse.
Print Assumptions Inv_factor.
Print Assumptions const_motive.
Print Assumptions co'_path.

(* The assumptions hold together, and they do not make every cell invertible:
   one object, the natural numbers as cells, addition as composition. The cell
   1 has no invertible cell over it. *)
From Stdlib Require Import Arith.PeanoNat.
Module Instance.
Inductive I (A : Type) (a : A) : A -> Type := r : I a a.
Definition J (A : Type) (a : A) (P : forall b, I a b -> Type) (d : P a (r a)) b (c : I a b) : P b c :=
  match c with r _ => d end.
Definition Jb (A : Type) (a : A) (P : forall b, I a b -> Type) (d : P a (r a)) : I (J d (r a)) d := r d.
Definition H (_ _ : unit) := nat.
Definition zero (a : unit) : H a a := 0.
Definition plus (a b c : unit) (x : H a b) (y : H b c) : H a c := x + y.
Lemma I_eq A (a b : A) : a = b -> I a b.
Proof. intros []. constructor. Defined.
Lemma eq_I A (a b : A) : I a b -> a = b.
Proof. now intros []. Defined.
Definition coercion := co (@J) zero.
Lemma zero_of_data a b (t : H a b) : data I zero plus t -> t = 0.
Proof. intros [[s l] _]. apply eq_I in l. now apply Nat.eq_add_0 in l. Defined.
Definition path a b (t : H a b) (_ : data I zero plus t) : I a b := match a, b with tt, tt => r tt end.
Lemma path_co a b (t : H a b) (D : data I zero plus t) : I (coercion (path D)) t.
Proof. apply I_eq. rewrite (zero_of_data D). now destruct a, b. Defined.
Definition embedding := @co_lift_full I r (@J) (@Jb) unit H zero plus
  (fun a b t => I_eq (eq_refl t)) (fun a b t => I_eq (eq_sym (Nat.add_0_r t))) path path_co.
(* embedding uses path and path_co, and supplied the associativity law. So every
   hypothesis of the section holds for this one instance. *)
Definition supplied := @supplied_inverse I r (@J) (@Jb) unit H zero plus
  (fun a b t => I_eq (eq_refl t)) (fun a b t => I_eq (eq_sym (Nat.add_0_r t)))
  (fun a b c d s t w => I_eq (eq_sym (Nat.add_assoc s t w))).
Lemma one_not_invertible : Inv (Id := I) (@J) zero (a := tt) (b := tt) 1 -> False.
Proof. intros [c e]. destruct c. now apply eq_I in e. Qed.
End Instance.
Print Assumptions Instance.embedding.
Print Assumptions Instance.supplied.
Print Assumptions Instance.one_not_invertible.
