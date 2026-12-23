(** * The fibre of a telescope is the telescope of the fibres

    The hard step of Lemma T in [notes/archive/truncation-descent-derivation.md] §3
    (steps 1 and 2 there, in one theorem), and (C1) of its §1.

    Setting: types are read as groupoids. For an endomap f of A, [T f] is
    the homotopy coequaliser of 1 and f. For a family F over D with maps
    s : F d -> F (sg d) over sg : D -> D, let E be the telescope of the total
    type of F and [pr : E -> T sg] its projection.

    Theorem [fibre]: the fibre of [pr] over [inn d] is equivalent to the
    telescope of j ↦ F (sg^j d), by an explicit map.

    Axioms (all of them; [Print Assumptions fibre] at the end lists them):
    function extensionality with its computation rule; [T f] as a higher
    inductive type, with [gl] and the path rule [Tind_gl]; and descent for
    [T f] as [fam] with its path rule [fam_gl]. There is no univalence axiom
    and no recursion over nat with values in types: [it], [shift], [hd], [kd]
    and [Hp] take values in D, in given families, or in path types.

    Scope: this is synthetic, in Rocq's type theory. It is not a derivation in
    the kernel. The point rules of [T], [Tind] and [fam] hold by computation,
    by means of a private inductive type. [fam] passes its gluing [e], [ee]
    through the match although the branch ignores them: without this, two
    families with different gluings would be convertible, and [fam_gl] would
    prove [False]. The [Fail] after the module [Coeq] tests this. Not formalized here: step 3 of
    Lemma T (pullbacks, by base change), the tower as an initial model, its
    universal property, and Lemmas E and F of the note. *)


(** * Paths and equivalences *)

Inductive path {A : Type} (a : A) : A -> Type := refl : path a a.
Arguments refl {A a}.
Notation "a == b" := (path a b) (at level 70, no associativity).

Definition inv {A} {a b : A} (p : a == b) : b == a :=
  match p with refl => refl end.
Definition cat {A} {a b c : A} (p : a == b) (q : b == c) : a == c :=
  match p in (_ == b) return b == c -> a == c with refl => fun q => q end q.
Notation "p @ q" := (cat p q) (at level 20, left associativity).
Definition ap {A B} (f : A -> B) {a b : A} (p : a == b) : f a == f b :=
  match p with refl => refl end.
Definition tr {A} (P : A -> Type) {a b : A} (p : a == b) : P a -> P b :=
  match p with refl => fun x => x end.

Lemma cat1p {A} {a b : A} (p : a == b) : refl @ p == p.
Proof. exact refl. Defined.
Lemma catp1 {A} {a b : A} (p : a == b) : p @ refl == p.
Proof. destruct p; exact refl. Defined.
Lemma catVp {A} {a b : A} (p : a == b) : inv p @ p == refl.
Proof. destruct p; exact refl. Defined.
Lemma catpV {A} {a b : A} (p : a == b) : p @ inv p == refl.
Proof. destruct p; exact refl. Defined.
Lemma cat_assoc {A} {a b c d : A} (p : a == b) (q : b == c) (r : c == d) :
  p @ (q @ r) == (p @ q) @ r.
Proof. destruct p; exact refl. Defined.
Lemma ap_cat {A B} (f : A -> B) {a b c : A} (p : a == b) (q : b == c) :
  ap f (p @ q) == ap f p @ ap f q.
Proof. destruct p; exact refl. Defined.
Lemma ap_inv {A B} (f : A -> B) {a b : A} (p : a == b) :
  ap f (inv p) == inv (ap f p).
Proof. destruct p; exact refl. Defined.
Lemma ap_ap {A B C} (f : A -> B) (g : B -> C) {a b : A} (p : a == b) :
  ap g (ap f p) == ap (fun x => g (f x)) p.
Proof. destruct p; exact refl. Defined.
Lemma ap_id {A} {a b : A} (p : a == b) : ap (fun x => x) p == p.
Proof. destruct p; exact refl. Defined.
Lemma ap_nat {A B} {f g : A -> B} (h : forall x, f x == g x) {a b : A} (p : a == b) :
  ap f p @ h b == h a @ ap g p.
Proof. destruct p; simpl. exact (inv (catp1 _)). Defined.

Definition contr (A : Type) := {c : A & forall x, c == x}.
Definition isprop (A : Type) := forall x y : A, x == y.
Definition fib {A B} (f : A -> B) (b : B) := {a : A & f a == b}.
Definition iseq {A B} (f : A -> B) := forall b, contr (fib f b).

Lemma sig_path {A} {P : A -> Type} {a a' : A} {p : P a} {p' : P a'}
  (e : a == a') (h : tr P e p == p') : existT P a p == existT P a' p'.
Proof. destruct e; simpl in h; destruct h; exact refl. Defined.

Lemma contr_retract {A B} (f : A -> B) (g : B -> A) (h : forall a, g (f a) == a) :
  contr B -> contr A.
Proof.
  intros [c H]. exists (g c). intro x. exact (ap g (H (f x)) @ h x).
Defined.

Lemma contr_singl {A} (b : A) : contr {a : A & a == b}.
Proof.
  exists (existT (fun a => a == b) b refl). intros [a p]. destruct p. exact refl.
Defined.

(** A map with a two-sided inverse is an equivalence. *)
Lemma qinv_iseq {A B} (f : A -> B) (g : B -> A)
  (gf : forall a, g (f a) == a) (fg : forall b, f (g b) == b) : iseq f.
Proof.
  intro b.
  (* fib f b is a retract of the fibre of f∘g over b, which is a singleton. *)
  assert (R : contr {b' : B & f (g b') == b}).
  { apply (contr_retract
      (fun x : {b' : B & f (g b') == b} =>
         existT (fun b' => b' == b) (projT1 x) (inv (fg (projT1 x)) @ projT2 x))
      (fun x : {b' : B & b' == b} =>
         existT (fun b' => f (g b') == b) (projT1 x) (fg (projT1 x) @ projT2 x))).
    - intros [b' p]; simpl. apply (ap (existT (fun b' => f (g b') == b) b')).
      exact (cat_assoc _ _ _ @ ap (fun q => q @ p) (catpV _) @ cat1p p).
    - apply contr_singl. }
  revert R.
  apply (contr_retract
    (fun x : fib f b =>
       existT (fun b' => f (g b') == b) (f (projT1 x)) (ap f (gf (projT1 x)) @ projT2 x))
    (fun x : {b' : B & f (g b') == b} =>
       existT (fun a => f a == b) (g (projT1 x)) (projT2 x))).
  intros [a p]; simpl.
  refine (sig_path (gf a) _). destruct p; simpl.
  destruct (gf a). exact refl.
Defined.

Definition einv {A B} {f : A -> B} (e : iseq f) (b : B) : A := projT1 (projT1 (e b)).
Definition eret {A B} {f : A -> B} (e : iseq f) (b : B) : f (einv e b) == b :=
  projT2 (projT1 (e b)).
Definition esec {A B} {f : A -> B} (e : iseq f) (a : A) : einv e (f a) == a :=
  ap (@projT1 _ _) (projT2 (e (f a)) (existT _ a refl)).

Lemma iseq_comp {A B C} (f : A -> B) (g : B -> C) :
  iseq f -> iseq g -> iseq (fun a => g (f a)).
Proof.
  intros ef eg. apply (qinv_iseq _ (fun c => einv ef (einv eg c))).
  - intro a. exact (ap (einv ef) (esec eg (f a)) @ esec ef a).
  - intro c. exact (ap g (eret ef _) @ eret eg c).
Defined.

Lemma iseq_homotopic {A B} (f g : A -> B) (h : forall a, f a == g a) : iseq f -> iseq g.
Proof.
  intro ef. apply (qinv_iseq _ (einv ef)).
  - intro a. exact (ap (einv ef) (inv (h a)) @ esec ef a).
  - intro b. exact (inv (h _) @ eret ef b).
Defined.

(** Two out of three: cancel on the right. *)
Lemma iseq_cancel {A B C} (f : A -> B) (g : B -> C) :
  iseq f -> iseq (fun a => g (f a)) -> iseq g.
Proof.
  intros ef egf.
  apply (iseq_homotopic (fun b => g (f (einv ef b))) _).
  - intro b. exact (ap g (eret ef b)).
  - apply (iseq_comp (einv ef) (fun a => g (f a))); [|exact egf].
    apply (qinv_iseq _ f); [apply eret | apply esec].
Defined.
Lemma iseq_cancel_left {A B C} (f : A -> B) (g : B -> C) :
  iseq g -> iseq (fun a => g (f a)) -> iseq f.
Proof.
  intros eg egf.
  apply (iseq_homotopic (fun a => einv eg (g (f a))) _).
  - intro a. apply esec.
  - apply (iseq_comp (fun a => g (f a)) (einv eg)); [exact egf|].
    apply (qinv_iseq _ g); [apply eret | apply esec].
Defined.

(** Fibrewise equivalences and total maps *)
Lemma iseq_total {A} {P Q : A -> Type} (f : forall a, P a -> Q a) :
  (forall a, iseq (f a)) ->
  iseq (fun x : {a : A & P a} => existT Q (projT1 x) (f (projT1 x) (projT2 x))).
Proof.
  intro e.
  apply (qinv_iseq _ (fun x : {a : A & Q a} =>
     existT P (projT1 x) (einv (e (projT1 x)) (projT2 x)))).
  - intros [a p]. exact (ap (existT P a) (esec (e a) p)).
  - intros [a q]. exact (ap (existT Q a) (eret (e a) q)).
Defined.


Lemma total_iseq {A} {P Q : A -> Type} (f : forall a, P a -> Q a) :
  iseq (fun x : {a : A & P a} => existT Q (projT1 x) (f (projT1 x) (projT2 x))) ->
  forall a, iseq (f a).
Proof.
  intros e a q.
  pose (g := fun x : {a : A & P a} => existT Q (projT1 x) (f (projT1 x) (projT2 x))).
  pose (back := fun w (z : fib g w) =>
    match projT2 z in (_ == w) return fib (f (projT1 w)) (projT2 w) with
    | refl => existT (fun p => f _ p == f _ (projT2 (projT1 z))) (projT2 (projT1 z)) refl end).
  apply (contr_retract
    (fun z : fib (f a) q => existT (fun x => g x == existT Q a q)
       (existT P a (projT1 z)) (ap (existT Q a) (projT2 z)))
    (back (existT Q a q))); [|exact (e _)].
  intros [p h]. destruct h. exact refl.
Defined.

(** * Axioms

    [funext] with its computation rule, and the coequaliser T(f) = coeq(1, f)
    of an endomap as a higher inductive type. [T] is a private inductive type,
    so its point rules hold by computation and it can only be used through
    [Tind] and [fam]. [fam] is descent: a family over A with equivalences
    e_a : P (f a) -> P a glues to a family over T(f). No other axiom is used,
    and no family of types over nat is defined by recursion. *)

Axiom funext : forall {A : Type} {P : A -> Type} {f g : forall a, P a},
  (forall a, f a == g a) -> f == g.
Definition happly {A} {P : A -> Type} {f g : forall a, P a} (p : f == g) a : f a == g a :=
  match p with refl => refl end.
Axiom funext_b : forall {A : Type} {P : A -> Type} {f g : forall a, P a}
  (h : forall a, f a == g a) a, happly (funext h) a == h a.

Definition apd {A} {P : A -> Type} (f : forall a, P a) {a b : A} (p : a == b) :
  tr P p (f a) == f b := match p with refl => refl end.

Module Export Coeq.
  Private Inductive T {A : Type} (f : A -> A) : Type := inn : A -> T f.
  Axiom gl : forall {A} (f : A -> A) (a : A), inn f a == inn f (f a).
  Definition Tind {A} {f : A -> A} (P : T f -> Type) (h : forall a, P (inn f a))
    (k : forall a, tr P (gl f a) (h a) == h (f a)) (x : T f) : P x :=
    match x with inn _ a => fun _ => h a end k.
  Axiom Tind_gl : forall {A} {f : A -> A} (P : T f -> Type) h k a,
    apd (Tind P h k) (gl f a) == k a.
  Definition fam {A} {f : A -> A} (P : A -> Type) (e : forall a, P (f a) -> P a)
    (ee : forall a, iseq (e a)) (x : T f) : Type :=
    match x with inn _ a => fun _ _ => P a end e ee.
  Axiom fam_gl : forall {A} {f : A -> A} (P : A -> Type) e ee a (q : P (f a)),
    tr (@fam A f P e ee) (inv (gl f a)) q == e a q.
End Coeq.

(** Regression test: families with different gluings are not convertible. *)
Fail Definition fam_forgets {A} {f : A -> A} (P : A -> Type) e ee e' ee' :
  @fam A f P e ee == @fam A f P e' ee' := refl.

Lemma tr_const {A B : Type} {a b : A} (p : a == b) (x : B) : tr (fun _ => B) p x == x.
Proof. destruct p; exact refl. Defined.
Lemma apd_const {A B : Type} (f : A -> B) {a b : A} (p : a == b) :
  apd (P := fun _ => B) f p == tr_const p (f a) @ ap f p.
Proof. destruct p; exact refl. Defined.
Lemma cancelL {A} {a b c : A} (p : a == b) (q r : b == c) : p @ q == p @ r -> q == r.
Proof. destruct p; exact (fun x => x). Defined.
Lemma cancelR {A} {a b c : A} (p q : a == b) (r : b == c) : p @ r == q @ r -> p == q.
Proof. destruct r. intro x. exact (inv (catp1 p) @ x @ catp1 q). Defined.

Definition Trec {A B} {f : A -> A} (h : A -> B) (k : forall a, h a == h (f a)) : T f -> B :=
  Tind (fun _ => B) h (fun a => tr_const (gl f a) (h a) @ k a).
Lemma Trec_gl {A B} {f : A -> A} (h : A -> B) k a : ap (@Trec A B f h k) (gl f a) == k a.
Proof.
  refine (cancelL (tr_const (gl f a) (h a)) _ _ _).
  exact (inv (apd_const (Trec h k) (gl f a)) @ Tind_gl _ _ _ a).
Defined.

Lemma tr_path {A B} (u v : A -> B) {a b : A} (p : a == b) (h : u a == v a) (h' : u b == v b) :
  ap u p @ h' == h @ ap v p -> tr (fun x => u x == v x) p h == h'.
Proof. destruct p; simpl. intro e. exact (inv (catp1 h) @ inv e). Defined.
Definition Tpath {A B} {f : A -> A} (u v : T f -> B)
  (h : forall a, u (inn f a) == v (inn f a))
  (k : forall a, ap u (gl f a) @ h (f a) == h a @ ap v (gl f a)) x : u x == v x :=
  Tind (fun x => u x == v x) h (fun a => tr_path u v (gl f a) _ _ (k a)) x.

Lemma isprop_contr A : isprop (contr A).
Proof.
  intros [c H] [c' H'].
  assert (S : forall x y : A, isprop (x == y)).
  { intros x y.
    assert (K : forall p : x == y, p == inv (H x) @ H y).
    { intro p; destruct p. exact (inv (catVp _)). }
    intros p q. exact (K p @ inv (K q)). }
  refine (sig_path (H c') _). apply funext. intro x. apply S.
Defined.
Lemma isprop_iseq A B (f : A -> B) : isprop (iseq f).
Proof. intros x y. apply funext. intro b. apply isprop_contr. Defined.
Lemma Tprop {A} {f : A -> A} (P : T f -> Type) :
  (forall x, isprop (P x)) -> (forall a, P (inn f a)) -> forall x, P x.
Proof. intros H h. apply (Tind P h). intro a. apply H. Defined.

(** (C1): coeq(1, d e) and coeq(1, e d) agree, by the map that e induces. *)
Section C1.
Variables (A B : Type) (e : A -> B) (d : B -> A).
Definition c1 : T (fun a => d (e a)) -> T (fun b => e (d b)) :=
  Trec (fun a => inn (fun b => e (d b)) (e a)) (fun a => gl (fun b => e (d b)) (e a)).
End C1.
Arguments c1 {A B} e d _.
Lemma c1_round {A B} (e : A -> B) (d : B -> A) x : c1 d e (c1 e d x) == x.
Proof.
  revert x. refine (Tpath _ _ (fun a => inv (gl (fun a => d (e a)) a)) _). intro a.
  refine (ap (fun q => q @ _) (inv (ap_ap (c1 e d) (c1 d e) _)
     @ ap (ap (c1 d e)) (Trec_gl _ _ a) @ Trec_gl _ _ (e a)) @ _).
  refine (catpV _ @ inv (catVp _) @ ap (fun q => _ @ q) (inv (ap_id _))).
Defined.
Theorem C1 {A B} (e : A -> B) (d : B -> A) : iseq (c1 e d).
Proof. exact (qinv_iseq _ (c1 d e) (c1_round e d) (c1_round d e)). Defined.

(** * Lemma T: telescopes and fibres *)

Lemma push_square {X Y Z} (f : X -> Y) (g : Y -> Z) {a b : X} (k : a == b) {u v : Y}
  (p' : f b == v) (p : f a == u) (q : u == v) :
  ap f k @ p' == p @ q -> ap (fun x => g (f x)) k @ ap g p' == ap g p @ ap g q.
Proof. destruct k; simpl. intro e. exact (ap (ap g) e @ ap_cat _ _ _). Defined.

Section Fibre.
Variables (D : Type) (sg : D -> D) (F : D -> Type) (s : forall d, F d -> F (sg d)).

Fixpoint it (j : nat) (d : D) : D := match j with 0 => d | S j => it j (sg d) end.
Fixpoint shift (j : nat) : forall d, F (it j d) -> F (it j (sg d)) :=
  match j with 0 => s | S j => fun d => shift j (sg d) end.

Definition M d := {j : nat & F (it j d)}.
Definition mk d j (b : F (it j d)) : M d := existT (fun j => F (it j d)) j b.
Definition al d (m : M d) : M d := mk d (S (projT1 m)) (shift (projT1 m) d (projT2 m)).
Definition rm d (m : M (sg d)) : M d := mk d (S (projT1 m)) (projT2 m).
Definition dm d (m : M d) : M (sg d) := mk (sg d) (projT1 m) (shift (projT1 m) d (projT2 m)).

(** R d is the telescope of j ↦ F (sg^j d). *)
Definition R d := T (al d).
Definition ro d : R (sg d) -> R d := c1 (rm d) (dm d).
Lemma ro_eq d : iseq (ro d).
Proof. exact (C1 (rm d) (dm d)). Defined.
Lemma ro_gl d m : ap (ro d) (gl (al (sg d)) m) == gl (al d) (rm d m).
Proof. exact (Trec_gl _ _ m). Defined.

Definition Q : T sg -> Type := fam R ro ro_eq.
Lemma Q_gl d (q : R (sg d)) : tr Q (inv (gl sg d)) q == ro d q.
Proof. exact (fam_gl R ro ro_eq d q). Defined.

(** The total telescope and its projection. *)
Definition tot := {d : D & F d}.
Definition tm (x : tot) : tot := existT F (sg (projT1 x)) (s _ (projT2 x)).
Definition E := T tm.
Definition pr : E -> T sg := Trec (f := tm) (fun x : tot => inn sg (projT1 x)) (fun x : tot => gl sg (projT1 x)).
Lemma pr_gl x : ap pr (gl tm x) == gl sg (projT1 x).
Proof. exact (Trec_gl _ _ x). Defined.

Definition K (x : T sg) := {y : E & pr y == x}.
Definition mkK {x} y (p : pr y == x) : K x := existT (fun y => pr y == x) y p.
Definition po {x x'} (r : x == x') (k : K x) : K x' := mkK (projT1 k) (projT2 k @ r).

Lemma sigK {x} {y y' : E} (g : y == y') (p : pr y == x) (p' : pr y' == x) :
  p == ap pr g @ p' -> mkK y p == mkK y' p'.
Proof. destruct g; simpl. intro t. exact (ap (mkK y) t). Defined.
Lemma sigK_1 {x} {y y' : E} (g : y == y') (p : pr y == x) (p' : pr y' == x) t :
  ap (@projT1 _ _) (sigK g p p' t) == g.
Proof. destruct g; simpl in *. destruct t. exact refl. Defined.

(** ** The map from the telescope R d to the fibre over [inn d] *)
Fixpoint hd (j : nat) : forall d, F (it j d) -> K (inn sg d) :=
  match j with
  | 0 => fun d b => mkK (inn tm (existT F d b)) refl
  | S j => fun d b => po (inv (gl sg d)) (hd j (sg d) b)
  end.

Lemma t0 d (b : F d) :
  (refl : pr (inn tm (existT F d b)) == inn sg d)
  == ap pr (gl tm (existT F d b)) @ inv (gl sg d).
Proof.
  exact (inv (catpV (gl sg d)) @ ap (fun q => q @ inv (gl sg d)) (inv (pr_gl (existT F d b)))).
Defined.
Definition k0 d (b : F d) : hd 0 d b == hd 1 d (s d b) :=
  sigK (gl tm (existT F d b)) refl (inv (gl sg d)) (t0 d b).

Fixpoint kd (j : nat) : forall d (b : F (it j d)), hd j d b == hd (S j) d (shift j d b) :=
  match j with
  | 0 => k0
  | S j => fun d b => ap (po (inv (gl sg d))) (kd j (sg d) b)
  end.

Definition de d : R d -> K (inn sg d) :=
  Trec (f := al d) (fun m => hd (projT1 m) d (projT2 m)) (fun m => kd (projT1 m) d (projT2 m)).
Lemma de_gl d m : ap (de d) (gl (al d) m) == kd (projT1 m) d (projT2 m).
Proof. exact (Trec_gl _ _ m). Defined.

Lemma de_ro d : forall r : R (sg d), de d (ro d r) == po (inv (gl sg d)) (de (sg d) r).
Proof.
  refine (Tpath (f := al (sg d)) (fun r => de d (ro d r))
    (fun r => po (inv (gl sg d)) (de (sg d) r)) (fun m => refl) _). intro m.
  refine (catp1 _ @ inv (ap_ap (ro d) (de d) _) @ ap (ap (de d)) (ro_gl d m) @ de_gl d (rm d m) @ _).
  exact (inv (inv (ap_ap (de (sg d)) (po (inv (gl sg d))) _)
              @ ap (ap (po (inv (gl sg d)))) (de_gl (sg d) m))).
Defined.
Lemma de_ro_in d m : de_ro d (inn _ m) == refl.
Proof. exact refl. Defined.

(** ** Extending it to all fibres, by descent *)
Lemma po1 {x} (k : K x) : k == po refl k.
Proof. destruct k as [y p]. exact (ap (mkK y) (inv (catp1 p))). Defined.
Lemma po1_1 {x} (k : K x) : ap (@projT1 _ _) (po1 k) == refl.
Proof. destruct k as [y p]. destruct p. exact refl. Defined.

Definition coh (u : forall x, Q x -> K x) {a b} (g : a == b) :
  forall q : Q b, u a (tr Q (inv g) q) == po (inv g) (u b q) :=
  match g in (_ == b) return forall q : Q b, u a (tr Q (inv g) q) == po (inv g) (u b q)
  with refl => fun q => po1 (u a q) end.
Definition FE {a b} (g : a == b) : forall (ua : Q a -> K a) (ub : Q b -> K b)
  (e : tr (fun x => Q x -> K x) g ua == ub) (q : Q b),
  ua (tr Q (inv g) q) == po (inv g) (ub q) :=
  match g in (_ == b) return forall (ua : Q a -> K a) (ub : Q b -> K b)
    (e : tr (fun x => Q x -> K x) g ua == ub) (q : Q b),
    ua (tr Q (inv g) q) == po (inv g) (ub q)
  with refl => fun ua ub e q => happly e q @ po1 (ub q) end.
Lemma coh_FE u {a b} (g : a == b) q : coh u g q == FE g _ _ (apd u g) q.
Proof. destruct g. exact refl. Defined.
Lemma solveE {a b} (g : a == b) (ua : Q a -> K a) (ub : Q b -> K b)
  (m : forall q, ua (tr Q (inv g) q) == po (inv g) (ub q)) :
  {e : tr (fun x => Q x -> K x) g ua == ub & forall q, FE g ua ub e q == m q}.
Proof.
  destruct g; simpl in *.
  exists (funext (fun q => m q @ inv (po1 (ub q)))). intro q.
  refine (ap (fun h => h @ po1 (ub q)) (funext_b _ q) @ _).
  refine (inv (cat_assoc _ _ _) @ ap (cat (m q)) (catVp _) @ catp1 _).
Defined.

Definition mm d (q : R (sg d)) :
  de d (tr Q (inv (gl sg d)) q) == po (inv (gl sg d)) (de (sg d) q) :=
  ap (de d) (Q_gl d q) @ de_ro d q.
Definition dl : forall x, Q x -> K x :=
  Tind (fun x => Q x -> K x) de
    (fun d => projT1 (solveE (gl sg d) (de d) (de (sg d)) (mm d))).
Lemma dl_coh d q : coh dl (gl sg d) q == mm d q.
Proof.
  refine (coh_FE dl _ q @ _ @ projT2 (solveE (gl sg d) (de d) (de (sg d)) (mm d)) q).
  exact (ap (fun e => FE (gl sg d) (de d) (de (sg d)) e q) (Tind_gl _ _ _ d)).
Defined.

(** ** The inverse *)
Definition kap (en : forall y, Q (pr y)) {x} (k : K x) : Q x := tr Q (projT2 k) (en (projT1 k)).
Definition G {x} {y y' : E} (g : y == y') : forall (p : pr y == x) (p' : pr y' == x)
  (t : p == ap pr g @ p') (a : Q (pr y)) (a' : Q (pr y'))
  (e : tr (fun y => Q (pr y)) g a == a'), tr Q p a == tr Q p' a' :=
  match g in (_ == y') return forall (p : pr y == x) (p' : pr y' == x)
    (t : p == ap pr g @ p') (a : Q (pr y)) (a' : Q (pr y'))
    (e : tr (fun y => Q (pr y)) g a == a'), tr Q p a == tr Q p' a'
  with refl => fun p p' t a a' e => ap (fun p => tr Q p a) t @ ap (tr Q p') e end.
Lemma kap_G en {x} {y y' : E} (g : y == y') (p : pr y == x) (p' : pr y' == x) t :
  ap (kap en) (sigK g p p' t) == G g p p' t _ _ (apd en g).
Proof. destruct g; simpl in *. destruct t. exact refl. Defined.
Lemma solveG {x} {y y' : E} (g : y == y') (p : pr y == x) (p' : pr y' == x) t a a'
  (z : tr Q p a == tr Q p' a') :
  {e : tr (fun y => Q (pr y)) g a == a' & G g p p' t a a' e == z}.
Proof.
  destruct g; simpl in *. destruct t; simpl. destruct p; simpl in *.
  exists z. apply ap_id.
Defined.

Definition z0 d (b : F d) :
  tr Q (refl : inn sg d == inn sg d) (inn (al d) (mk d 0 b))
  == tr Q (inv (gl sg d)) (inn (al (sg d)) (mk (sg d) 0 (s d b))) :=
  gl (al d) (mk d 0 b) @ inv (Q_gl d (inn (al (sg d)) (mk (sg d) 0 (s d b)))).
Definition enP (x : tot) : Q (pr (inn tm x)) := inn (al (projT1 x)) (mk (projT1 x) 0 (projT2 x)).
Definition enS d (b : F d) :=
  solveG (gl tm (existT F d b)) refl (inv (gl sg d)) (t0 d b)
    (enP (existT F d b)) (enP (tm (existT F d b))) (z0 d b).
Definition enK (x : tot) : tr (fun y => Q (pr y)) (gl tm x) (enP x) == enP (tm x) :=
  match x with existT _ d b => projT1 (enS d b) end.
Definition en : forall y, Q (pr y) := Tind (fun y => Q (pr y)) enP enK.
Lemma kap_k0 d b : ap (kap en) (k0 d b) == z0 d b.
Proof.
  refine (kap_G en _ _ _ _ @ _ @ projT2 (enS d b)).
  exact (ap (G _ _ _ _ _ _) (Tind_gl (f := tm) (fun y => Q (pr y)) enP enK (existT F d b))).
Defined.

Lemma nu {x x'} (r : x == x') (k : K x) : kap en (po r k) == tr Q r (kap en k).
Proof. destruct k as [y p]. destruct p. exact refl. Defined.
Definition N d (k : K (inn sg (sg d))) : kap en (po (inv (gl sg d)) k) == ro d (kap en k) :=
  nu (inv (gl sg d)) k @ Q_gl d (kap en k).

Fixpoint Hp (j : nat) : forall d (b : F (it j d)), kap en (hd j d b) == inn (al d) (mk d j b) :=
  match j with
  | 0 => fun d b => refl
  | S j => fun d b => N d (hd j (sg d) b) @ ap (ro d) (Hp j (sg d) b)
  end.
Lemma Hsq (j : nat) : forall d b,
  ap (kap en) (kd j d b) @ Hp (S j) d (shift j d b) == Hp j d b @ gl (al d) (mk d j b).
Proof.
  induction j as [|j IH]; intros d b.
  - refine (ap (fun q => q @ _) (kap_k0 d b) @ _). unfold z0.
    refine (inv (cat_assoc _ _ _) @ ap (cat _) _ @ catp1 _).
    refine (ap (cat _) (catp1 _) @ catVp _).
  - simpl kd. simpl Hp.
    refine (ap (fun q => q @ _) (ap_ap (po (inv (gl sg d))) (kap en) (kd j (sg d) b)) @ _).
    refine (cat_assoc _ _ _ @ ap (fun q => q @ _) (ap_nat (N d) (kd j (sg d) b)) @ _).
    refine (inv (cat_assoc _ _ _) @ _ @ cat_assoc _ _ _). apply (ap (cat _)).
    refine (push_square (fun k : K (inn sg (sg d)) => (kap en k : R (sg d))) (ro d)
              (kd j (sg d) b) _ _ _ (IH (sg d) b) @ ap (cat _) _).
    exact (ro_gl d (mk (sg d) j b)).
Defined.
Lemma H d : forall r : R d, kap en (de d r) == r.
Proof.
  refine (Tpath (f := al d) (fun r => kap en (de d r)) (fun r => r)
    (fun m : M d => match m with existT _ j b => Hp j d b end) _). intros [j b].
  refine (ap (fun q => q @ _) (inv (ap_ap (de d) (kap en) _) @ ap (ap (kap en)) (de_gl d (mk d j b))) @ _).
  exact (Hsq j d b @ ap (cat _) (inv (ap_id _))).
Defined.

(** ** [y |-> (pr y, en y)] has a left inverse *)
Definition dl1 x (q : Q x) : E := projT1 (dl x q).
Definition lam {b x} (p : b == x) : forall q : Q b, dl1 x (tr Q p q) == dl1 b q :=
  match p with refl => fun q => refl end.
Lemma lam_coh {a b} (g : a == b) q : lam (inv g) q == ap (@projT1 _ _) (coh dl g q).
Proof. destruct g. exact (inv (po1_1 (dl a q))). Defined.

Lemma left_inv : forall y, dl1 (pr y) (en y) == y.
Proof.
  refine (Tpath (f := tm) (fun y => dl1 (pr y) (en y)) (fun y => y)
    (fun x => match x with existT _ d b => refl end) _). intros [d b].
  refine (catp1 _ @ _ @ inv (ap_id _)).
  set (u := fun y => dl1 (pr y) (en y)).
  pose (L := fun k : K (inn sg d) => lam (projT2 k) (en (projT1 k))
        : dl1 (inn sg d) (kap en k) == u (projT1 k)).
  refine (ap (ap u) (inv (sigK_1 _ _ _ (t0 d b))) @ ap_ap (@projT1 _ _) u (k0 d b) @ _).
  refine (inv (ap_nat L (k0 d b)) @ _).
  refine (ap (fun q => q @ _) (inv (ap_ap (kap en) (dl1 (inn sg d)) (k0 d b))
            @ ap (ap (dl1 (inn sg d))) (kap_k0 d b) @ ap_cat _ _ _ @ ap (cat _) (ap_inv _ _)) @ _).
  assert (X : L (mkK (inn tm (tm (existT F d b))) (inv (gl sg d)))
     == ap (dl1 (inn sg d)) (Q_gl d (inn (al (sg d)) (mk (sg d) 0 (s d b))))).
  { refine (lam_coh _ _ @ ap (ap (@projT1 _ _)) (dl_coh d _) @ _). unfold mm.
    change (ap (@projT1 _ _) (ap (de d) (Q_gl d (inn (al (sg d)) (mk (sg d) 0 (s d b)))) @ refl)
      == ap (dl1 (inn sg d)) (Q_gl d (inn (al (sg d)) (mk (sg d) 0 (s d b))))).
    refine (ap (ap (@projT1 _ _)) (catp1 _) @ _). exact (ap_ap (de d) (@projT1 _ _) _). }
  refine (ap (cat _) X @ inv (cat_assoc _ _ _) @ ap (cat _) (catVp _) @ catp1 _ @ _).
  refine (inv (ap_ap (de d) (@projT1 _ _) (gl (al d) (mk d 0 b))) @ ap (ap _) (de_gl d (mk d 0 b)) @ _).
  exact (sigK_1 _ _ _ (t0 d b)).
Defined.

(** ** The theorem *)
Definition Om (y : E) : {x : T sg & Q x} := existT Q (pr y) (en y).
Definition Dm (w : {x : T sg & Q x}) : E := dl1 (projT1 w) (projT2 w).

Lemma e_eq : forall x, iseq (fun q : Q x => kap en (dl x q)).
Proof.
  apply Tprop. { intro x. apply isprop_iseq. }
  intro d. apply (iseq_homotopic (fun q => q) _ (fun q => inv (H d q))).
  exact (qinv_iseq _ (fun q => q) (fun _ => refl) (fun _ => refl)).
Defined.

Theorem Om_eq : iseq Om.
Proof.
  assert (X : iseq (fun w => Om (Dm w))).
  { apply (iseq_homotopic (fun w : {x : T sg & Q x} =>
       existT Q (projT1 w) (kap en (dl (projT1 w) (projT2 w)))) _).
    - intros [x q]. exact (inv (sig_path (projT2 (dl x q)) refl)).
    - exact (iseq_total _ e_eq). }
  apply (qinv_iseq _ (fun w => Dm (einv X w))).
  - intro y. exact (inv (left_inv _) @ ap Dm (eret X (Om y)) @ left_inv y).
  - intro w. exact (eret X w).
Defined.

(** Every fibre of [pr], by its value. *)
Theorem kap_eq x : iseq (kap en (x := x)).
Proof.
  revert x. apply total_iseq.
  apply (iseq_cancel (fun y : E => existT K (pr y) (mkK y refl))).
  - apply (qinv_iseq _ (fun w : {x : T sg & K x} => projT1 (projT2 w))).
    + intro y. exact refl.
    + intros [x [y p]]. destruct p. exact refl.
  - exact Om_eq.
Defined.

(** The fibre of the telescope over [inn d] is the telescope of j ↦ F (sg^j d). *)
Theorem fibre d : iseq (fun k : K (inn sg d) => (kap en k : R d)).
Proof. exact (kap_eq (inn sg d)). Defined.
End Fibre.

Print Assumptions fibre.
