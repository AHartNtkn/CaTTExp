(** * Scheme towers as a final coalgebra, and certificates as coalgebras

    Port of [archive/agda/src/CaTTExp/Schemes/Tower.agda] ([notes/mark-schemes.md]
    §9.5, Theorem 9.5 — its induction is on paper; ledger S35 (d), (f), S39).

    A scheme signature over a model fixes, for each scheme name [P] and
    cell [x], the tuples of clause cells ([Clauses P x]), which clause
    cells are marked and with which scheme ([Marked], [mName], [mCell]),
    and the ∀-clause instances ([Forall], [fName], [fCell]): the data of
    the polynomial functor [F] of §9.5. [P]-towers are its final
    coalgebra, a coinductive record [Tow] with primitive projections.

    Checked, for every signature:
    - (S-proj) [proj], [projEv]; (S-∀) [allF];
    - (S-intro) [intro] for a name without ∀-instances at [x], with the
      computation laws [proj_intro], [projEv_intro] (one half of Lambek);
    - certificates: a coalgebra [Cert R] of [F] on [R ⊔ Tow] gives
      [unfold : R P x → Tow P x], commuting with the structure maps by
      [reflexivity] ([unfold_proj], [unfold_projEv], [unfold_allF]);
      entailment certificates are the instance [Entail];
    - (S-sub) [subst_ev]: evidence as a function of the marked variables'
      towers, precomposed with a substitution.

    Instance ([Toy]): Inv over the endofunctions of [bool] with one
    identity higher cell. Towers give two-sided inverses ([inv_sound]),
    so the constant functions have none ([noTowCt], [noTowCf]); the
    bijections have towers ([towId], [towNot]); closure of Inv under
    composition is a certificate ([compCert], [tow_comp]), non-recursive
    in this strict model; the one corecursive certificate is [stepU].

    Holding by definition: (S-mark), a marked variable's tower is the
    hypothesis itself. The toy merges all identity higher cells into one
    cell [unit]; the Agda's unused [runit] is not ported.

    Not checked here (as in the Agda): that the kernel's syntax denotes
    such a signature; a syntax of evidence and the induction of Theorem
    9.5; §9.2 certificates as syntax; (S-coh′) as a certificate source; uniqueness of the coalgebra map. *)

From Stdlib Require Import Bool.

Record Sig := {
  Name : Type;
  Cell : Type;
  Clauses : Name -> Cell -> Type;
  Marked : forall P x, Clauses P x -> Type;
  mName : forall P x cs, Marked P x cs -> Name;
  mCell : forall P x cs, Marked P x cs -> Cell;
  Forall : Name -> Cell -> Type;
  fName : forall P x, Forall P x -> Name;
  fCell : forall P x, Forall P x -> Cell
}.

Section Generic.
Variable S : Sig.
Local Abbreviation Name := (Name S). Local Abbreviation Cell := (Cell S).
Local Abbreviation Clauses := (Clauses S). Local Abbreviation Marked := (Marked S).
Local Abbreviation mName := (mName S). Local Abbreviation mCell := (mCell S).
Local Abbreviation Forall := (Forall S). Local Abbreviation fName := (fName S).
Local Abbreviation fCell := (fCell S).

(** The polynomial functor [F] of §9.5. *)
Record F (X : Name -> Cell -> Type) (P : Name) (x : Cell) := shape {
  fcl : Clauses P x;
  fmk : forall i : Marked P x fcl, X (mName P x fcl i) (mCell P x fcl i);
  ffa : forall j : Forall P x, X (fName P x j) (fCell P x j)
}.
Arguments shape {X P x}. Arguments fcl {X P x}. Arguments fmk {X P x}.
Arguments ffa {X P x}.

(** [P]-towers: the final coalgebra. *)
#[projections(primitive)]
CoInductive Tow (P : Name) (x : Cell) := mkTow {
  proj : Clauses P x;
  projEv : forall i : Marked P x proj, Tow (mName P x proj i) (mCell P x proj i);
  allF : forall j : Forall P x, Tow (fName P x j) (fCell P x j)
}.
Arguments mkTow {P x}. Arguments proj {P x}. Arguments projEv {P x}.
Arguments allF {P x}.

(** (S-intro), only where the name has no ∀-instances. *)
Definition NoForall P x := Forall P x -> False.

Definition intro {P x} (n : NoForall P x) (cs : Clauses P x)
  (es : forall i : Marked P x cs, Tow (mName P x cs i) (mCell P x cs i)) : Tow P x :=
  mkTow cs es (fun j => False_rect _ (n j)).

Lemma proj_intro {P x} (n : NoForall P x) cs es : proj (intro n cs es) = cs.
Proof. reflexivity. Qed.

Lemma projEv_intro {P x} (n : NoForall P x) cs es i : projEv (intro n cs es) i = es i.
Proof. reflexivity. Qed.

(** Certificates: a coalgebra of [F] on [R ⊔ Tow], and its unfolding. *)
Definition Both (R : Name -> Cell -> Type) P x : Type := (R P x + Tow P x)%type.

Definition Cert (R : Name -> Cell -> Type) := forall P x, R P x -> F (Both R) P x.

Section Unfold.
Variable R : Name -> Cell -> Type.
Variable step : Cert R.

CoFixpoint unfold P x (r : R P x) : Tow P x :=
  mkTow (fcl (step P x r))
    (fun i => match fmk (step P x r) i with inl r' => unfold _ _ r' | inr t => t end)
    (fun j => match ffa (step P x r) j with inl r' => unfold _ _ r' | inr t => t end).

Definition go P x (b : Both R P x) : Tow P x :=
  match b with inl r => unfold P x r | inr t => t end.

Lemma unfold_proj P x r : proj (unfold P x r) = fcl (step P x r).
Proof. reflexivity. Qed.

Lemma unfold_projEv P x r i : projEv (unfold P x r) i = go _ _ (fmk (step P x r) i).
Proof. reflexivity. Qed.

Lemma unfold_allF P x r j : allF (unfold P x r) j = go _ _ (ffa (step P x r) j).
Proof. reflexivity. Qed.
End Unfold.

(** Entailment certificates: claimed entailments [P ⊑ Q] with recipes
    building [Q]'s clause shape from a generic [P]-tower. *)
Section Entail.
Variable E : Name -> Name -> Type.
Definition RE (Q : Name) (y : Cell) : Type := { P' : Name & (E P' Q * Tow P' y)%type }.
Variable rec : forall P Q x, E P Q -> Tow P x -> F (Both RE) Q x.

Definition stepE : Cert RE := fun Q x r => rec (projT1 r) Q x (fst (projT2 r)) (snd (projT2 r)).

Definition entail {P Q x} (e : E P Q) (t : Tow P x) : Tow Q x :=
  unfold RE stepE Q x (existT _ P (e, t)).
End Entail.

(** (S-sub): evidence over marked variables [V] is a function of their
    towers; a substitution supplies them from the target's. *)
Section Subst.
Variables (V W : Type) (nmV : V -> Name) (clV : V -> Cell)
          (nmW : W -> Name) (clW : W -> Cell).
Definition EnvV := forall v, Tow (nmV v) (clV v).
Definition EnvW := forall w, Tow (nmW w) (clW w).
Definition subst_ev {P x} (e : EnvV -> Tow P x) (σ : EnvW -> EnvV) (ρ : EnvW) : Tow P x :=
  e (σ ρ).
End Subst.

End Generic.

Arguments shape {S X P x}. Arguments fcl {S X P x}.
Arguments proj {S P x}. Arguments projEv {S P x}. Arguments allF {S P x}.
Arguments intro {S P x}.

(** ** A strict toy model: Inv over the endofunctions of [bool] *)
Module Toy.

Definition Fn := (bool * bool)%type.   (* (value at false, value at true) *)

Definition app (f : Fn) (b : bool) : bool := if b then snd f else fst f.
Definition comp (f g : Fn) : Fn := (app f (app g false), app f (app g true)).

Definition idF : Fn := (false, true).
Definition notF : Fn := (true, false).
Definition ctF : Fn := (true, true).
Definition cfF : Fn := (false, false).

Lemma assoc a b c : comp a (comp b c) = comp (comp a b) c.
Proof. destruct c as [[] []]; reflexivity. Qed.

Lemma lunit x : comp idF x = x.
Proof. destruct x as [[] []]; reflexivity. Qed.

Inductive Nm := inv.
Inductive TCell := base (f : Fn) | unit.

Definition InvCl (f : Fn) : Type :=
  { s : Fn & { s' : Fn & (comp f s = idF /\ comp s' f = idF) } }.

Definition Cl (P : Nm) (c : TCell) : Type :=
  match c with base f => InvCl f | unit => True end.

Inductive Two := lU | rU.

Definition sig : Sig := {|
  Name := Nm; Cell := TCell; Clauses := Cl;
  Marked := fun _ _ _ => Two; mName := fun _ _ _ _ => inv; mCell := fun _ _ _ _ => unit;
  Forall := fun _ _ => False; fName := fun _ _ j => match j with end;
  fCell := fun _ _ j => match j with end |}.

(** The identity higher cell carries Inv, by a one-point (corecursive)
    certificate. *)
Definition RU (P : Nm) (c : TCell) : Type := c = unit.

Definition stepU : Cert sig RU.
Proof.
  intros P c e. unfold RU in e. subst c.
  exact (shape (I : Clauses sig P unit) (fun _ => inl eq_refl) (fun j => match j with end)).
Defined.

Definition towUnit : Tow sig inv unit := unfold sig RU stepU inv unit eq_refl.

(** (S-intro) from a two-sided inverse. *)
Definition towOf f (c : InvCl f) : Tow sig inv (base f) :=
  intro (S := sig) (P := inv) (x := base f) (fun j => match j with end) c (fun _ => towUnit).

Definition towId : Tow sig inv (base idF) :=
  towOf idF (existT _ idF (existT _ idF (conj eq_refl eq_refl))).
Definition towNot : Tow sig inv (base notF) :=
  towOf notF (existT _ notF (existT _ notF (conj eq_refl eq_refl))).

(** (S-proj) is sound: a tower gives a two-sided inverse. *)
Definition inv_sound f (t : Tow sig inv (base f)) : InvCl f := proj t.

Lemma noTowCt : Tow sig inv (base ctF) -> False.
Proof.
  intro t. destruct (inv_sound ctF t) as [s [[[] []] [_ q]]]; discriminate q.
Qed.

Lemma noTowCf : Tow sig inv (base cfF) -> False.
Proof.
  intro t. destruct (inv_sound cfF t) as [s [[[] []] [_ q]]]; discriminate q.
Qed.

(** Closure under composition as a closure certificate (§9.2, recipe (c)). *)
Definition compInv f g (cf : InvCl f) (cg : InvCl g) : InvCl (comp f g).
Proof.
  destruct cf as [sf [sf' [pf qf]]], cg as [sg [sg' [pg qg]]].
  exists (comp sg sf), (comp sg' sf'). split.
  - rewrite <- assoc, (assoc g sg sf), pg, lunit. exact pf.
  - rewrite <- assoc, (assoc sf' f g), qf, lunit. exact qg.
Defined.

Definition RC (P : Nm) (c : TCell) : Type :=
  match c with
  | base h => { f : Fn & { g : Fn &
      ((comp f g = h) * (Tow sig inv (base f) * Tow sig inv (base g)))%type } }
  | unit => False
  end.

Definition compCert : Cert sig RC.
Proof.
  intros P c rc. destruct P, c as [h |]; [| destruct rc].
  destruct rc as [f [g [e [tf tg]]]]. subst h.
  exact (shape (compInv f g (proj tf) (proj tg) : Clauses sig inv (base (comp f g)))
               (fun _ => inr towUnit) (fun j => match j with end)).
Defined.

Definition tow_comp f g (tf : Tow sig inv (base f)) (tg : Tow sig inv (base g))
  : Tow sig inv (base (comp f g)) :=
  unfold sig RC compCert inv (base (comp f g)) (existT _ f (existT _ g (eq_refl, (tf, tg)))).

(** The certificate's tower has the recipe's clause cells. *)
Lemma tow_comp_proj f g tf tg :
  proj (tow_comp f g tf tg) = compInv f g (proj tf) (proj tg).
Proof. reflexivity. Qed.

(** [not ∘ not] carries Inv by the certificate, with inverse [not ∘ not]. *)
Lemma notnot : projT1 (proj (tow_comp notF notF towNot towNot)) = comp notF notF.
Proof. reflexivity. Qed.

End Toy.
