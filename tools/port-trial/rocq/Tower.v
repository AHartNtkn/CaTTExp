(* Coinductive towers: Schemes/Tower.agda, module Generic, and the coalgebra of CertSyntax.agda *)
Set Primitive Projections.
Record Sg := { Name : Type; Cell : Type; Clauses : Name -> Cell -> Type;
  Marked : forall P x, Clauses P x -> Type;
  mName : forall P x cs, Marked P x cs -> Name; mCell : forall P x cs, Marked P x cs -> Cell;
  Forall : Name -> Cell -> Type; fName : forall P x, Forall P x -> Name; fCell : forall P x, Forall P x -> Cell }.
Section G. Context (S : Sg).
Record F (X : Name S -> Cell S -> Type) P x := shape { fcl : Clauses S P x;
  fmk : forall i : Marked S P x fcl, X (mName S P x fcl i) (mCell S P x fcl i);
  ffa : forall j : Forall S P x, X (fName S P x j) (fCell S P x j) }.
CoInductive Tow P x := { proj : Clauses S P x;
  projEv : forall i : Marked S P x proj, Tow (mName S P x proj i) (mCell S P x proj i);
  allF : forall j : Forall S P x, Tow (fName S P x j) (fCell S P x j) }.
Definition NoForall P x := Forall S P x -> False.
Definition intro_ P x (n : NoForall P x) cs (es : forall i : Marked S P x cs, Tow (mName S P x cs i) (mCell S P x cs i)) : Tow P x :=
  {| proj := cs; projEv := es; allF j := match n j with end |}.
Definition Both (R : Name S -> Cell S -> Type) P x := (R P x + Tow P x)%type.
Definition Cert R := forall P x, R P x -> F (Both R) P x.
CoFixpoint unfold_ R (step : Cert R) P x (r : R P x) : Tow P x :=
  let go P x (b : Both R P x) := match b with inl r => unfold_ R step P x r | inr t => t end in
  {| proj := fcl _ _ _ (step _ _ r); projEv i := go _ _ (fmk _ _ _ (step _ _ r) i);
     allF j := go _ _ (ffa _ _ _ (step _ _ r) j) |}.
Definition go R step P x (b : Both R P x) := match b with inl r => unfold_ R step P x r | inr t => t end.
Lemma unfold_proj R step P x r : proj _ _ (unfold_ R step P x r) = fcl _ _ _ (step _ _ r). Proof. reflexivity. Qed.
Lemma unfold_projEv R step P x r i : projEv _ _ (unfold_ R step P x r) i = go R step _ _ (fmk _ _ _ (step _ _ r) i). Proof. reflexivity. Qed.
Lemma unfold_all R step P x r j : allF _ _ (unfold_ R step P x r) j = go R step _ _ (ffa _ _ _ (step _ _ r) j). Proof. reflexivity. Qed.
End G.
Print Assumptions unfold_projEv.
(* genuinely corecursive instance: a mark whose clause is itself marked *)
Definition loop : Sg := {| Name := unit; Cell := unit; Clauses _ _ := bool; Marked _ _ _ := unit;
  mName _ _ _ _ := tt; mCell _ _ _ _ := tt; Forall _ _ := Empty_set; fName _ _ j := tt; fCell _ _ _ := tt |}.
Definition alt : Tow loop tt tt := unfold_ loop (fun _ _ => bool)
  (fun P x b => shape loop _ P x b (fun _ => inl (negb b)) (fun j => match j with end)) tt tt true.
Lemma alt2 : proj _ _ _ (projEv _ _ _ (projEv _ _ _ alt tt) tt) = true. Proof. reflexivity. Qed.
