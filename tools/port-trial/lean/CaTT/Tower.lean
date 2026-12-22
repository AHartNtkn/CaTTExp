/-! Towers (Schemes/Tower). Lean has no coinductive types with data, so a tower is encoded
as a coherent sequence of finite approximations. Marked positions and ∀-instances are one
family of positions here. -/
namespace CaTT.Tower
structure Sg where
  I : Type
  Sh : I → Type
  Pos : ∀ i, Sh i → Type
  nx : ∀ i s, Pos i s → I
variable (S : Sg)
def F (X : S.I → Type) (i : S.I) := (s : S.Sh i) × ((p : S.Pos i s) → X (S.nx i s p))
def A : Nat → S.I → Type | 0, _ => Unit | n+1, i => F S (A n) i
def trunc : ∀ {n i}, A S (n+1) i → A S n i | 0, _, _ => () | _+1, _, a => ⟨a.1, fun p => trunc (a.2 p)⟩
def Tow (i : S.I) := { f : ∀ n, A S n i // ∀ n, trunc S (f (n+1)) = f n }
variable {S}
def Tow.shape {i} (t : Tow S i) : S.Sh i := (t.1 1).1
def sub {n i} : (a : A S (n+1) i) → (s : S.Sh i) → a.1 = s → (p : S.Pos i s) → A S n (S.nx i s p) | a, _, rfl, p => a.2 p
theorem trunc_sub {n i} (a : A S (n+2) i) (s h h' p) : trunc S (sub a s h p) = sub (trunc S a) s h' p := by cases h; rfl
theorem Tow.sh {i} (t : Tow S i) : ∀ n, (t.1 (n+1)).1 = t.shape
  | 0 => rfl | n+1 => by rw [← t.sh n, ← t.2 (n+1)]; rfl
def Tow.child {i} (t : Tow S i) (p : S.Pos i t.shape) : Tow S (S.nx i t.shape p) :=
  ⟨fun n => sub (t.1 (n+1)) _ (t.sh n) p, fun n => by
    rw [trunc_sub _ _ _ (by rw [t.2]; exact t.sh n)]; congr 1; exact t.2 (n+1)⟩
section
variable {R : S.I → Type} (step : ∀ i, R i → F S (fun j => R j ⊕ Tow S j) i)
def unA : ∀ n i, R i → A S n i
  | 0, _, _ => ()
  | n+1, i, r => ⟨(step i r).1, fun p => match (step i r).2 p with | .inl r => unA n _ r | .inr t => t.1 n⟩
theorem unA_coh : ∀ n i (r : R i), trunc S (unA step (n+1) i r) = unA step n i r
  | 0, _, _ => rfl
  | n+1, i, r => by
    simp only [trunc, unA]; congr 1; funext p
    cases (step i r).2 p with | inl r' => exact unA_coh n _ r' | inr t => exact t.2 n
def unfold {i} (r : R i) : Tow S i := ⟨fun n => unA step n i r, fun n => unA_coh step n i r⟩
def go {i} : R i ⊕ Tow S i → Tow S i | .inl r => unfold step r | .inr t => t
theorem unfold_shape {i} (r : R i) : (unfold step r).shape = (step i r).1 := rfl
theorem unfold_child {i} (r : R i) (p) : (unfold step r).child p = go step ((step i r).2 p) := by
  apply Subtype.ext; funext n
  show (match (step i r).2 p with | .inl r => unA step n _ r | .inr t => t.1 n) = _
  cases (step i r).2 p <;> rfl
end
end CaTT.Tower
#print axioms CaTT.Tower.unfold_child
