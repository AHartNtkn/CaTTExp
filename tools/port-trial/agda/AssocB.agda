module AssocB where
open import CaTTExp.Prelude
open import CaTTExp.Pure
obj : Nat → Nat
obj zero = 0
obj (suc k) = 1 + (k + k)
ho : Nat → Nat → Ty
ho a b = arr ⋆ (var a) (var b)
P2 : Ctx
P2 = ε ▸ ⋆ ▸ ⋆ ▸ ho 0 1 ▸ ⋆ ▸ ho 1 3
comp2 : Tm → Tm → Tm → Tm → Tm → Tm
comp2 x y f z g = coh P2 (ho 0 3) (⟨⟩ ,ₛ x ,ₛ y ,ₛ f ,ₛ z ,ₛ g)
G : Nat → Ctx
G zero = ε ▸ ⋆
G (suc m) = G m ▸ ⋆ ▸ ho (obj m) (obj (suc m))
lft : Nat → Tm
lft 0 = var 0
lft 1 = var 2
lft (suc (suc m)) = comp2 (var 0) (var (obj (suc m))) (lft (suc m)) (var (obj (suc (suc m)))) (var (4 + (m + m)))
rgt : Nat → Nat → Nat → Tm
rgt zero k n = var (n + n)
rgt (suc f) k n = comp2 (var (obj (k ∸ 1))) (var (obj k)) (var (k + k)) (var (obj n)) (rgt f (suc k) n)
ids : Nat → Sub
ids zero = ⟨⟩
ids (suc m) = ids m ,ₛ var m
ok : Nat → Bool
ok n = is-just (infer (G n) (coh (G n) (arr (ho 0 (obj n)) (lft n) (rgt (n ∸ 1) 1 n)) (ids (1 + (n + n)))))
