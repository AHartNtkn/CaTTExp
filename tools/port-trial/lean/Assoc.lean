import CaTT.Dag
namespace CaTT.Assoc
def obj : Nat → Nat | 0 => 0 | k+1 => 2*k+1
def va (i : Nat) : PTm := .var i
def ho (a b : Nat) : PTy := .arr .star (va a) (va b)
def P2 : PCtx := .ext (.ext (.ext (.ext (.ext .emp .star) .star) (ho 0 1)) .star) (ho 1 3)
def comp2 (x y f z g : PTm) : PTm := .coh P2 (ho 0 3) (.cons (.cons (.cons (.cons (.cons .nil x) y) f) z) g)
def G : Nat → PCtx | 0 => .ext .emp .star | m+1 => .ext (.ext (G m) .star) (ho (obj m) (obj (m+1)))
def lft : Nat → PTm | 0 => va 0 | 1 => va 2 | m+2 => comp2 (va 0) (va (obj (m+1))) (lft (m+1)) (va (obj (m+2))) (va (2*(m+2)))
def rgt : Nat → Nat → Nat → PTm | 0, _, n => va (2*n) | f+1, k, n => comp2 (va (obj (k-1))) (va (obj k)) (va (2*k)) (va (obj n)) (rgt f (k+1) n)
def ids : Nat → PSub | 0 => .nil | m+1 => .cons (ids m) (va m)
def assocT (n : Nat) : PTy := .arr (ho 0 (obj n)) (lft n) (rgt (n-1) 1 n)
def ok (n : Nat) : Bool := check noConst cattSide (G n) (.coh (G n) (assocT n) (ids (1+2*n))) (assocT n)
set_option maxRecDepth 1000000
set_option profiler true
set_option profiler.threshold 20
theorem a8 : ok 8 = true := by decide +kernel
theorem a32 : ok 32 = true := by decide +kernel
theorem n128 : ok 128 = true := by native_decide
end CaTT.Assoc
