import CaTT.Check
/-! The sharing-aware checker (Dag/{Table,Trie,Unfold,Check,QEq,Run}). -/
namespace CaTT
inductive RTy | star | arr (A : RTy) (s t : Nat)
inductive Item | V (i : Nat) | C (h : Nat) (l : List Nat) | E | X (c : Nat) (A : RTy) | H (c : Nat) (A : RTy)
/-- Pure CaTT: no constants. -/
def noConst : Sig := ⟨Empty, fun _ _ => true, fun k => k.elim, fun k => k.elim, fun _ => true⟩
abbrev PTm := Tm noConst.K
abbrev PTy := Ty noConst.K
abbrev PCtx := Ctx noConst.K
abbrev PSub := Sub noConst.K

inductive Trie (α : Type) | lf | nd (k : Nat) (v : α) (l r : Trie α)
def Trie.get {α} : Trie α → Nat → Nat → Option α
  | .lf, _, _ => none
  | .nd k' v l r, k, p => bif Nat.beq k k' then some v else bif Nat.beq (p % 2) 0 then l.get k (p / 2) else r.get k (p / 2)
def Trie.set {α} : Trie α → Nat → α → Nat → Trie α
  | .lf, k, v, _ => .nd k v .lf .lf
  | .nd k' v' l r, k, v, p => bif Nat.beq k k' then .nd k v l r else
      bif Nat.beq (p % 2) 0 then .nd k' v' (l.set k v (p / 2)) r else .nd k' v' l (r.set k v (p / 2))

def eqR : RTy → RTy → Bool
  | .star, .star => true | .arr A s t, .arr B u v => Nat.beq s u && (Nat.beq t v && eqR A B) | _, _ => false
def belowR (k : Nat) : RTy → Bool | .star => true | .arr A s t => belowR k A && (Nat.blt s k && Nat.blt t k)
def dec (k : Nat) : Item → Bool
  | .V _ => true | .E => true | .C h l => Nat.blt h k && l.all (Nat.blt · k)
  | .X c A => Nat.blt c k && belowR k A | .H c A => Nat.blt c k && belowR k A

section
variable (R : Nat → Option Item)
def tyof (g : Nat → PTm) : RTy → PTy | .star => .star | .arr A s t => .arr (tyof g A) (g s) (g t)
def subof (g : Nat → PTm) : List Nat → PSub | [] => .nil | a :: l => .cons (subof g l) (g a)
mutual
def tmU : Nat → Nat → PTm
  | 0, _ => .var 0
  | f+1, n => match R n with
    | some (.V i) => .var i
    | some (.C h l) => match R h with
      | some (.H c A) => .coh (ctxU f c) (tyof (tmU f) A) (subof (tmU f) l) | _ => .var 0
    | _ => .var 0
  termination_by structural f => f
def ctxU : Nat → Nat → PCtx
  | 0, _ => .emp
  | f+1, c => match R c with | some (.X c A) => .ext (ctxU f c) (tyof (tmU f) A) | _ => .emp
  termination_by structural f => f
end

def merge : List Nat → List Nat → List Nat
  | [], r => r
  | x :: l, r => go x l (merge l) r
where go (x : Nat) (l : List Nat) (m : List Nat → List Nat) : List Nat → List Nat
  | [] => x :: l
  | y :: r => bif Nat.blt x y then x :: m (y :: r) else bif Nat.beq x y then x :: m r else y :: go x l m r
def eql : List Nat → List Nat → Bool
  | [], [] => true | x :: l, y :: r => Nat.beq x y && eql l r | _, _ => false
def sideF (D : PCtx) (us ut : List Nat) : Bool :=
  (seteq us D.vars && seteq ut D.vars) || (seteq us D.bdm && seteq ut D.bdp)

variable (J : Nat → Nat → Option RTy) (F : Nat → Option (List Nat)) (FU : Nat)
def isHead (h : Nat) : Bool := match R h with | some (.H _ _) => true | _ => false
def isCtx (c : Nat) : Bool := match R c with | some .E => true | some (.X _ _) => true | _ => false

section
variable (sg : Trie Nat)
abbrev Memo := Trie Nat
def instL (g : Nat → Nat → Memo → Option Memo) : List Nat → List Nat → Memo → Option Memo
  | [], [], M => some M
  | a :: l, a' :: l', M => match g a a' M with | some M => instL g l l' M | none => none
  | _, _, _ => none
def instR (g : Nat → Nat → Memo → Option Memo) : RTy → RTy → Memo → Option Memo
  | .star, .star, M => some M
  | .arr A s t, .arr A' s' t', M => match instR g A A' M with
    | some M => match g s s' M with | some M => g t t' M | none => none
    | none => none
  | _, _, _ => none
def inst : Nat → Nat → Nat → Memo → Option Memo
  | 0, _, _, _ => none
  | f+1, s, m, M => match R s with
    | some (.V i) => match sg.get i i with | some m' => bif Nat.beq m' m then some M else none | none => none
    | some (.C h l) => match M.get s s with
      | some m' => bif Nat.beq m' m then some M else none
      | none => match R m with
        | some (.C h' l') => bif Nat.beq h h' then
            match instL (inst f) l l' M with | some M => some (M.set s m s) | none => none
          else none
        | _ => none
    | _ => none
def instOK (B A : RTy) : Bool := (instR (inst R sg FU) B A .lf).isSome
end

/-- The arguments (last first) fit the context `ch`; returns their number and trie. -/
def args (c : Nat) : Nat → List Nat → Option (Nat × Trie Nat)
  | ch, [] => match R ch with | some .E => some (0, .lf) | _ => none
  | ch, a :: l => match R ch with
    | some (.X ch' B) => match args c ch' l with
      | some (L, sg) => match J c a with
        | some A => bif instOK R FU sg B A then some (L + 1, sg.set L a L) else none
        | none => none
      | none => none
    | _ => none
def vty : Nat → Nat → Nat → Option (Nat × Option RTy)
  | 0, _, _ => none
  | f+1, c, i => match R c with
    | some .E => some (0, none)
    | some (.X c' B) => match vty f c' i with
      | some (L, r) => some (L + 1, bif Nat.beq i L then some B else r) | none => none
    | _ => none
def claimOK (c n : Nat) (A : RTy) : Bool := match R n with
  | some (.V i) => match vty R FU c i with | some (_, some B) => eqR B A | _ => false
  | some (.C h l) => match R h with
    | some (.H ch B) => match args R J FU c ch l with | some (_, sg) => instOK R FU sg B A | none => false
    | _ => false
  | _ => false
def claimed (c n : Nat) (A : RTy) : Bool := match J c n with | some B => eqR B A | none => false
def tyOK (c : Nat) : RTy → Bool | .star => true | .arr A s t => tyOK c A && (claimed J c s A && claimed J c t A)

def mergeF : List Nat → Option (List Nat)
  | [] => some []
  | a :: l => match F a, mergeF l with | some x, some y => some (merge x y) | _, _ => none
def fOK (n : Nat) (xs : List Nat) : Bool := match R n with
  | some (.V i) => eql xs [i]
  | some (.C _ l) => match mergeF F l with | some ys => eql xs ys | none => false
  | _ => false
def fvR : RTy → Option (List Nat)
  | .star => some []
  | .arr A s t => match fvR A, F s, F t with | some a, some x, some y => some (merge a (merge x y)) | _, _, _ => none
def sideD (D : PCtx) (A : RTy) (s t : Nat) : Bool := match fvR F A, F s, F t with
  | some a, some x, some y => sideF D (merge x a) (merge y a) | _, _, _ => false
def headOK (D : PCtx) (A : RTy) (s t : Nat) : Bool := checkPs noConst D && sideD F D A s t
def itemOK (k : Nat) (it : Item) : Bool := dec k it && match it with
  | .C h _ => isHead R h
  | .X c A => isCtx R c && tyOK J c A
  | .H _ .star => false
  | .H c (.arr A s t) => isCtx R c && (tyOK J c (.arr A s t) && headOK F (ctxU R FU c) A s t)
  | _ => true
end

/-! Comparison of a query table with the certificate, by ids. -/
section
variable (Q R : Nat → Option Item)
abbrev QM := Trie Nat × Trie Nat
def eqs (g : Nat → Nat → QM → Option QM) : List Nat → List Nat → QM → Option QM
  | [], [], M => some M
  | a :: l, b :: r, M => match g a b M with | some M => eqs g l r M | none => none
  | _, _, _ => none
def eqRT (g : Nat → Nat → QM → Option QM) : RTy → RTy → QM → Option QM
  | .star, .star, M => some M
  | .arr A s t, .arr B u v, M => match eqRT g A B M with
    | some M => match g s u M with | some M => g t v M | none => none
    | none => none
  | _, _, _ => none
mutual
def eqT : Nat → Nat → Nat → QM → Option QM
  | 0, _, _, _ => none
  | f+1, q, c, M => match M.1.get q q with
    | some c' => bif Nat.beq c' c then some M else none
    | none => match Q q, R c with
      | some (.V i), some (.V j) => bif Nat.beq i j then some (M.1.set q c q, M.2) else none
      | some (.C h l), some (.C h' l') => match Q h, R h' with
        | some (.H k A), some (.H k' B) => match eqC f k k' M with
          | some M => match eqRT (eqT f) A B M with
            | some M => match eqs (eqT f) l l' M with | some M => some (M.1.set q c q, M.2) | none => none
            | none => none
          | none => none
        | _, _ => none
      | _, _ => none
  termination_by structural f => f
def eqC : Nat → Nat → Nat → QM → Option QM
  | 0, _, _, _ => none
  | f+1, q, c, M => match M.2.get q q with
    | some c' => bif Nat.beq c' c then some M else none
    | none => match Q q, R c with
      | some .E, some .E => some (M.1, M.2.set q c q)
      | some (.X k A), some (.X k' B) => match eqC f k k' M with
        | some M => match eqRT (eqT f) A B M with | some M => some (M.1, M.2.set q c q) | none => none
        | none => none
      | _, _ => none
  termination_by structural f => f
end
def qeqOK (f qg g : Nat) (qA A : RTy) : Bool := match eqC Q R f qg g (.lf, .lf) with
  | some M => (eqRT (eqT Q R f) qA A M).isSome | none => false
end

/-! Tables. The checker only sees them through lookups below `size`. -/
structure Table where
  size : Nat
  items : Nat → Option Item
  claims : Nat → List (Nat × RTy)
  fv : Nat → Option (List Nat)
def assoc (c : Nat) : List (Nat × RTy) → Option RTy
  | [] => none | (c', A) :: l => bif Nat.beq c' c then some A else assoc c l
def Table.R (t : Table) (k : Nat) := bif Nat.blt k t.size then t.items k else none
def Table.J (t : Table) (c n : Nat) := bif Nat.blt n t.size then assoc c (t.claims n) else none
def Table.F (t : Table) (k : Nat) := bif Nat.blt k t.size then t.fv k else none
/-- `p` holds below `n`. -/
def upto (p : Nat → Bool) : Nat → Bool | 0 => true | n+1 => bif p n then upto p n else false
def entryOK (t : Table) (k : Nat) : Bool :=
  (match t.R k with | none => true | some it => itemOK t.R t.J t.F (t.size + 1) k it) &&
  ((t.claims k).all (fun p => claimOK t.R t.J (t.size + 1) p.1 k p.2) &&
   match t.F k with | none => true | some xs => fOK t.R t.F k xs)
def decOK (t : Table) (k : Nat) : Bool := match t.R k with | none => true | some it => dec k it
def certOK (t q : Table) (g n : Nat) (A : RTy) (qg : Nat) (qA : RTy) : Bool :=
  isCtx t.R g && (claimed t.J g n A && (upto (decOK q) q.size &&
    (qeqOK q.R t.R (t.size + 1) qg g qA A && upto (entryOK t) t.size)))
def tctx (t : Table) (c : Nat) : PCtx := ctxU t.R (t.size + 1) c
def tty (t : Table) (A : RTy) : PTy := tyof (tmU t.R (t.size + 1)) A
end CaTT
