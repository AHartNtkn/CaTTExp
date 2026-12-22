/-! Raw syntax of CaTT, pasting contexts and typing (Syntax, Signature, Pasting, TypingWith). -/
namespace CaTT
mutual
inductive Ty (K : Type) : Type
  | star | arr (A : Ty K) (t u : Tm K)
inductive Tm (K : Type) : Type
  | var (i : Nat) | coh (G : Ctx K) (A : Ty K) (s : Sub K) | cst (k : K)
inductive Ctx (K : Type) : Type
  | emp | ext (G : Ctx K) (A : Ty K)
inductive Sub (K : Type) : Type
  | nil | cons (s : Sub K) (t : Tm K)
end
variable {K : Type}

def Ctx.len : Ctx K → Nat | .emp => 0 | .ext G _ => G.len + 1
def Sub.len : Sub K → Nat | .nil => 0 | .cons s _ => s.len + 1
def Ctx.lookup : Ctx K → Nat → Option (Ty K)
  | .emp, _ => none | .ext G A, i => bif i == G.len then some A else G.lookup i
def Sub.lookup : Sub K → Nat → Tm K
  | .nil, i => .var i | .cons s t, i => bif i == s.len then t else s.lookup i

mutual
def Ty.sub : Ty K → Sub K → Ty K | .star, _ => .star | .arr A t u, s => .arr (A.sub s) (t.sub s) (u.sub s)
def Tm.sub : Tm K → Sub K → Tm K | .var i, s => s.lookup i | .coh G A r, s => .coh G A (r.comp s) | .cst k, _ => .cst k
def Sub.comp : Sub K → Sub K → Sub K | .nil, _ => .nil | .cons r t, s => .cons (r.comp s) (t.sub s)
end

def Ty.dim : Ty K → Nat | .star => 0 | .arr A _ _ => A.dim + 1
def Ctx.dim : Ctx K → Nat | .emp => 0 | .ext G A => max A.dim G.dim
mutual
def Ty.fv : Ty K → List Nat | .star => [] | .arr A t u => A.fv ++ (t.fv ++ u.fv)
def Tm.fv : Tm K → List Nat | .var i => [i] | .coh _ _ s => s.fv | .cst _ => []
def Sub.fv : Sub K → List Nat | .nil => [] | .cons s t => s.fv ++ t.fv
end
def Ctx.vars : Ctx K → List Nat | .emp => [] | .ext G _ => G.len :: G.vars
def srcv (i : Nat) : Ctx K → List Nat
  | .emp => [] | .ext .emp _ => [0]
  | .ext (.ext G A) _ => bif Nat.blt i (A.dim + 1) then srcv i G else srcv i G ++ [G.len, G.len + 1]
def tgtv (i : Nat) : Ctx K → List Nat
  | .emp => [] | .ext .emp _ => [0]
  | .ext (.ext G A) _ => bif Nat.blt i A.dim then tgtv i G
      else bif A.dim == i then (tgtv i G).dropLast ++ [G.len] else tgtv i G ++ [G.len, G.len + 1]
def Ctx.bdm (G : Ctx K) := srcv (G.dim - 1) G
def Ctx.bdp (G : Ctx K) := tgtv (G.dim - 1) G

structure Sig where
  K : Type
  keqb : K → K → Bool
  keqb_ok : ∀ k l, keqb k l = true ↔ k = l
  kty : K → Ty K
  kvalid : K → Bool

section
variable (S : Sig)
mutual
def eqTy : Ty S.K → Ty S.K → Bool
  | .star, .star => true | .arr A t u, .arr B v w => eqTy A B && (eqTm t v && eqTm u w) | _, _ => false
def eqTm : Tm S.K → Tm S.K → Bool
  | .var i, .var j => i == j | .coh G A s, .coh H B r => eqCtx G H && (eqTy A B && eqSub s r)
  | .cst k, .cst l => S.keqb k l | _, _ => false
def eqCtx : Ctx S.K → Ctx S.K → Bool
  | .emp, .emp => true | .ext G A, .ext H B => eqCtx G H && eqTy A B | _, _ => false
def eqSub : Sub S.K → Sub S.K → Bool
  | .nil, .nil => true | .cons s t, .cons r u => eqSub s r && eqTm t u | _, _ => false
end
mutual
theorem eqTy_ok : ∀ A B, eqTy S A B = true ↔ A = B
  | .star, B => by cases B <;> simp [eqTy]
  | .arr A t u, B => by cases B <;> simp [eqTy, eqTy_ok A, eqTm_ok t, eqTm_ok u]
theorem eqTm_ok : ∀ t u, eqTm S t u = true ↔ t = u
  | .var _, u => by cases u <;> simp [eqTm]
  | .coh G A s, u => by cases u <;> simp [eqTm, eqCtx_ok G, eqTy_ok A, eqSub_ok s]
  | .cst _, u => by cases u <;> simp [eqTm, S.keqb_ok]
theorem eqCtx_ok : ∀ G H, eqCtx S G H = true ↔ G = H
  | .emp, B => by cases B <;> simp [eqCtx]
  | .ext G A, B => by cases B <;> simp [eqCtx, eqCtx_ok G, eqTy_ok A]
theorem eqSub_ok : ∀ s r, eqSub S s r = true ↔ s = r
  | .nil, B => by cases B <;> simp [eqSub]
  | .cons s t, B => by cases B <;> simp [eqSub, eqSub_ok s, eqTm_ok t]
end
end

inductive Psx {K} : Ctx K → Nat → Ty K → Prop
  | pss : Psx (.ext .emp .star) 0 .star
  | pse {G x A} : Psx G x A →
      Psx (.ext (.ext G A) (.arr A (.var x) (.var G.len))) (G.len + 1) (.arr A (.var x) (.var G.len))
  | psd {G f A x y} : Psx G f (.arr A (.var x) (.var y)) → Psx G y A
def Ps (G : Ctx K) := ∃ x, Psx G x .star

section
variable (S : Sig) (side : Ctx S.K → Ty S.K → Tm S.K → Tm S.K → Bool)
mutual
inductive WfCtx : Ctx S.K → Prop
  | emp : WfCtx .emp
  | ext {G A} : WfCtx G → WfTy G A → WfCtx (.ext G A)
inductive WfTy : Ctx S.K → Ty S.K → Prop
  | star {G} : WfCtx G → WfTy G .star
  | arr {G A t u} : WfTm G t A → WfTm G u A → WfTy G (.arr A t u)
inductive WfTm : Ctx S.K → Tm S.K → Ty S.K → Prop
  | var {G i A} : WfCtx G → G.lookup i = some A → WfTm G (.var i) A
  | coh {G D A t u s} : Ps D → WfCtx D → WfTy D (.arr A t u) → side D A t u = true →
      WfSub G s D → WfTm G (.coh D (.arr A t u) s) ((Ty.arr A t u).sub s)
  | cst {G k} : WfCtx G → S.kvalid k = true → WfTm G (.cst k) (S.kty k)
inductive WfSub : Ctx S.K → Sub S.K → Ctx S.K → Prop
  | nil {G} : WfCtx G → WfSub G .nil .emp
  | cons {G s D t A} : WfSub G s D → WfTm G t (A.sub s) → WfSub G (.cons s t) (.ext D A)
end
end

def elem (x : Nat) (l : List Nat) : Bool := l.any (x == ·)
def subl (l r : List Nat) : Bool := l.all (elem · r)
def seteq (l r : List Nat) : Bool := subl l r && subl r l
def fvtt (t : Tm K) (A : Ty K) : List Nat := t.fv ++ A.fv
def cattSide (G : Ctx K) (A : Ty K) (t u : Tm K) : Bool :=
  (seteq (fvtt t A) G.vars && seteq (fvtt u A) G.vars) || (seteq (fvtt t A) G.bdm && seteq (fvtt u A) G.bdp)
end CaTT
