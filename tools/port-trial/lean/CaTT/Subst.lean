import CaTT.Syntax
/-! Admissibility of substitution, for every side condition (Subst, Weakening). -/
namespace CaTT
set_option linter.unusedSectionVars false
variable {K : Type}
mutual
def Ty.sc (n : Nat) : Ty K → Prop | .star => True | .arr A t u => A.sc n ∧ t.sc n ∧ u.sc n
def Tm.sc (n : Nat) : Tm K → Prop | .var i => i < n | .coh _ _ s => s.sc n | .cst _ => True
def Sub.sc (n : Nat) : Sub K → Prop | .nil => True | .cons s t => s.sc n ∧ t.sc n
end
section
variable {n m : Nat} (h : n ≤ m)
include h
mutual
theorem Ty.sc_mono : ∀ A : Ty K, A.sc n → A.sc m
  | .star, _ => trivial | .arr A t u, ⟨a, b, c⟩ => ⟨A.sc_mono a, t.sc_mono b, u.sc_mono c⟩
theorem Tm.sc_mono : ∀ t : Tm K, t.sc n → t.sc m
  | .var _, a => Nat.lt_of_lt_of_le a h | .coh _ _ s, a => s.sc_mono a | .cst _, _ => trivial
theorem Sub.sc_mono : ∀ s : Sub K, s.sc n → s.sc m
  | .nil, _ => trivial | .cons s t, ⟨a, b⟩ => ⟨s.sc_mono a, t.sc_mono b⟩
end
end
theorem Sub.len_comp (s : Sub K) : ∀ r : Sub K, (r.comp s).len = r.len
  | .nil => rfl | .cons r _ => congrArg (· + 1) (Sub.len_comp s r)
theorem Sub.lookup_comp (s : Sub K) : ∀ (r : Sub K) i, i < r.len → (r.comp s).lookup i = (r.lookup i).sub s
  | .cons r t, i, h => by
    simp only [Sub.comp, Sub.lookup, Sub.len_comp]
    cases e : i == r.len <;> simp
    exact Sub.lookup_comp s r i (by simp [Sub.len] at h e; omega)
mutual
theorem Ty.sub_ext {s : Sub K} {x} : ∀ A : Ty K, A.sc s.len → A.sub (.cons s x) = A.sub s
  | .star, _ => rfl | .arr A t u, ⟨a, b, c⟩ => by simp only [Ty.sub, Ty.sub_ext A a, Tm.sub_ext t b, Tm.sub_ext u c]
theorem Tm.sub_ext {s : Sub K} {x} : ∀ t : Tm K, t.sc s.len → t.sub (.cons s x) = t.sub s
  | .var i, a => by
    have : (i == s.len) = false := by have := (show i < s.len from a); simp; omega
    simp [Tm.sub, Sub.lookup, this]
  | .coh _ _ r, a => by simp only [Tm.sub, Sub.sub_ext r a]
  | .cst _, _ => rfl
theorem Sub.sub_ext {s : Sub K} {x} : ∀ r : Sub K, r.sc s.len → r.comp (.cons s x) = r.comp s
  | .nil, _ => rfl | .cons r t, ⟨a, b⟩ => by simp only [Sub.comp, Sub.sub_ext r a, Tm.sub_ext t b]
end
mutual
theorem Ty.assoc {r s : Sub K} : ∀ A : Ty K, A.sc r.len → (A.sub r).sub s = A.sub (r.comp s)
  | .star, _ => rfl | .arr A t u, ⟨a, b, c⟩ => by simp only [Ty.sub, Ty.assoc A a, Tm.assoc t b, Tm.assoc u c]
theorem Tm.assoc {r s : Sub K} : ∀ t : Tm K, t.sc r.len → (t.sub r).sub s = t.sub (r.comp s)
  | .var i, a => (Sub.lookup_comp s r i a).symm
  | .coh _ _ q, a => by simp only [Tm.sub, Sub.assoc q a]
  | .cst _, _ => rfl
theorem Sub.assoc {r s : Sub K} : ∀ q : Sub K, q.sc r.len → (q.comp r).comp s = q.comp (r.comp s)
  | .nil, _ => rfl | .cons r t, ⟨a, b⟩ => by simp only [Sub.comp, Sub.assoc r a, Tm.assoc t b]
end
mutual
theorem Ty.closed {s : Sub K} : ∀ A : Ty K, A.sc 0 → A.sub s = A
  | .star, _ => rfl | .arr A t u, ⟨a, b, c⟩ => by simp only [Ty.sub, Ty.closed A a, Tm.closed t b, Tm.closed u c]
theorem Tm.closed {s : Sub K} : ∀ t : Tm K, t.sc 0 → t.sub s = t
  | .var i, a => absurd a (Nat.not_lt_zero i)
  | .coh _ _ q, a => by simp only [Tm.sub, Sub.closed q a]
  | .cst _, _ => rfl
theorem Sub.closed {s : Sub K} : ∀ q : Sub K, q.sc 0 → q.comp s = q
  | .nil, _ => rfl | .cons r t, ⟨a, b⟩ => by simp only [Sub.comp, Sub.closed r a, Tm.closed t b]
end
theorem Sub.sc_lookup {n i} : ∀ s : Sub K, i < s.len → s.sc n → (s.lookup i).sc n
  | .cons s t, h, ⟨a, b⟩ => by
    simp only [Sub.lookup]; cases e : i == s.len <;> simp
    · exact s.sc_lookup (by simp [Sub.len] at h e; omega) a
    · exact b
mutual
theorem Ty.sc_sub {n} {s : Sub K} (h : s.sc n) : ∀ A : Ty K, A.sc s.len → (A.sub s).sc n
  | .star, _ => trivial | .arr A t u, ⟨a, b, c⟩ => ⟨Ty.sc_sub h A a, Tm.sc_sub h t b, Tm.sc_sub h u c⟩
theorem Tm.sc_sub {n} {s : Sub K} (h : s.sc n) : ∀ t : Tm K, t.sc s.len → (t.sub s).sc n
  | .var _, a => s.sc_lookup a h | .coh _ _ r, a => Sub.sc_sub h r a | .cst _, _ => trivial
theorem Sub.sc_sub {n} {s : Sub K} (h : s.sc n) : ∀ r : Sub K, r.sc s.len → (r.comp s).sc n
  | .nil, _ => trivial | .cons r t, ⟨a, b⟩ => ⟨Sub.sc_sub h r a, Tm.sc_sub h t b⟩
end

section
variable {S : Sig} {side : Ctx S.K → Ty S.K → Tm S.K → Tm S.K → Bool} (closed : ∀ k, (S.kty k).sc 0)
include closed
/- Well-typed syntax is scoped. -/
mutual
theorem WfCtx.scoped : ∀ {G}, WfCtx S side G → ∀ {i A}, G.lookup i = some A → i < G.len ∧ A.sc G.len
  | _, .emp, _, _, e => nomatch e
  | .ext G B, .ext w b, i, A, e => by
    simp only [Ctx.lookup] at e
    cases q : i == G.len <;> simp only [q, Bool.cond_true, Bool.cond_false] at e
    · have ⟨a, c⟩ := w.scoped e; exact ⟨Nat.lt_succ_of_lt a, A.sc_mono (Nat.le_succ _) c⟩
    · cases e; simp at q; exact ⟨by simp [Ctx.len, q], B.sc_mono (Nat.le_succ _) b.scoped⟩
theorem WfTy.scoped : ∀ {G A}, WfTy S side G A → A.sc G.len
  | _, _, .star _ => trivial
  | _, _, .arr t u => ⟨t.scoped.2, t.scoped.1, u.scoped.1⟩
theorem WfTm.scoped : ∀ {G t A}, WfTm S side G t A → t.sc G.len ∧ A.sc G.len
  | _, _, _, .var w e => w.scoped e
  | _, _, _, .coh _ _ b _ s => ⟨s.scoped.1, Ty.sc_sub s.scoped.1 _ (s.scoped.2 ▸ b.scoped)⟩
  | _, _, _, .cst _ _ => ⟨trivial, Ty.sc_mono (Nat.zero_le _) _ (closed _)⟩
theorem WfSub.scoped : ∀ {G s D}, WfSub S side G s D → s.sc G.len ∧ s.len = D.len
  | _, _, _, .nil _ => ⟨trivial, rfl⟩
  | _, _, _, .cons s t => ⟨⟨s.scoped.1, t.scoped.1⟩, congrArg (· + 1) s.scoped.2⟩
end
omit closed in
theorem WfSub.ctx : ∀ {G s D}, WfSub S side G s D → WfCtx S side G
  | _, _, _, .nil w => w | _, _, _, .cons s _ => s.ctx

theorem lookup_sub {D} : ∀ {G i A}, WfCtx S side G → G.lookup i = some A →
    ∀ {s}, WfSub S side D s G → WfTm S side D (s.lookup i) (A.sub s)
  | .ext G B, i, A, .ext w b, e, .cons s x, .cons hs hx => by
    have l := (hs.scoped closed).2
    simp only [Ctx.lookup] at e; simp only [Sub.lookup, l]
    cases q : i == G.len <;> simp only [q, Bool.cond_true, Bool.cond_false] at e ⊢
    · rw [Ty.sub_ext _ (l ▸ (w.scoped closed e).2)]; exact lookup_sub w e hs
    · cases e; rw [Ty.sub_ext _ (l ▸ b.scoped closed)]; exact hx
mutual
theorem WfTy.subst {D s} : ∀ {G A}, WfTy S side G A → WfSub S side D s G → WfTy S side D (A.sub s)
  | _, _, .star _, h => .star h.ctx
  | _, _, .arr t u, h => .arr (t.subst h) (u.subst h)
theorem WfTm.subst {D s} : ∀ {G t A}, WfTm S side G t A → WfSub S side D s G → WfTm S side D (t.sub s) (A.sub s)
  | _, _, _, .var w e, h => lookup_sub closed w e h
  | _, _, _, .coh p w b c r, h => by
    rw [Ty.assoc _ ((r.scoped closed).2 ▸ b.scoped closed)]; exact .coh p w b c (r.subst w h)
  | _, _, _, .cst _ v, h => by rw [Ty.closed _ (closed _)]; exact .cst h.ctx v
theorem WfSub.subst {D s} : ∀ {G r T}, WfSub S side G r T → WfCtx S side T → WfSub S side D s G → WfSub S side D (r.comp s) T
  | _, _, _, .nil _, _, h => .nil h.ctx
  | _, _, _, .cons r t, .ext w b, h => .cons (r.subst w h) (by
      rw [← Ty.assoc _ ((r.scoped closed).2 ▸ b.scoped closed)]; exact t.subst h)
end

theorem lookup_wk {G B i A} (w : WfCtx S side G) (e : G.lookup i = some A) : (G.ext B).lookup i = some A := by
  have := (w.scoped closed e).1
  have q : (i == G.len) = false := by simp; omega
  simp [Ctx.lookup, q, e]
mutual
theorem WfTy.wk {B} : ∀ {G A}, WfTy S side G A → WfCtx S side (G.ext B) → WfTy S side (G.ext B) A
  | _, _, .star _, w => .star w | _, _, .arr t u, w => .arr (t.wk w) (u.wk w)
theorem WfTm.wk {B} : ∀ {G t A}, WfTm S side G t A → WfCtx S side (G.ext B) → WfTm S side (G.ext B) t A
  | _, _, _, .var w e, w' => .var w' (lookup_wk closed w e)
  | _, _, _, .coh p w b c r, w' => .coh p w b c (r.wk w')
  | _, _, _, .cst _ v, w' => .cst w' v
theorem WfSub.wk {B} : ∀ {G r T}, WfSub S side G r T → WfCtx S side (G.ext B) → WfSub S side (G.ext B) r T
  | _, _, _, .nil _, w => .nil w | _, _, _, .cons r t, w => .cons (r.wk w) (t.wk w)
end
end
end CaTT
