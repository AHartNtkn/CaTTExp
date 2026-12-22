import CaTT.Syntax
/-! The certified checker, sound and complete (PastingCheck, CheckWith, Completeness). -/
namespace CaTT
section
variable (S : Sig) (side : Ctx S.K → Ty S.K → Tm S.K → Tm S.K → Bool)

def descend (n x : Nat) : Ty S.K → Option (Nat × Ty S.K)
  | .star => bif Ty.dim (.star : Ty S.K) == n then some (x, .star) else none
  | .arr A t u => bif (Ty.arr A t u).dim == n then some (x, .arr A t u) else
      match t, u with | .var _, .var y => descend n y A | _, _ => none
def psStep (len : Nat) (A B : Ty S.K) : Option (Nat × Ty S.K) → Option (Nat × Ty S.K)
  | some (y, A') => bif eqTy S A' A && eqTy S (.arr A (.var y) (.var len)) B then some (len + 1, B) else none
  | none => none
def run : Ctx S.K → Option (Nat × Ty S.K)
  | .ext .emp .star => some (0, .star)
  | .ext (.ext G A) B => match run G with
      | some (x, A0) => psStep S G.len A B (descend S A.dim x A0) | none => none
  | _ => none
def checkPs (G : Ctx S.K) : Bool := match run S G with
  | some (x, A) => (descend S 0 x A).isSome | none => false

def sideB (D : Ctx S.K) : Ty S.K → Bool | .star => false | .arr A t u => side D A t u
def isTy (A : Ty S.K) : Option (Ty S.K) → Bool | some B => eqTy S B A | none => false
mutual
def checkCtx : Ctx S.K → Bool | .emp => true | .ext G A => checkCtx G && checkTy G A
  termination_by structural G => G
def checkTy (G : Ctx S.K) : Ty S.K → Bool
  | .star => true | .arr A t u => isTy S A (inferTm G t) && isTy S A (inferTm G u)
  termination_by structural A => A
def inferTm (G : Ctx S.K) : Tm S.K → Option (Ty S.K)
  | .var i => G.lookup i
  | .coh D B s => bif checkPs S D && (checkCtx D && (checkTy D B && (sideB S side D B && checkSub G s D)))
      then some (B.sub s) else none
  | .cst k => bif S.kvalid k then some (S.kty k) else none
  termination_by structural t => t
def checkSub (G : Ctx S.K) : Sub S.K → Ctx S.K → Bool
  | .nil, .emp => true
  | .cons s t, .ext D A => checkSub G s D && isTy S (A.sub s) (inferTm G t)
  | _, _ => false
  termination_by structural s => s
end
def check (G : Ctx S.K) (t : Tm S.K) (A : Ty S.K) : Bool := checkCtx S side G && isTy S A (inferTm S side G t)
end
section
variable {S : Sig} {side : Ctx S.K → Ty S.K → Tm S.K → Tm S.K → Bool}
theorem isTy_ok {A o} (h : isTy S A o = true) : o = some A := by
  cases o with | none => cases h | some B => rw [(eqTy_ok S B A).1 h]
theorem isTy_refl (A) : isTy S A (some A) = true := (eqTy_ok S A A).2 rfl
theorem ite_some {α} {b : Bool} {x y : α} (h : (bif b then some x else none) = some y) : b = true ∧ x = y := by
  cases b <;> simp_all

theorem descend_eq (n x) (A : Ty S.K) : descend S n x A = bif A.dim == n then some (x, A) else
    match A with | .arr A (.var _) (.var y) => descend S n y A | _ => none := by
  cases A with | star => rfl | arr A t u => cases t <;> cases u <;> rfl
theorem descend_sound {n G} : ∀ {A : Ty S.K} {x y B}, Psx G x A → descend S n x A = some (y, B) → Psx G y B ∧ B.dim = n
  | .star, x, y, B, h, e => by
    rw [descend_eq] at e; have ⟨a, b⟩ := ite_some e; cases b; exact ⟨h, by simpa using a⟩
  | .arr A t u, x, y, B, h, e => by
    rw [descend_eq] at e
    cases q : (Ty.arr A t u).dim == n <;> simp only [q, Bool.cond_true, Bool.cond_false] at e
    · split at e
      · rename_i eq; cases eq; exact descend_sound (.psd h) e
      · cases e
    · cases e; exact ⟨h, by simpa using q⟩
theorem run_sound : ∀ {G : Ctx S.K} {x A}, run S G = some (x, A) → Psx G x A
  | .ext .emp .star, _, _, e => by cases e; exact .pss
  | .ext (.ext G A) B, x, C, e => by
    simp only [run] at e
    split at e
    · rename_i x0 A0 er
      cases ed : descend S A.dim x0 A0 with
      | none => rw [ed] at e; cases e
      | some p =>
        rw [ed] at e; have ⟨a, b⟩ := ite_some e; cases b
        simp only [Bool.and_eq_true, eqTy_ok] at a; obtain ⟨a, rfl⟩ := a
        have := (descend_sound (run_sound er) ed).1
        rw [a] at this; exact .pse this
    · cases e
theorem checkPs_sound {G : Ctx S.K} (h : checkPs S G = true) : Ps G := by
  unfold checkPs at h; split at h
  · rename_i x A er
    cases ed : descend S 0 x A with
    | none => rw [ed] at h; cases h
    | some p =>
      have ⟨a, b⟩ := descend_sound (run_sound er) ed
      obtain ⟨y, B⟩ := p
      cases B with | star => exact ⟨y, a⟩ | arr => simp [Ty.dim] at b
  · cases h

inductive Reach : Nat → Ty S.K → Nat → Ty S.K → Prop
  | here {x A} : Reach x A x A
  | down {f A x y z C} : Reach y A z C → Reach f (.arr A (.var x) (.var y)) z C
theorem Reach.snoc {x0 A0 f A x y} (h : Reach (S := S) x0 A0 f (.arr A (.var x) (.var y))) : Reach (S := S) x0 A0 y A := by
  generalize e : Ty.arr A (.var x) (.var y) = B at h
  induction h with | here => cases e; exact .down .here | down _ ih => exact .down (ih e)
theorem Reach.dim {x A z C} (h : Reach (S := S) x A z C) : C.dim ≤ A.dim := by
  induction h with | here => exact Nat.le_refl _ | down _ ih => exact Nat.le_succ_of_le ih
theorem Reach.descend {x A z C} (h : Reach (S := S) x A z C) : descend S C.dim x A = some (z, C) := by
  induction h with
  | here => rw [descend_eq]; simp
  | @down f A x y z C h ih =>
    have := h.dim; rw [descend_eq]
    have q : ((Ty.arr A (.var x) (.var y)).dim == C.dim) = false := by simp [Ty.dim]; omega
    rw [q]; exact ih
theorem run_complete {G : Ctx S.K} {x A} (h : Psx G x A) : ∃ x0 A0, run S G = some (x0, A0) ∧ Reach (S := S) x0 A0 x A := by
  induction h with
  | pss => exact ⟨_, _, rfl, .here⟩
  | pse _ ih =>
    obtain ⟨x0, A0, e, r⟩ := ih
    refine ⟨_, _, ?_, .here⟩
    simp [run, e, r.descend, psStep, (eqTy_ok S _ _).2]
  | psd _ ih => obtain ⟨x0, A0, e, r⟩ := ih; exact ⟨x0, A0, e, r.snoc⟩
theorem checkPs_complete {G : Ctx S.K} : Ps G → checkPs S G = true := by
  intro ⟨x, h⟩; obtain ⟨x0, A0, e, r⟩ := run_complete h
  have := r.descend; simp only [Ty.dim] at this; simp [checkPs, e, this]

mutual
theorem checkCtx_sound : ∀ G, checkCtx S side G = true → WfCtx S side G
  | .emp, _ => .emp
  | .ext G A, e => by
    simp only [checkCtx, Bool.and_eq_true] at e; have w := checkCtx_sound G e.1; exact .ext w (checkTy_sound A w e.2)
theorem checkTy_sound {G} : ∀ A, WfCtx S side G → checkTy S side G A = true → WfTy S side G A
  | .star, w, _ => .star w
  | .arr A t u, w, e => by
    simp only [checkTy, Bool.and_eq_true] at e
    exact .arr (inferTm_sound t w (isTy_ok e.1)) (inferTm_sound u w (isTy_ok e.2))
theorem inferTm_sound {G} : ∀ t {A}, WfCtx S side G → inferTm S side G t = some A → WfTm S side G t A
  | .var _, _, w, e => .var w e
  | .cst _, _, w, e => by have ⟨a, b⟩ := ite_some e; cases b; exact .cst w a
  | .coh D B s, _, w, e => by
    simp only [inferTm] at e; have ⟨a, b⟩ := ite_some e; cases b
    simp only [Bool.and_eq_true] at a; obtain ⟨p, c, b, d, r⟩ := a
    have wD := checkCtx_sound D c; have wB := checkTy_sound B wD b
    cases B with
    | star => cases d
    | arr A t u => exact .coh (checkPs_sound p) wD wB d (checkSub_sound s w r)
theorem checkSub_sound {G} : ∀ s {D}, WfCtx S side G → checkSub S side G s D = true → WfSub S side G s D
  | .nil, .emp, w, _ => .nil w
  | .nil, .ext _ _, _, e => by simp [checkSub] at e
  | .cons _ _, .emp, _, e => by simp [checkSub] at e
  | .cons s t, .ext D A, w, e => by
    simp only [checkSub, Bool.and_eq_true] at e; exact .cons (checkSub_sound s w e.1) (inferTm_sound t w (isTy_ok e.2))
end
mutual
theorem WfCtx.complete : ∀ {G}, WfCtx S side G → checkCtx S side G = true
  | _, .emp => rfl | _, .ext w a => by simp [checkCtx, w.complete, a.complete]
theorem WfTy.complete : ∀ {G A}, WfTy S side G A → checkTy S side G A = true
  | _, _, .star _ => rfl | _, _, .arr t u => by simp [checkTy, t.complete, u.complete, isTy_refl]
theorem WfTm.complete : ∀ {G t A}, WfTm S side G t A → inferTm S side G t = some A
  | _, _, _, .var _ e => e
  | _, _, _, .coh p w b c r => by simp [inferTm, checkPs_complete p, w.complete, b.complete, sideB, c, r.complete]
  | _, _, _, .cst _ v => by simp [inferTm, v]
theorem WfSub.complete : ∀ {G s D}, WfSub S side G s D → checkSub S side G s D = true
  | _, _, _, .nil _ => rfl | _, _, _, .cons s t => by simp [checkSub, s.complete, t.complete, isTy_refl]
end
theorem check_iff {G t A} : check S side G t A = true ↔ WfCtx S side G ∧ WfTm S side G t A := by
  constructor
  · intro e; simp only [check, Bool.and_eq_true] at e
    have w := checkCtx_sound G e.1; exact ⟨w, inferTm_sound t w (isTy_ok e.2)⟩
  · intro ⟨w, t⟩; simp [check, w.complete, t.complete, isTy_refl]
end
end CaTT
#print axioms CaTT.check_iff
