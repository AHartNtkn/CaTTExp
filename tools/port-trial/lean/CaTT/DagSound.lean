import CaTT.Dag
/-! Soundness of the sharing-aware checker (Dag/{Lemmas,Sound}). -/
namespace CaTT
abbrev Side := cattSide (K := noConst.K)
theorem beq_t {a b : Nat} : Nat.beq a b = true ↔ a = b := by simp
theorem blt_t {a b : Nat} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt]; omega
theorem eqR_eq : ∀ {A B}, eqR A B = true → A = B
  | .star, .star, _ => rfl
  | .arr A s t, .arr B u v, e => by
    simp only [eqR, Bool.and_eq_true, beq_t] at e; rw [e.1, e.2.1, eqR_eq e.2.2]

def Trie.All (P : Nat → Nat → Prop) : Trie Nat → Prop
  | .lf => True | .nd k v l r => P k v ∧ l.All P ∧ r.All P
theorem Trie.get_all {P} : ∀ {t : Trie Nat} {k p v}, t.All P → t.get k p = some v → P k v
  | .nd k' v' l r, k, p, v, ⟨a, b, c⟩, e => by
    simp only [Trie.get] at e
    cases q : Nat.beq k k' <;> simp only [q, Bool.cond_true, Bool.cond_false] at e
    · cases q' : Nat.beq (p % 2) 0 <;> simp only [q', Bool.cond_true, Bool.cond_false] at e
      · exact get_all c e
      · exact get_all b e
    · cases e; rw [beq_t.1 q]; exact a
theorem Trie.set_all {P} : ∀ {t : Trie Nat} {k v p}, t.All P → P k v → (t.set k v p).All P
  | .lf, _, _, _, _, h => ⟨h, trivial, trivial⟩
  | .nd k' v' l r, k, v, p, ⟨a, b, c⟩, h => by
    simp only [Trie.set]
    cases Nat.beq k k' <;> simp only [Bool.cond_true, Bool.cond_false]
    · cases Nat.beq (p % 2) 0
      · exact ⟨a, b, set_all c h⟩
      · exact ⟨a, set_all b h, c⟩
    · exact ⟨h, b, c⟩
theorem Trie.All.imp {P Q : Nat → Nat → Prop} (h : ∀ k v, P k v → Q k v) : ∀ {t : Trie Nat}, t.All P → t.All Q
  | .lf, _ => trivial | .nd _ _ _ _, ⟨a, b, c⟩ => ⟨h _ _ a, b.imp h, c.imp h⟩

section
variable {R : Nat → Option Item} {FU : Nat}
theorem tyof_ext {k g g'} (h : ∀ a, a < k → g a = g' a) : ∀ {A}, belowR k A = true → tyof g A = tyof g' A
  | .star, _ => rfl
  | .arr A s t, e => by
    simp only [belowR, Bool.and_eq_true, blt_t] at e; simp only [tyof, tyof_ext h e.1, h _ e.2.1, h _ e.2.2]
theorem subof_ext {k g g'} (h : ∀ a, a < k → g a = g' a) : ∀ {l : List Nat}, l.all (Nat.blt · k) = true → subof g l = subof g' l
  | [], _ => rfl
  | a :: l, e => by
    simp only [List.all_cons, Bool.and_eq_true, blt_t] at e; simp only [subof, subof_ext h e.2, h _ e.1]
def Decr (R : Nat → Option Item) (FU : Nat) := ∀ k it, R k = some it → dec k it = true ∧ k < FU
theorem irr (hD : Decr R FU) : ∀ f n f', n < f → n < f' → tmU R f n = tmU R f' n ∧ ctxU R f n = ctxU R f' n
  | f+1, n, f'+1, a, b => by
    have IHt : ∀ k, k < n → tmU R f k = tmU R f' k := fun k h => (irr hD f k f' (by omega) (by omega)).1
    have IHc : ∀ k, k < n → ctxU R f k = ctxU R f' k := fun k h => (irr hD f k f' (by omega) (by omega)).2
    simp only [tmU, ctxU]
    cases e : R n with
    | none => exact ⟨rfl, rfl⟩
    | some it =>
      have d := (hD _ _ e).1
      cases it with
      | V | E | H => exact ⟨rfl, rfl⟩
      | X c A =>
        simp only [dec, Bool.and_eq_true, blt_t] at d
        exact ⟨rfl, by simp only [IHc _ d.1, tyof_ext IHt d.2]⟩
      | C h l =>
        simp only [dec, Bool.and_eq_true, blt_t] at d
        refine ⟨?_, rfl⟩
        dsimp only
        cases eh : R h with
        | none => rfl
        | some it =>
          cases it with
          | H c A =>
            have d' := (hD _ _ eh).1; simp only [dec, Bool.and_eq_true, blt_t] at d'
            dsimp only; rw [IHc c (by omega), tyof_ext (fun a h => IHt a (by omega)) d'.2, subof_ext IHt d.2]
          | _ => rfl

variable (R FU) in
abbrev T := tmU R FU
variable (R FU) in
abbrev Cx := ctxU R FU
theorem T_V (hD : Decr R FU) {n i} (e : R n = some (.V i)) : T R FU n = .var i := by
  have := (hD _ _ e).2; cases FU with | zero => omega | succ f => simp only [T, tmU, e]
theorem Cx_E (hD : Decr R FU) {n} (e : R n = some .E) : Cx R FU n = .emp := by
  have := (hD _ _ e).2; cases FU with | zero => omega | succ f => simp only [Cx, ctxU, e]
theorem T_C (hD : Decr R FU) {n h l c A} (e : R n = some (.C h l)) (eh : R h = some (.H c A)) :
    T R FU n = .coh (Cx R FU c) (tyof (T R FU) A) (subof (T R FU) l) := by
  have ⟨d, b⟩ := hD _ _ e; have ⟨d', _⟩ := hD _ _ eh
  simp only [dec, Bool.and_eq_true, blt_t] at d d'
  cases FU with
  | zero => omega
  | succ f =>
    have lt : ∀ k, k < n → tmU R f k = tmU R (f+1) k ∧ ctxU R f k = ctxU R (f+1) k := fun k h => irr hD f k (f+1) (by omega) (by omega)
    conv => lhs; simp only [T, tmU, e, eh]
    rw [(lt c (by omega)).2, tyof_ext (fun a h => (lt a (by omega)).1) d'.2, subof_ext (fun a h => (lt a h).1) d.2]
theorem Cx_X (hD : Decr R FU) {n c A} (e : R n = some (.X c A)) : Cx R FU n = .ext (Cx R FU c) (tyof (T R FU) A) := by
  have ⟨d, b⟩ := hD _ _ e
  simp only [dec, Bool.and_eq_true, blt_t] at d
  cases FU with
  | zero => omega
  | succ f =>
    have lt : ∀ k, k < n → tmU R f k = tmU R (f+1) k ∧ ctxU R f k = ctxU R (f+1) k := fun k h => irr hD f k (f+1) (by omega) (by omega)
    conv => lhs; simp only [Cx, ctxU, e]
    rw [(lt c d.1).2, tyof_ext (fun a h => (lt a h).1) d.2]
end

/-! Free-variable lists -/
theorem elem_app (x l r) : elem x (l ++ r) = (elem x l || elem x r) := List.any_append
theorem elem_merge (x) : ∀ l r, elem x (merge l r) = (elem x l || elem x r)
  | [], r => rfl
  | a :: l, r => by simp only [merge]; exact go a l (elem_merge x l) r
where go (a l) (ih : ∀ r, elem x (merge l r) = (elem x l || elem x r)) : ∀ r, elem x (merge.go a l (merge l) r) = (elem x (a :: l) || elem x r)
  | [] => by simp [merge.go, elem]
  | b :: r => by
    have h := go a l ih r
    simp only [merge.go]
    cases p : Nat.blt a b <;> simp only [Bool.cond_true, Bool.cond_false]
    · cases q : Nat.beq a b <;> simp only [Bool.cond_true, Bool.cond_false]
      · simp only [elem, List.any_cons] at h ⊢; rw [h]; ac_rfl
      · have := ih r; rw [← beq_t.1 q]; simp only [elem, List.any_cons] at this ⊢; rw [this]
        cases (x == a) <;> simp
    · have := ih (b :: r); simp only [elem, List.any_cons] at this ⊢; rw [this]; ac_rfl
theorem eql_eq : ∀ {l r}, eql l r = true → l = r
  | [], [], _ => rfl
  | a :: l, b :: r, e => by simp only [eql, Bool.and_eq_true, beq_t] at e; rw [e.1, eql_eq e.2]
theorem subl_iff {l r} : subl l r = true ↔ ∀ x, elem x l = true → elem x r = true := by
  simp only [subl, List.all_eq_true]
  constructor
  · intro h x hx; simp only [elem, List.any_eq_true, beq_iff_eq] at hx; obtain ⟨y, i, rfl⟩ := hx; exact h _ i
  · intro h x hx; exact h x (by simp only [elem, List.any_eq_true, beq_iff_eq]; exact ⟨x, hx, rfl⟩)
theorem seteq_ext {l l' r} (h : ∀ x, elem x l = elem x l') : seteq l r = seteq l' r := by
  rw [Bool.eq_iff_iff]; simp only [seteq, Bool.and_eq_true, subl_iff, h]

section
variable {R : Nat → Option Item} {J : Nat → Nat → Option RTy} {F : Nat → Option (List Nat)} {FU : Nat}
  (hR : ∀ k it, R k = some it → itemOK R J F FU k it = true ∧ k < FU)
  (hJ : ∀ c n A, J c n = some A → claimOK R J FU c n A = true)
  (hF : ∀ n xs, F n = some xs → fOK R F n xs = true)
include hR
theorem hDec : Decr R FU := fun k it e => by
  have := hR k it e; simp only [itemOK, Bool.and_eq_true] at this; exact ⟨this.1.1, this.2⟩
theorem head {n h l} (e : R n = some (.C h l)) : ∃ c A, R h = some (.H c A) := by
  have := (hR _ _ e).1; simp only [itemOK, Bool.and_eq_true, isHead] at this
  have := this.2; split at this
  · exact ⟨_, _, by assumption⟩
  · cases this

section
variable {sg : Trie Nat} {s0 : PSub} (hs : sg.All (fun i a => s0.lookup i = T R FU a))
abbrev Mem (R : Nat → Option Item) (FU : Nat) (s0 : PSub) (s m : Nat) : Prop := (T R FU s).sub s0 = T R FU m
abbrev Good (R : Nat → Option Item) (FU : Nat) (s0 : PSub) (g : Nat → Nat → Trie Nat → Option (Trie Nat)) := ∀ a b M M', M.All (Mem R FU s0) → g a b M = some M' → M'.All (Mem R FU s0) ∧ Mem R FU s0 a b
omit hR in
theorem instL_ok {g} (G : Good R FU s0 g) : ∀ {l l' M M'}, M.All (Mem R FU s0) → instL g l l' M = some M' →
    M'.All (Mem R FU s0) ∧ (subof (T R FU) l).comp s0 = subof (T R FU) l'
  | [], [], _, _, h, e => by cases e; exact ⟨h, rfl⟩
  | a :: l, b :: l', M, M', h, e => by
    simp only [instL] at e; split at e
    · rename_i eg; have ⟨h1, m⟩ := G _ _ _ _ h eg; have ⟨h2, q⟩ := instL_ok G h1 e
      exact ⟨h2, by simp only [subof, Sub.comp, q, show (T R FU a).sub s0 = _ from m]⟩
    · cases e
omit hR in
theorem instR_ok {g} (G : Good R FU s0 g) : ∀ {A A' M M'}, M.All (Mem R FU s0) → instR g A A' M = some M' →
    M'.All (Mem R FU s0) ∧ (tyof (T R FU) A).sub s0 = tyof (T R FU) A'
  | .star, .star, _, _, h, e => by cases e; exact ⟨h, rfl⟩
  | .arr A s t, .arr B u v, M, M', h, e => by
    simp only [instR] at e; split at e
    · rename_i e1; split at e
      · rename_i e2; have ⟨h1, q⟩ := instR_ok G h e1; have ⟨h2, m⟩ := G _ _ _ _ h1 e2; have ⟨h3, m'⟩ := G _ _ _ _ h2 e
        exact ⟨h3, by simp only [tyof, Ty.sub, q, show (T R FU s).sub s0 = _ from m, show (T R FU t).sub s0 = _ from m']⟩
      · cases e
    · cases e
include hs
theorem inst_ok : ∀ f, Good R FU s0 (inst R sg f)
  | 0, _, _, _, _, _, e => by cases e
  | f+1, s, m, M, M', h, e => by
    have D := hDec hR
    simp only [inst] at e; split at e
    · rename_i i es; split at e
      · rename_i m' et; have ⟨a, b⟩ := ite_some e; cases b; cases beq_t.1 a
        exact ⟨h, by simp only [Mem, T_V D es, Tm.sub]; exact Trie.get_all hs et⟩
      · cases e
    · rename_i hd l es; split at e
      · rename_i m' et; have ⟨a, b⟩ := ite_some e; cases b; cases beq_t.1 a; exact ⟨h, Trie.get_all h et⟩
      · split at e
        · rename_i hd' l' em
          cases q : Nat.beq hd hd' <;> simp only [q, Bool.cond_true, Bool.cond_false] at e
          · cases e
          · cases beq_t.1 q; split at e
            · rename_i M1 el; cases e
              have ⟨h1, q⟩ := instL_ok (inst_ok f) h el
              have ⟨c, A, eh⟩ := head hR es
              have : Mem R FU s0 s m := by simp only [Mem, T_C D es eh, T_C D em eh, Tm.sub, q]
              exact ⟨Trie.set_all h1 this, this⟩
            · cases e
        · cases e
    · cases e
theorem instOK_ok {B A} (e : instOK R FU sg B A = true) : (tyof (T R FU) B).sub s0 = tyof (T R FU) A := by
  obtain ⟨M, e⟩ := Option.isSome_iff_exists.1 e
  exact (instR_ok (inst_ok hR hs FU) (M := .lf) trivial e).2
end

section
include hF
theorem F_ok : ∀ n xs, F n = some xs → ∀ x, elem x xs = elem x (T R FU n).fv := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs e x
    have D := hDec hR
    have e := hF _ _ e; simp only [fOK] at e; split at e
    · rename_i i en; rw [eql_eq e, T_V D en]; rfl
    · rename_i h l en
      split at e
      · rename_i ys em; rw [eql_eq e]
        have ⟨c, A, eh⟩ := head hR en
        rw [T_C D en eh]; simp only [Tm.fv]
        have d := (D _ _ en).1; simp only [dec, Bool.and_eq_true, List.all_eq_true, blt_t] at d
        have : ∀ (l : List Nat) ys, (∀ a ∈ l, a < n) → mergeF F l = some ys → elem x ys = elem x (subof (T R FU) l).fv := by
          intro l; induction l with
          | nil => intro ys _ e; cases e; rfl
          | cons a l il =>
            intro ys b e; simp only [mergeF] at e; split at e
            · rename_i xa y ea el; cases e
              rw [elem_merge, subof, Sub.fv, elem_app, Bool.or_comm, il _ (fun a h => b a (.tail _ h)) el, ih a (b a (.head _)) _ ea x]
            · cases e
        exact this l ys d.2 em
      · cases e
    · cases e
theorem fvR_ok (x) : ∀ {A a}, fvR F A = some a → elem x a = elem x (tyof (T R FU) A).fv
  | .star, _, e => by cases e; rfl
  | .arr A s t, _, e => by
    simp only [fvR] at e; split at e
    · rename_i ea es et; cases e
      rw [elem_merge, elem_merge, tyof, Ty.fv, elem_app, elem_app, fvR_ok x ea, F_ok hR hF _ _ es, F_ok hR hF _ _ et]
    · cases e
theorem sideD_ok {D A s t} (e : sideD F D A s t = true) : Side D (tyof (T R FU) A) (T R FU s) (T R FU t) = true := by
  simp only [sideD] at e; split at e
  · rename_i a xs xt ea es et
    have q : ∀ u xu r, F u = some xu → seteq (fvtt (T R FU u) (tyof (T R FU) A)) r = seteq (merge xu a) r := fun u xu r eu =>
      seteq_ext fun x => by rw [elem_merge, fvtt, elem_app, fvR_ok hR hF x ea, F_ok hR hF _ _ eu]
    simp only [Side, cattSide, q s xs _ es, q t xt _ et]; exact e
  · cases e
end

/-! The main induction, on ids -/
abbrev WC := WfCtx noConst Side
abbrev WT := WfTy noConst Side
abbrev Wt := WfTm noConst Side
abbrev WS := WfSub noConst Side
def SemJ (R : Nat → Option Item) (J : Nat → Nat → Option RTy) (FU : Nat) (n : Nat) := ∀ c A, J c n = some A → WC (Cx R FU c) → Wt (Cx R FU c) (T R FU n) (tyof (T R FU) A)
def HG (R : Nat → Option Item) (FU : Nat) (c : Nat) : RTy → Prop
  | .star => False
  | .arr A s t => Ps (Cx R FU c) ∧ WC (Cx R FU c) ∧ WT (Cx R FU c) (tyof (T R FU) (.arr A s t)) ∧
      Side (Cx R FU c) (tyof (T R FU) A) (T R FU s) (T R FU t) = true
structure Sem (R : Nat → Option Item) (J : Nat → Nat → Option RTy) (FU : Nat) (k : Nat) : Prop where
  j : SemJ R J FU k
  c : isCtx R k = true → WC (Cx R FU k)
  h : ∀ c A, R k = some (.H c A) → HG R FU c A
omit hR in
theorem claimed_ok {c n A} (h : claimed J c n A = true) : J c n = some A := by
  simp only [claimed] at h; split at h
  · rename_i e; rw [e, eqR_eq h]
  · cases h
omit hR in
theorem tyOK_ok {k c} (h : ∀ a, a < k → SemJ R J FU a) (w : WC (Cx R FU c)) :
    ∀ {A}, belowR k A = true → tyOK J c A = true → WT (Cx R FU c) (tyof (T R FU) A)
  | .star, _, _ => .star w
  | .arr A s t, b, e => by
    simp only [belowR, tyOK, Bool.and_eq_true, blt_t] at b e
    exact .arr (h s b.2.1 _ _ (claimed_ok e.2.1) w) (h t b.2.2 _ _ (claimed_ok e.2.2) w)
theorem args_ok {c} (w : WC (Cx R FU c)) : ∀ {l ch L sg}, (∀ a ∈ l, SemJ R J FU a) → args R J FU c ch l = some (L, sg) →
    L = (subof (T R FU) l).len ∧ sg.All (fun i a => i < (subof (T R FU) l).len ∧ (subof (T R FU) l).lookup i = T R FU a) ∧
    WS (Cx R FU c) (subof (T R FU) l) (Cx R FU ch)
  | [], ch, L, sg, _, e => by
    simp only [args] at e; split at e
    · rename_i ec; cases e; rw [Cx_E (hDec hR) ec]; exact ⟨rfl, trivial, .nil w⟩
    · cases e
  | a :: l, ch, L, sg, h, e => by
    simp only [args] at e; split at e
    · rename_i ch' B ec; split at e
      · rename_i L0 s0 ea; split at e
        · rename_i A ej; have ⟨i, q⟩ := ite_some e; cases q
          have ⟨eL, hs, ws⟩ := args_ok w (fun a i => h a (.tail _ i)) ea
          refine ⟨by rw [eL]; rfl, Trie.set_all (hs.imp fun i b ⟨lt, e⟩ => ⟨Nat.lt_succ_of_lt lt, ?_⟩) ⟨by rw [eL]; exact Nat.lt_succ_self _, ?_⟩, ?_⟩
          · simp only [subof, Sub.lookup, eL, beq_self_eq_true, Bool.cond_true]
          · rw [Cx_X (hDec hR) ec]
            exact .cons ws (by rw [instOK_ok hR (hs.imp fun _ _ h => h.2) i]; exact h a (.head _) _ _ ej w)
          · have : (i == (subof (T R FU) l).len) = false := by simp; omega
            simp only [subof, Sub.lookup, this, Bool.cond_false, e]
        · cases e
      · cases e
    · cases e
theorem vty_ok {i} : ∀ f {c L r}, vty R f c i = some (L, r) → L = (Cx R FU c).len ∧
    ∀ B, r = some B → (Cx R FU c).lookup i = some (tyof (T R FU) B)
  | f+1, c, L, r, e => by
    simp only [vty] at e; split at e
    · rename_i ec; cases e; rw [Cx_E (hDec hR) ec]; exact ⟨rfl, nofun⟩
    · rename_i c' B ec; split at e
      · rename_i L0 r0 ev; cases e; have ⟨eL, el⟩ := vty_ok f ev
        rw [Cx_X (hDec hR) ec]; refine ⟨by rw [eL]; rfl, fun B' q => ?_⟩
        simp only [Ctx.lookup, ← eL]
        cases p : i == L0
        · have : Nat.beq i L0 = false := p
          rw [this] at q; exact el _ q
        · have : Nat.beq i L0 = true := p
          rw [this] at q; cases q; rfl
      · cases e
    · cases e
include hJ hF
theorem sem (n) : Sem R J FU n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have D := hDec hR
    have ihJ := fun a h => (ih a h).j
    refine ⟨fun c A e w => ?_, fun e => ?_, fun c A en => ?_⟩
    · have e := hJ _ _ _ e; simp only [claimOK] at e; split at e
      · rename_i en; split at e
        · rename_i ev; cases eqR_eq e; rw [T_V D en]; exact .var w ((vty_ok hR _ ev).2 _ rfl)
        · cases e
      · rename_i h l en
        have d := (D _ _ en).1; simp only [dec, Bool.and_eq_true, List.all_eq_true, blt_t] at d
        split at e
        · rename_i ch B eh; split at e
          · rename_i sg ea
            have hh := (ih h d.1).h _ _ eh
            cases B with
            | star => cases hh
            | arr B s t =>
              obtain ⟨p, wD, wB, sd⟩ := hh
              have ⟨_, hs, ws⟩ := args_ok hR w (fun a i => ihJ a (d.2 a i)) ea
              rw [T_C D en eh, ← instOK_ok hR (hs.imp fun _ _ h => h.2) e]
              exact .coh p wD wB sd ws
          · cases e
        · cases e
      · cases e
    · simp only [isCtx] at e; split at e
      · rename_i en; rw [Cx_E D en]; exact .emp
      · rename_i c B en; rw [Cx_X D en]
        have := (hR _ _ en).1; simp only [itemOK, dec, Bool.and_eq_true, blt_t] at this
        obtain ⟨⟨lt, b⟩, ic, ty⟩ := this
        have w := (ih c lt).c ic
        exact .ext w (tyOK_ok ihJ w b ty)
      · cases e
    · have := (hR _ _ en).1; simp only [itemOK, dec, Bool.and_eq_true, blt_t] at this
      cases A with
      | star => simp at this
      | arr A s t =>
        simp only [headOK, Bool.and_eq_true] at this
        obtain ⟨⟨lt, b⟩, ic, ty, ps, sd⟩ := this
        have w := (ih c lt).c ic
        exact ⟨checkPs_sound ps, w, tyOK_ok ihJ w b ty, sideD_ok hR hF sd⟩
end

/-! Comparison by ids -/
section
variable {Q R : Nat → Option Item} {FQ FR : Nat} (dQ : Decr Q FQ) (dR : Decr R FR)
def MI (Q R : Nat → Option Item) (FQ FR : Nat) (M : QM) : Prop := M.1.All (fun q c => T Q FQ q = T R FR c) ∧ M.2.All (fun q c => Cx Q FQ q = Cx R FR c)
abbrev GoodE (Q R : Nat → Option Item) (FQ FR : Nat) (g : Nat → Nat → QM → Option QM) := ∀ a b M M', MI Q R FQ FR M → g a b M = some M' → MI Q R FQ FR M' ∧ T Q FQ a = T R FR b
theorem eqs_ok {g} (G : GoodE Q R FQ FR g) : ∀ {l l' M M'}, MI Q R FQ FR M → eqs g l l' M = some M' →
    MI Q R FQ FR M' ∧ subof (T Q FQ) l = subof (T R FR) l'
  | [], [], _, _, h, e => by cases e; exact ⟨h, rfl⟩
  | a :: l, b :: l', M, M', h, e => by
    simp only [eqs] at e; split at e
    · rename_i eg; have ⟨h1, m⟩ := G _ _ _ _ h eg; have ⟨h2, q⟩ := eqs_ok G h1 e; exact ⟨h2, by rw [subof, subof, q, m]⟩
    · cases e
theorem eqRT_ok {g} (G : GoodE Q R FQ FR g) : ∀ {A A' M M'}, MI Q R FQ FR M → eqRT g A A' M = some M' →
    MI Q R FQ FR M' ∧ tyof (T Q FQ) A = tyof (T R FR) A'
  | .star, .star, _, _, h, e => by cases e; exact ⟨h, rfl⟩
  | .arr A s t, .arr B u v, M, M', h, e => by
    simp only [eqRT] at e; split at e
    · rename_i e1; split at e
      · rename_i e2; have ⟨h1, q⟩ := eqRT_ok G h e1; have ⟨h2, m⟩ := G _ _ _ _ h1 e2; have ⟨h3, m'⟩ := G _ _ _ _ h2 e
        exact ⟨h3, by rw [tyof, tyof, q, m, m']⟩
      · cases e
    · cases e
include dQ dR
theorem qeq_ok : ∀ f, GoodE Q R FQ FR (eqT Q R f) ∧ ∀ a b M M', MI Q R FQ FR M → eqC Q R f a b M = some M' → MI Q R FQ FR M' ∧ Cx Q FQ a = Cx R FR b
  | 0 => ⟨fun _ _ _ _ _ e => (nomatch e), fun _ _ _ _ _ e => (nomatch e)⟩
  | f+1 => by
    have ⟨IT, IC⟩ := qeq_ok f
    refine ⟨fun q c M M' h e => ?_, fun q c M M' h e => ?_⟩
    · simp only [eqT] at e; split at e
      · rename_i et; have ⟨a, b⟩ := ite_some e; cases b; cases beq_t.1 a; exact ⟨h, Trie.get_all h.1 et⟩
      · split at e
        · rename_i eq ec; have ⟨a, b⟩ := ite_some e; cases b; cases beq_t.1 a
          have : T Q FQ q = T R FR c := by rw [T_V dQ eq, T_V dR ec]
          exact ⟨⟨Trie.set_all h.1 this, h.2⟩, this⟩
        · rename_i eq ec; split at e
          · rename_i e1 e2; split at e
            · rename_i h1; split at e
              · rename_i h2; split at e
                · rename_i h3; cases e
                  have ⟨i1, q1⟩ := IC _ _ _ _ h h1; have ⟨i2, q2⟩ := eqRT_ok IT i1 h2; have ⟨i3, q3⟩ := eqs_ok IT i2 h3
                  have : T Q FQ q = T R FR c := by rw [T_C dQ eq e1, T_C dR ec e2, q1, q2, q3]
                  exact ⟨⟨Trie.set_all i3.1 this, i3.2⟩, this⟩
                · cases e
              · cases e
            · cases e
          · cases e
        · cases e
    · simp only [eqC] at e; split at e
      · rename_i et; have ⟨a, b⟩ := ite_some e; cases b; cases beq_t.1 a; exact ⟨h, Trie.get_all h.2 et⟩
      · split at e
        · rename_i eq ec; cases e
          have : Cx Q FQ q = Cx R FR c := by rw [Cx_E dQ eq, Cx_E dR ec]
          exact ⟨⟨h.1, Trie.set_all h.2 this⟩, this⟩
        · rename_i eq ec; split at e
          · rename_i h1; split at e
            · rename_i h2; cases e
              have ⟨i1, q1⟩ := IC _ _ _ _ h h1; have ⟨i2, q2⟩ := eqRT_ok IT i1 h2
              have : Cx Q FQ q = Cx R FR c := by rw [Cx_X dQ eq, Cx_X dR ec, q1, q2]
              exact ⟨⟨i2.1, Trie.set_all i2.2 this⟩, this⟩
            · cases e
          · cases e
        · cases e
theorem qeqOK_ok {f qg g qA A} (e : qeqOK Q R f qg g qA A = true) : Cx Q FQ qg = Cx R FR g ∧ tyof (T Q FQ) qA = tyof (T R FR) A := by
  simp only [qeqOK] at e; split at e
  · rename_i h1; obtain ⟨M, h2⟩ := Option.isSome_iff_exists.1 e
    have ⟨i1, q1⟩ := (qeq_ok dQ dR f).2 _ _ _ _ (show MI Q R FQ FR (.lf, .lf) from ⟨trivial, trivial⟩) h1
    exact ⟨q1, (eqRT_ok (qeq_ok dQ dR f).1 i1 h2).2⟩
  · cases e
end

theorem upto_ok {p} : ∀ {n}, upto p n = true → ∀ k, k < n → p k = true
  | n+1, e, k, h => by
    simp only [upto] at e
    cases q : p n <;> rw [q] at e
    · cases e
    · by_cases hk : k = n
      · rw [hk, q]
      · exact upto_ok e k (by omega)
theorem below {α} {b : Bool} {x : Option α} {v} (h : (bif b then x else none) = some v) : b = true := by cases b <;> simp_all
theorem assoc_in {c A} : ∀ {l}, assoc c l = some A → (c, A) ∈ l
  | (c', B) :: l, e => by
    simp only [assoc] at e; cases q : Nat.beq c' c <;> rw [q] at e
    · exact .tail _ (assoc_in e)
    · cases e; rw [beq_t.1 q]; exact .head _

theorem certOK_sound {t q g n A qg qA} (e : certOK t q g n A qg qA = true) :
    Wt (tctx q qg) (tmU t.R (t.size + 1) n) (tty q qA) := by
  simp only [certOK, Bool.and_eq_true] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have h := fun k lt => by have := upto_ok e5 k lt; simp only [entryOK, Bool.and_eq_true] at this; exact this
  have lt : ∀ {t : Table} {k it}, t.R k = some it → k < t.size := fun e => blt_t.1 (below e)
  have hR : ∀ k it, t.R k = some it → itemOK t.R t.J t.F (t.size + 1) k it = true ∧ k < t.size + 1 := fun k it e => by
    have := (h k (lt e)).1; rw [e] at this; exact ⟨this, Nat.lt_succ_of_lt (lt e)⟩
  have hJ : ∀ c k A, t.J c k = some A → claimOK t.R t.J (t.size + 1) c k A = true := fun c k A e => by
    have l := below e; have := (h k (blt_t.1 l)).2.1
    simp only [Table.J, l, Bool.cond_true] at e
    exact List.all_eq_true.1 this _ (assoc_in e)
  have hF : ∀ k xs, t.F k = some xs → fOK t.R t.F k xs = true := fun k xs e => by
    have := (h k (blt_t.1 (below e))).2.2; rw [e] at this; exact this
  have dQ : Decr q.R (q.size + 1) := fun k it e => by
    have := upto_ok e3 k (lt e); simp only [decOK, e] at this; exact ⟨this, Nat.lt_succ_of_lt (lt e)⟩
  have ⟨qc, qt⟩ := qeqOK_ok dQ (hDec hR) e4
  show Wt (Cx q.R _ qg) _ (tyof (T q.R _) qA)
  rw [qc, qt]
  exact (sem hR hJ hF n).j _ _ (claimed_ok e2) ((sem hR hJ hF g).c e1)
end CaTT
#print axioms CaTT.certOK_sound
