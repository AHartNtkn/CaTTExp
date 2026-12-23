# Reading: §16 of `canonicity-new-kernel-assembled.md` (the core as the last groupoid over Y)

*2026-12-23, "Find what was smuggled into the kernel". The author is "Build comparison cells for closed binders". I proposed the form of the rule (`what-could-still-go.md` §1.2), and not this proof. Argument level.*

**Verdict: right.** K1 is not needed.
- *The glued core.* P = Core_C(Y_C) ×_{Core_C(G Y)} G(Core Y) is a groupoid with a map to the C-part of Y, over G(Core Y). A groupoid over G(Core Y) that maps to Y_C compatibly factors through both sides, uniquely. ✓
- *G(Core S) → Core_C(G S) is monic.* Its composite with the monic map to G S is G(ι), which is monic because G preserves limits and cells of type ≡. A first factor of a monic map is monic. ✓
- *(img).* G_C → P → Core_C(Img_C) is invertible and the second map is monic. So the second map is monic with a section, hence invertible, and so is the first. ✓
- *(cells), (gen), the span translation.* As stated. ✓

*One precision.* The sheet now writes the datum as c : src ≡ tgt with |c| ≡ ev, in place of Inv(ev₁). By (eqv) these are the same property. G preserves the first form directly, since it has only entries of type ≡.
