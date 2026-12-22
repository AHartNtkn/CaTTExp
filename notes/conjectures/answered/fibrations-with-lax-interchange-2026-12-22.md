# Formal theory of cocartesian fibrations when interchange is only lax

## Setting

**The semantic setting.** Let Cat_ω be Loubaton's (∞,1)-category of (∞,ω)-categories (complete Segal Θ-spaces, inductive sense; Loubaton, *Categorical theory of (∞,ω)-categories*, arXiv:2406.05425), with its lax Gray tensor product ⊗, closed on both sides. Read Cat_ω as an **oriented** (∞,ω)-category 𝒦 in the sense of Gepner–Heine (*Fibrations in oriented category theory*, arXiv:2607.18418): objects are (∞,ω)-categories, and the k-cells between functors W → C are the **lax** transfors, maps W ⊗ Dᵏ → C, where Dᵏ is the walking k-globe. Horizontal composition of 2-cells α : f ⇒ f′ : A → B and β : g ⇒ g′ : B → C has two composites, joined by a directed interchange 3-cell, invertible when α or β is invertible.

**The formal setting.** A **lax homotopy 3-category** is a category 𝒢 enriched over (2-Cat, ⊗_lax), the lax Gray tensor product of strict 2-categories (Gray, *Formal category theory: adjointness for 2-categories*, LNM 391): whiskering and vertical composition strictly associative and unital, middle-four interchange of 2-cells witnessed by a chosen, generally non-invertible, 3-cell satisfying the Gray axioms. Orientation: for α : f ⇒ f′ : A → B and β : g ⇒ g′ : B → C the interchange 3-cell runs from (f β) · (α g′) to (α g) · (f′ β) (composition in diagrammatic order). Examples: the 2-Cat-enriched category 2-Cat_lax of strict 2-categories, strict 2-functors, lax natural transformations and modifications; truncations of 𝒦.

Assume 𝒢 has, as 2-Cat-enriched weighted limits: a terminal object ⊤; pullbacks; the **lax cotensor** [D¹, C], whose 1-cells W → [D¹, C] are 2-cells between 1-cells W → C and whose 2-cells are lax squares (a 2-cell from ζ₁ to ζ₂ is (u, ū) with a 3-cell ū ζ₁ ⇛ ζ₂ u); the **marked cotensor** [D¹, C]^♮ ⊆ [D¹, C], with the same 1-cells W → (–) and with 2-cells the **pseudo** squares (invertible 3-cell); hence the comma p ↓ q := [D¹, C] ×_{C × C} (A × B) and the marked comma (p ↓ q)^♮. In 2-Cat_lax, a ↓ C for a : ⊤ → C is the lax slice: 1-cells (g, θ : g f ⇒ f′).

**Two candidate definitions.** Let p : E → X and r : [D¹, E] → p ↓ X the comparison (source, and image in X).
**Adjunctions in 𝒢** are taken in the hom-wise sense. An adjunction ℓ ⊣ r with identity unit means 1-cells ℓ, r of 𝒢 with rℓ = 1 and a counit 2-cell ε : ℓ r ⇒ 1, such that for every W and all y : W → (domain of ℓ), z : W → (codomain of ℓ), the functor Φ = ε z ∘ ℓ(–) : 𝒢(W, –)(y, r z) → 𝒢(W, –)(ℓ y, z) has r ∘ (–) as left adjoint with identity counit (the unit at V is the naturality 3-cell of ε at V). For strict triangle identities, this is equivalent to the swallowtail condition: the naturality 3-cell of ε at its own component ε z is the identity. That 3-cell is always idempotent. It does not follow from the triangle identities: in 2-Cat_lax, take a 2-category with objects t, z, one non-identity 1-cell e : t → z, and endo-2-cells of e forming the monoid {1, m} with m·x = m. Its lax-initial structure ε_z = e, with naturality cell m at e, satisfies the triangle identities, but e is not terminal in Hom(t, z).
- **(CF-lax)** r has a left adjoint ℓ in 𝒢 whose unit is invertible.
- **(CF-L)** (CF-lax), and ℓ restricts to ℓ^♮ : (p ↓ X)^♮ → [D¹, E]^♮ (up to an invertible 2-cell), left adjoint to the restriction r^♮ with the same unit and with a counit ε^♮ whose components are pseudo squares and whose naturality 3-cells are invertible; and ε restricts to ε^♮ (up to an invertible cell). Write **CF-L⁻** for CF-L without this last clause.

A 2-cell into E is **cocartesian** if it lies in the essential image of ℓ (for CF-L, of ℓ^♮). A map h : F → E over X between fibrations is **cocartesian** if it preserves cocartesian 2-cells (for CF-L: it sends the essential image of ℓ_F^♮ into that of ℓ_E^♮). It is **strongly cocartesian** if [D¹, h] ∘ ℓ_F ≅ ℓ_E ∘ (h ↓ X) by an invertible 2-cell, i.e. the counit of ℓ_E ⊣ r_E, with its naturality 3-cells, is invertible along h of every square between cocartesian 2-cells, lax squares included. Every cocartesian map into a ↓ C below is strongly cocartesian, because the counit for π_a is strictly natural (item 3). For a : ⊤ → C write π_a : a ↓ C → C, φ : a ! ⇒ π_a for the universal comma 2-cell, φ̃ : ι ! ⇒ 1 for its lift to a ↓ C, and ι = (a, 1_a) : ⊤ → a ↓ C. A 2-cell τ : x ⇒ y into a ↓ C has a **filler** Θ_τ : π τ · φ x ⇛ φ y (a 3-cell of C).

**What is known.**
1. When all interchange 3-cells are invertible (a homotopy 2-category; Riehl–Verity, *Fibrations and Yoneda's lemma in an ∞-cosmos*, arXiv:1506.05500, §4–§6, Lemmas 6.2.9 and 6.2.12, dualised), with CF-lax: π_a is a cocartesian fibration and every 2-cell into a ↓ C is cocartesian; for cocartesian q : E → C and e over a there is a cocartesian h : a ↓ C → E over C with h ι ≅ e; and every ρ : h ι ⇒ h′ ι over a extends uniquely to h ⇒ h′ over C, at every level.
2. In 2-Cat_lax these statements fail as written (elementary, checked in finite locally posetal examples):
   - (CF-lax) does not determine ℓ: for E the full sub-2-category on [0] and [1] of categories with a chosen initial object and functors preserving it, and p : E → ⊤, both ℓ(x) = 1_x and ℓ([1]) = ([1] → [0]), ℓ([0]) = 1, are left adjoints of r = source with identity unit. The second lifts an identity to a non-invertible arrow and violates the Yoneda statement over C = ⊤. It fails (CF-L); the first satisfies it.
   - In the lax slice of the walking 2-cell α : f ⇒ g : 0 → 1, the 1-cell (1, α) : (1, f) → (1, g) lies over an identity and is not invertible, so it is not cocartesian: not every 2-cell into a ↓ C is cocartesian.
   - For the collage E → D¹ of ⊤ → BM, M = ({e, x}, max) with e ≤ x, and h = h′ : 0 ↓ D¹ ≅ D¹ → E sending the arrow to the cocartesian arrow e, the identity at ι has two non-isomorphic extensions to lax transformations h ⇒ h over D¹ (component e or x at the second object). Exactly one has an invertible naturality cell at the cocartesian arrow.
   - Cocartesian maps are not enough for a Yoneda statement. Over C = D² let E be locally posetal with objects s over 0 and t_f, t_g over 1. Its homs: E(s, t_f) = {p_f} over f; E(s, t_g) = {a₀ ≤ a₁} over f and {q} over g, with a₀ ≤ q and a₁ ≤ q over α; E(t_f, t_g) = {A₀ ≤ A₁} over 1; A_i ∘ p_f = a_i. Then E → D² satisfies CF-L, with a unique ℓ, which lifts the comma cell (1_s, 1, α) to (1_s, A₁). For i = 0, 1 the maps h_i : 0 ↓ D² → E over D² sending (1, α) ↦ A_i, (f, α) ↦ a_i, (f, 1) ↦ p_f, (g, 1) ↦ q are cocartesian and agree at ι. There is no lax transformation h₀ ⇒ h₁ over D² extending 1_s, since its naturality at (1, α) would need A₁ ≤ A₀. h₁ is strongly cocartesian and h₀ is not.
3. With CF-L, in 2-Cat_lax, π_a satisfies CF-L (ℓ(x, σ) = (σ, 1), with strictly natural counit), and its cocartesian 2-cells are exactly those with invertible filler.
4. Semantically, (∞,ω)-categorical straightening is known: cocartesian fibrations over X correspond to functors X → Cat_ω (Loubaton, Thm 4.1.4.2). Gepner–Heine (*Colimits in oriented category theory*, arXiv:2608.02592, Thm 1.8.2 and Cor. 1.8.4) identify morphisms in Fun^⊠(S, ∞Cat) with Fun^{oplax,cocart}_S(∫F, ∫G). In *Fibrations in oriented category theory* (arXiv:2607.18418) they characterise (co)cartesian fibrations by lifts of 1-arrows plus fibration conditions on mapping ∞-categories (Thm 1.7.1 = 4.4.3), and by the comparison Fun^{oplax,cart}(D¹, Y) → Fun^{oplax}(D¹, X) ×_X Y being an equivalence (Thm 1.7.4 = 4.3.14). There, adjunctions are taken with enriched (strong) natural transformations (Def. 2.1.9). We did not find the statements below in the literature.

**The candidate theorem (DJ_L).** For a : ⊤ → C in 𝒢:
- *(DJ-cocart_L)* π_a satisfies CF-L, and a 2-cell τ into a ↓ C is cocartesian iff Θ_τ is invertible;
- *(DJ-sec_L)* for q : E → C satisfying CF-L and e : ⊤ → E over a, there is a strongly cocartesian h : a ↓ C → E over C with h ι ≅ e;
- *(DJ-uni_L)* for strongly cocartesian h, h′ : a ↓ C → E over C, every ρ : h ι ⇒ h′ ι over a extends to κ : h ⇒ h′ over C such that the square (ρ !, κ) from h φ̃ to h′ φ̃ is pseudo, uniquely up to invertible 3-cell among such κ, and κ is invertible iff ρ is; and the analogous statement for cells of every dimension, with the marked cotensors [Dᵏ, –]^♮.

A proof sketch of DJ_L: take h to be the target of the cocartesian lift χ of φ (as Riehl–Verity); h ι ≅ e because, by CF-L, identities have the classical universal property; h preserves cocartesian cells because the universal cocartesian 2-cell of a ↓ C has identity filler, so ℓ^♮ sends its image in q ↓ C to a pseudo square h T · χ X ≅ χ Y, and cocartesian cells left-cancel. Every interchange used has an invertible factor. This shows that h is cocartesian. Strong cocartesianness is about the action of h on lax squares of a ↓ C. When every hom 2-category of the objects involved is locally posetal and antisymmetric it holds, by an elementary argument: along h of a lax square (σ, τ, k, k′) between cocartesian cells, lax naturality of ε gives a 2-cell h(k′) ε₁ ⇒ ε₂ ℓ̄(Z) (Z the induced 1-cell of the comma); 2-functoriality of ℓ, applied to the 2-cell (h k ∘ χ_φ, k′σ) ⇒ (χ_ψ, k′σ) of the comma, gives the reverse 2-cell after precomposition with the cocartesian cell ℓ(E_φ, σ); and by CF-L's marked clause precomposition with a cocartesian cell is injective on parallel 1-cells over the same base 1-cell. Without local posetality this produces two 2-cells pointing in opposite directions (one only after precomposition with a cocartesian cell), and it is not known whether they are mutually inverse. One reduction is elementary. Every lax square of a ↓ C between cocartesian 2-cells factors as a pseudo square after a square with identity bottom edge, and the latter are exactly the values of ℓ for π_a. So strong cocartesianness of h is equivalent to [D¹, h] ∘ ℓ_{π_a} ≅ ℓ_q ∘ (h ↓ C). On those squares the naturality cell n, whiskered by the cocartesian cell, satisfies Σ₂ ∘ (n χ) = Σ₁, where Σ₁ and Σ₂ are square cells that agree up to invertible cells with h applied to the lax 2-cell. Given strong cocartesianness, DJ-uni_L follows: existence from the lax adjunction ℓ ⊣ r (κ is the target of ε ∘ ℓ(ρ !, 1, id)), and uniqueness from the CF-L clause, since the comparison cell is a modification whose components are naturality 3-cells of ε^♮ at pseudo squares.

## Questions

**1 (main).** Prove or refute: in every lax homotopy 3-category 𝒢 with the limits above, the formal theory of cocartesian fibrations holds with definition CF-L, namely DJ_L at every level (all dimensions of cells, uniqueness up to invertible higher cells), with interchange used only where one factor is invertible; in particular, is the h of DJ-sec_L (the target of the cocartesian lift of φ) strongly cocartesian? If it fails, give a 𝒢 where it fails and the exact additional hypothesis (on 𝒢, or a strengthening of CF-L) under which it holds. In the same generality, is ℓ unique up to invertible 2-cell under CF-L, and are cocartesian 2-cells determined by p alone? Does CF-L⁻ imply CF-L? (It does when every hom 2-category is locally posetal and antisymmetric. In general, given CF-L⁻, the last clause is equivalent to the strong cocartesianness of the h of DJ-sec_L. It is also equivalent to the full cocartesian property one dimension up (FF): for every cocartesian 2-cell χ : x ⇒ T into E and all 2-cells v, v′ : T ⇒ Y into E over the identity of p T, precomposition with χ is a bijection from 3-cells v ⇛ v′ over the identity to 3-cells vχ ⇛ v′χ over the identity. Given CF-L⁻, the marked clause gives (FF) for invertible 3-cells only. So the question is whether CF-L⁻ forces (FF) on non-invertible 3-cells.)

**2.** In 𝒦: does a map of (∞,ω)-categories satisfy CF-L (read with lax and cartesian cotensors) if and only if it is a cocartesian fibration in Loubaton's sense (equivalently, classifies a functor X → Cat_ω under Gepner–Heine's straightening)? If not, which class does CF-L define, and which extra condition gives Loubaton's class? Does DJ_L hold in 𝒦 at every level, with "2-cell" read as lax transfor, and how do DJ-uni_L's class of cells (pseudo squares against φ̃) and the cells of CF-L fibrations correspond to Fun^{oplax,cocart} (arXiv:2608.02592, Cor. 1.8.4)? Is CF-L equivalent to the formal analogue of arXiv:2607.18418 Thm 1.7.4 (the comparison r restricted to cocartesian arrows is an equivalence)?

**3.** Grothendieck construction for lax colimits, in the same generality as Question 1: for every finite polygraph G and every γ : ⟦G⟧ → 𝒢 (⟦G⟧ the free object on G), is the lax colimit of γ the total object of a CF-L fibration over ⟦G⟧ with fibres γ(x) and transport γ(f), naturally in γ, in every lax homotopy 3-category with descent for CF-L fibrations along lax colimits? If the edge case (the collage of a single 1-cell) needs more than the limits listed above and DJ_L, say exactly what.


# Researcher Response 1: what the two cotensors imply, and the missing cancellation proof (Q1)

This answers Question 1. The companion **The hom-wise axiom in higher categories** treats Question 2 and **Which descent gives a total object?** treats Question 3. Composition here is right to left. An equivalence of 2-cells means an inverse up to invertible 3-cells. In a hom 2-category use equivalence of objects and isomorphism of parallel arrows. No choice of strict inverse to an equivalence is implicit.

There are three distinct answers.

* The stated enriched limits force **every 3-cell to be invertible**. In this setting the two adjunctions coincide and the homotopy-slice version of DJ holds in all available degrees. With strict equations over the base the invertible-unit version is false, even in Cat.
* In strict 2-categories with lax transformations, using the actual pseudo arrow object, **CF-L⁻ implies CF-L** and **the canonical section is strong**. The proof works for arbitrary categories of 2-cells. It uses a modification between two *input* squares of the lift functor. The argument never cancels an arbitrary directed filler.
* On generalized elements in this model one must specify which families are being classified. The proposed unqualified marked essential-image statement is false. At points the desired statement holds. For arbitrary parameters there is an exact replacement below.

## 1. A representability obstruction

Write $B=[I,C]$, $B_m=[I,C]^{\natural}$, $I=D^1$, and $j:B_m\to B$. The assertion about **the same maps for every** $W$ says that postcomposition by $j$ is bijective on objects of the hom 2-categories. Apply it at $B$ to the identity to get $s$ with $js=1$, and at $B_m$ to get $sj=1$. In particular $j$ is surjective on 2-cells into $B$. But any 3-cell $d:f\Rightarrow g$ between parallel 2-cells into $C$ is the filler of the square with identity sides from $f$ to $g$. Hence $d$ is invertible. Conversely, if all 3-cells are invertible then the two square prescriptions agree. For representability up to equivalence one needs only a section up to equivalence. Transporting a square by equivalences of its ends preserves the property of having invertible filler, by pasting with the inverse squares and their unit and counit. This gives the same obstruction.

In particular an example with directed interchange cannot meet the literal assumptions. In the actual strict model a map $W\to B_m$ is a **pseudonatural** transformation of $W$-diagrams. A map $W\to B$ is lax. The two lists agree at the terminal parameter. The same distinction in the higher model is between $W\times I$ and $W\otimes I$.

## 2. The literal formal result

Use homotopy fibres for “over”, including the specified identifications on boundaries. Equivalently one can perform the normalized calculations with a section, identity unit and strict triangles when supplied. In the former convention write $R(V)=r(V)\eta_y$. Every hom adjunction $R\dashv\Phi$ of the question is an equivalence of groupoids. Its two directions are inverse by the given unit and counit. These equivalences are natural under whiskering, with comparisons given by the adjunction. For two choices $L,L'$ the comparison $L\to L'$ is the mate of the unit of $L'$ under $L\dashv r$. The reverse mate is inverse, since their composites and the identities have the same images with specified identifications under the fully faithful hom comparisons. The same argument transports the counits over the unit. Thus CF-L⁻ implies CF-L, the essential image is intrinsic, and restriction of $r$ to the full image is an equivalence. All these arguments can be made on the universal parameter (the domain of the transformations being compared).

For clarity, here is the representable proof. In $\mathcal G(W,E)$ an arrow $d:x\to t$ above $f$ in that image has
$$
 \mathcal G(W,E)(t,b)\simeq
 \mathcal G(W,E)(x,b)\times^h_{\mathcal G(W,X)(px,pb)}
 \mathcal G(W,X)(pt,pb).
$$
Indeed the fibre at $(z,k,\lambda: kf\cong pz)$ is equivalent to the space of squares $d\to z$ over $(1,k,\lambda)$, contractible by the hom comparison. Conversely this pullback property gives the equivalence with the chosen lift by factoring each through the other. Pasting and cancellation of pullbacks give composition and left cancellation. Identities have the property. For normalized strict data the same calculation for *specified* images of arrows and modifications uses $R\Phi=1$ and the unit over the identity. For example the bijection on modifications with given image follows by full faithfulness applied to two squares to the same target. This includes FF.

For $S=a\downarrow C$, put $d_{x,f}=(f,1):x\to (fx)$, writing $x$ for the arrow out of $a$. The counit at $(f,\theta):x\to y$ has sides $1,(1,\theta)$ and identity filler. These are internal formulas. Apply them to the universal pair and universal arrow to get $L$ and the counit. At a square from $(f,\theta)$ to $(g,\psi)$ with sides $(k,\delta),(l,\nu)$ and base filler $b:lf\to gk$, its defining equation is
$$
 \nu(l\theta)=\psi(g\delta)(b x).
$$
This is precisely the equality of the two target pastings for counit naturality. The source pastings are identities and the base square on each side is $b$. Thus the counit has identity naturality comparison, and both triangles are identities. This calculation uses only the square and modification rules of the weighted limits. The counit component is an equivalence exactly when $\theta$ is invertible.

For $e$ above $a$, lift the universal arrow $\phi$ from $e!$ to $h$. At $\iota$ this is a lift of an identity. On the universal $d_{x,f}$, the lift functor gives $h(d_{x,f})\chi_x\cong\chi_{fx}$, so left cancellation proves preservation. Equivalently, in the universal parameter, paste the lifted square with the source lift. Its invertible filler identifies the composite with the target lift. Applying the counit there now gives the strong comparison. This proof does not infer equivalence of an internal cell from testing global points.

Write $t:\iota !\to1_S$ for the contraction. For strong $h,h'$ the arrow $ht$ is a lift in parameter $S$ (apply the strong comparison to $t=L_\pi(\iota!,\phi)$). A quasi-inverse to evaluation on vertical transformations takes $\rho$ to the target of the square out of $ht$ given by $\Phi(\rho!,1,1)$ into $h't$, transporting along the comparison for $ht$. Evaluation gives back $\rho$ by restriction to $\iota$. For a proposed extension with its pseudo square this comparison simply takes the square as input. Full faithfulness compares it to the chosen square uniquely over the given image. On a prescribed modification of $\rho$ use the unique lift between these squares, and take its target. Its value at $\iota$ is the prescribed modification under the boundary identifications. Conversely any modification between extensions is forced by its compatibility with the squares (for naturality squares this is the modification axiom). Thus evaluation gives an equivalence on the indicated vertical hom groupoids. It reflects invertibility by extending the inverse and comparing composites. In this argument pseudo squares supply the invertible comparisons. No interchange at two directed factors has to be assumed invertible. If one starts with an arbitrary transformation and wants to forget the pseudo test altogether, this is also possible here by §1. That extra observation does use the collapse.

A 3-category has no further nonidentity degrees. The hypothesis lists no higher globes or family of higher marked cotensors. In the hom 2-categories the walking parallel 2-cell can also be tested by the square with identity sides, a pullback of the iterated arrow object. Higher strict globes test identities. A theorem about nontrivial cells at every height requires a different ambient hypothesis.

### Strict fibres

Take ordinary Cat, regarded as locally discrete in degree 3, and $q:1\hookrightarrow C$ picking $a$ in the chaotic groupoid on two distinct objects $a,b$. Here $r:1\to a/C$ picks $1_a$, and is an equivalence with the unique functor back as left adjoint. All marked conditions hold. No functor $a/C\to1$ lies strictly over $C$ since the projection takes a value $b$. Even a strict global section at $a$ in the stated sense is impossible.

The precise issue is lifting the comparison isomorphisms. For the requested construction one needs a representative of the lift over the specified source and base with the prescribed identification. Requiring this for the universal comma parameter is exactly normalizability to a section $rL=1$ with identity unit (transport the adjunction along the lifting isomorphism). A representable isofibration $r$ suffices. For extension with strictly specified value the exact object test on the vertical hom equivalence is surjectivity on objects. Since this equivalence is fully faithful, this is equivalent to being an isofibration (lift an isomorphism to the chosen preimage of its target by fullness, and apply faithfulness to the inverse equations). Otherwise use the boundary isomorphism as above. An equivalence of categories need not be surjective on objects. In the normalized strict 2-category calculation below the boundaries can also be normalized along the contraction at the initial vertex.

## 3. The directed calculation at points

Now work in strict 2-categories with their genuine arrow objects. All arguments in §§3–5 take place in ordinary categories of squares and modifications. They apply separately to any such hom model in which the axioms are imposed. In particular they do not use a false enriched representability assertion. Write $A=p\downarrow X$, $B=\operatorname{Arr}_{\rm lax} E$. For $y=(x,f:px\to b)$ put $Ly=\chi:x\to T$. First write the formulas with $rL=1$. A square out of $\chi$ to $z$ has data
$$
 (u,v,d:v\chi\Rightarrow zu),\qquad
 R(u,v,d)=(u,pv,pd).
$$
A modification $(s,t)$ satisfies $d'(t\chi)=(zs)d$. An object $P$ in this square category will be called local for $R$ if for every $V$ the map
$$
 \operatorname{Hom}(V,P)\longrightarrow\operatorname{Hom}(RV,RP)
$$
is bijective. By $R\dashv\Phi$ with invertible counit these are precisely the objects isomorphic to $\Phi Z$. Indeed the unit at a local object has a retraction by locality, and the other composite is the identity by locality of $\Phi Z$. This tests the actual naturality map without having to guess its inverse.

### The missing FF lemma

Assume **only CF-L⁻**. Let $i_Y=(Y,1_{pY})$, $d_Y=L i_Y:Y\to T_Y$. It is an equivalence. For instance the marked comparison at $1_Y$ gives a quasi-inverse $c_Y$, and the two pseudo squares to and from the identity compare to identities by marked full faithfulness. More generally any two pseudo squares out of a selected arrow over the same comma arrow have a unique isomorphism over its identity, by the marked hom equivalence.

For $pv=1_b$, $v:T\to Y$, form in the **marked comma**
$$
 D_v=(v\chi,1_b,1):y\longrightarrow i_Y.
$$
The pseudo square $L D_v$ has upper side $H_v$ and filler $a_v:H_v\chi\cong d_Y v\chi$. Compare it with the pseudo square having upper side $d_Yv$ and identity filler. The unique comparison has upper component $j_v:H_v\cong d_Yv$ with $j_v\chi=a_v$. For any $m:v\chi\Rightarrow w\chi$ over the identity there is a comma modification
$$
 (m,1):D_v\Longrightarrow D_w.
$$
**It need not be invertible.** Marking the square fillers imposes no such condition on this modification. If $t$ is the upper component of its image under $L$, then
$$
 a_w(t\chi)=(d_Ym)a_v,\qquad
 (j_w t j_v^{-1})\chi=d_Ym .
$$
Cancel the equivalence $d_Y$ to obtain a cell $v\Rightarrow w$ over the identity lifting $m$.

For faithfulness factor $D_v=D^0_v D_\chi$, where $D_\chi=(\chi,1,1):y\to i_T$ and $D^0_v=(v,pv,1):i_T\to i_Y$. A cell $b:v\Rightarrow w$ over the identity gives $(b,1)$ between the latter squares. The comparisons of $L D^0_v$ with the square having sides $v,d_Y v c_T$ are natural in $b$ by the modification equation and cancellation of $d_T$. Pasting with $L D_\chi$ gives the comparisons $j_v$ by uniqueness. Hence the procedure on $b\chi$ returns $b$. Equivalently, the upper side of $L D_\chi$ is isomorphic to $d_T$ by marked full faithfulness, so equality after applying $L$ and precomposing with $L D_\chi$ implies equality before that precomposition. This proves FF.

Here are the details for an invertible unit, so no strictification of $p$ is required. Write $Ly=\chi:x_0\to T$, $\eta_y=(i:x\simeq x_0,j:b\simeq pT,\lambda:jf\cong p\chi\,pi)$. Use $D_v=(v\chi,1,1)\eta_y$, $v$ over $1_{pT}$. Use $d_Y=L i_Y$ with source identified by $\eta_{i_Y}$, that is, precompose its arrow by the source equivalence of this unit. In the comparison square to $L i_Y$ the lower side is $i_{Y,0}v\chi$ and the upper side is $d_Yv$. Its $R$-image is identified with $\eta_{i_Y}D_v$ by the unit square. Compare via this identification and unit naturality. The comparison's lower edge is the source identification, which can be absorbed into the filler. The displayed equations then hold after whiskering by $i$ and the indicated source identifications, which are cancellable. In the factorization insert $\eta_{i_T}^{-1}\eta_{i_T}$ between factors if transporting to the selected objects. The same argument works with invertible triangle constraints. Equivalently perform each bijection in the fibre with specified image isomorphism. When $pv=pw=1$ strictly, cancellation of $pd_Y$, an equivalence, gives exactly the identity base cell.

In fact FF works over any fixed $k$, and with a prescribed cell $\beta:pv\to pw$. Use $(v\chi,pv,1)$ and $(m,\beta)$ with $pm=\beta\,p\chi$ in whiskering notation. On the factored side use $(b,\beta)$. Every comparison above still has its indicated image, and cancellation gives $pb=\beta$. Together with essential surjectivity from the marked comparison against $z$ with lower side identity, this proves the **full** hom pullback of §2, now in categories. For essential surjectivity with general unit use lower side $1_{x_0}$ and the prescribed base square composed with $\eta_y$.

### Coherence of the counits

At $z$ let $P$ be the marked counit, viewed in the lax hom over the same comma arrow as $Q=\varepsilon_z$. Write their upper edges $w,v$ and fillers $a,d$ respectively, identifying their lower sides and base data. The hom unit gives $b:w\to v$ with $d(b\chi)=a$. Then $s=(b\chi)a^{-1}$ splits $d$. Lift $sd$ by FF to an endomorphism of $v$ over the identity. This gives an endomorphism of $Q$ over the identity since $dsd=d$. Locality of $Q$ forces that endomorphism to be the identity, so $sd=1$. Now $Q$ is pseudo and the marked comparison gives $P\cong Q$ over the identity. This is the unit comparison by locality. These isomorphisms form a modification on the marked domain. Indeed the two pastings at a marked square have the same $R$-image and common local target $\varepsilon_{z'}L(rV)$, after the unit identifications. This proves the last clause, including naturality.

## 4. Recognizing the strong comparison

Call a 2-cell of $E$ cartesian when it is cartesian for the ordinary functor on the appropriate hom category. For an ordinary functor this means unique factorization through the cell with any specified compatible image. First take $\chi=1_x$, allowed by the equivalence with the chosen lift of the identity. Given $z:x\to Y$ and $\alpha:k\to pz$, the local square $\Phi(1,k,\alpha)$ has filler $d:v\to z$ above $\alpha$. Locality against $(1,w,m)$ with prescribed comparison $(1,\beta)$ says exactly that $m$ factors uniquely through $d$ over $\beta$ whenever $pm=\alpha\beta$. Thus in the normalized case these hom functors are fibrations. For this assertion with strict base arrows one can pass from the chosen identity lift to $1_x$ over the identity using the marked counit at $1_x$ and its inverse over the identity from $L i_x$. The latter is the square with sides $1,d_x$. Their composites compare to identities over identities.

With a general invertible unit the existence assertion here and below is up to the specified endpoint isomorphisms. More precisely the upper side $v$ comes with $pv\cong k$, and the lower side with an isomorphism to $1_x$, which we absorb into $d$. The resulting cell is cartesian over the composite $pv\cong k\to pz$. Indeed take any $\beta:pw\to pv$ in the same test of locality, transporting the comparison by the lower-side identification. The unique factor has image exactly $\beta$. This provides cartesian lifts with identified source image. It does not assert strict isofibration of the hom functors. Stability arguments use the same transport. A cartesian lift over an isomorphic input is compared by the unique map over that isomorphism, invertible by applying the test to its inverse.

The chosen fillers stay cartesian after either whiskering. Precompose the square by the identity-filler square between identities coming from a map into $x$. It is, up to the unit comparisons, $L$ of its image by the marked equivalence. Postcompose by $(1,k',1):z\to k'z$. Naturality of the counit here is invertible by §3, so the result again belongs to the image of $\Phi$. This proves the assertion since cartesian lifts of the same arrow at the same target are isomorphic. In particular a lift with lower side $u$ out of an identity has cartesian filler, by postcomposition from the lift into $zu$ using $(u,1,1):zu\to z$.

For general selected $\chi$ a square is local **iff its filler is cartesian**. Sufficiency follows by factoring $(zs)d_V$ through the proposed filler over the specified base cell whiskered by $p\chi$, then applying the full hom pullback of §3 to lift the result to the upper side. For necessity, take a cartesian lift at $zu$ over the prescribed base filler and use that pullback to present its source as $v\chi$ with the specified $pv$, up to the specified isomorphisms. This produces a local square over the same data. Two local squares over isomorphic data are uniquely isomorphic over that isomorphism. This proof is about universal properties, with no cancellation of a possibly nonmonic 2-cell.

Consequently $L$ takes *every* comma arrow to a square with cartesian filler, since $\varepsilon L$ is the identity up to the triangles. These are exactly the distinguished squares between selected arrows. For two choices $L,L'$, compare them by $\varepsilon L'$ with the units inserted. The components are equivalences by the marked property. At each arrow the naturality cell is invertible because the square of $L'$ transported along the component equivalence is local by the criterion just proved. The unit of $R\dashv\Phi$ is invertible there. Thus the comparison is a pseudonatural equivalence. The same proof for a functor over the base shows that preservation of cocartesian arrows and cartesian 2-cells suffices for strength. It is necessary too. Test on the selected arrows and the distinguished squares between identities. Every cartesian $d:v\to z$ is the filler of such a square with sides $z,v$ from $1_x$ to $1_Y$. This square is isomorphic to the selected lift of its image by locality. This also explains why restricting $r$ to **all** squares between selected arrows tests the wrong property.

For $S=a\downarrow C$, the calculation of §2 works verbatim with directed fillers. A 2-cell $b:(k,\theta)\to(l,\psi)$ satisfies $\theta=\psi(bx)$. The hom projection is a discrete fibration and **every** such cell is cartesian. The canonical $h$ is the upper endpoint of $L(e!,\phi)$. At a slice arrow $(k,\theta):x\to y$ write
$$
 c_k:h(k,\theta)\chi_x\longrightarrow\chi_y
$$
for the square filler. It is cartesian over $\theta$. It is invertible for invertible $\theta$, so by the hom pullback and cancellation $h$ preserves cocartesian arrows. Also
$$
 c_l\,(h(b)\chi_x)=c_k .
$$
Cartesian arrows of an ordinary fibration cancel on this side by their factorization property. Hence $h(b)\chi_x$ is cartesian. The hom pullback reflects cartesianness here. Explicitly, given a factorization problem for $h(b)$, whisker by $\chi_x$, solve there with the prescribed whiskered base cell and lift the answer uniquely by FF with prescribed image. Faithfulness with prescribed image verifies the equation. Thus $h$ is strong. At $\iota$ its lift is equivalent to the identity. This proves the non-posetal step independently of any claim that two opposite cells are inverse. Only marked naturality, functoriality on modifications and transport by equivalences have been used to obtain invertibilities.

## 5. The precise Yoneda statement in the directed model

At points the cocartesian arrows of $S$ are exactly those with invertible $\theta$, by the counit computation. For $W$-families the **marked** image consists exactly of pseudonatural families with pointwise invertible $\theta$. Indeed these conditions allow application of the marked counit, whose comparison has identity naturality and equivalence components. The **lax** image for this projection consists of all families with pointwise invertible $\theta$, by the same computation. To see the difference take $C=D^2$, $a=0$, and $W=I$ selecting the vertical arrow $(1,\alpha)$ in $S$ for the generating $\alpha:f\to g$. Restrict $t$ along $W$. Its filler in $C$ is the identity modification, but its naturality in $S$ projects to $\alpha$. It cannot belong to the marked image even up to equivalence. Equivalence of lax transformations by an invertible modification preserves pseudonaturality.

For strong $h,h'$ and $\rho:h\iota\to h'\iota$ vertical, choose at $x$ the pseudo square
$$
 K_x=(\rho,\kappa_x,d_x:\kappa_x ht_x\cong h't_x\rho)
$$
over $(\rho,1,1)$. Such squares exist by the marked equivalence. In the normalized case a strict representative over $(\rho,1,1)$ can be obtained by transporting the chosen source to $ht_x$ using the marked counit and a pseudo inverse over the identity. For this last transport one needs a representative of the inverse over the identity. The strict hom fibration just proved lifts its base isomorphism, and changing the lower edge by an isomorphism is absorbed into the filler. With a general unit retain the boundary identifications. They can be chosen with $\kappa_\iota=\rho$, $d_\iota=1$. For $k:x\to y$ let $U_k,U'_k$ be the squares of $ht,h't$ along $k$. They are local by strength since $t$ is the family $L_\pi(\iota!,\phi)$. The desired naturality is the unique modification
$$
 U'_k K_x\longrightarrow K_y U_k
$$
over the identity of their common image. Its target is local by the cartesian-filler criterion. Its source is local too, by whiskering stability and invertibility of the filler of $K_x$, so the modification is an isomorphism. This gives precisely $h'k\,\kappa_x\to\kappa_y hk$. For identities, composites, and 2-cells the two pastings into the same local target have the same prescribed image. This proves all three axioms, including compatibility of the $d_x$. At $t_x$ both squares are pseudo and the modification is invertible. With the normalization at $\iota$ its upper component is $d_x^{-1}$, by the modification equation. Thus the square is the inverse of actual naturality there. Conversely any transformation pseudo at $t$ supplies these $K_x$ by inverse naturality. The modification equation for $k$ follows from its axiom at the slice 2-cell $kt_x\to t_y$.

For $m:\rho\to\rho'$ over the identity take the unique modifications $K_x\to K'_x$ over $(m,1)$. Their compatibility follows by the same locality at $K'_y U_k$. Every modification restricting to $m$ has these components by its axiom at $t_x$. Thus evaluation gives an equivalence of categories on the indicated transformations and **all** their vertical modifications. It reflects equivalences by lifting the inverse and comparing composites. This is the entire nontrivial range of the 3-dimensional model. It also proves uniqueness of the comparison up to the specified boundary, without inverting interchange between two arbitrary directed factors.

## 6. Scope of the formal hypotheses

For strict internal versions the exact condition for the two representability prescriptions to coexist is the collapse in §1, given the lax cotensors. For a directed theory use different objects of families as in §5. The pointwise proof uses that a pseudonatural transformation with equivalence components is an equivalence. Component quasi-inverses acquire their pseudonaturality isomorphisms by conjugating the inverse squares with the units and counits. The equations follow by cancelling those equivalences. An abstract ambient category without such a detection principle cannot simply import this pointwise step. No conclusion about arbitrary higher transfor dimensions follows just by calling a 3-category a truncation. The higher argument uses additional structure and is given separately.


# Researcher Response 2: the hom-wise axiom in higher categories (Q2)

## 1. Answer and conventions

Use the actual arrow objects $B=\mathrm{Fun}^{\mathrm{oplax}}(I,E)$ and $B_m=\mathrm{Fun}(I,E)$, classified by $W\otimes I$ and $W\times I$ respectively. Use their base changes $A,A_m$ along $p$ at the source. Take the hom-wise condition literally at full height. On each hom the comparison $R$ has a right adjoint with invertible counit, i.e. the induced maps **into** values of that right adjoint are equivalences of mapping $(\infty,\omega)$-categories. The outside counit is lax. On the marked part it is strong. Equations on boundaries mean homotopy fibres. A recursive tower of weaker lax units in place of the hom adjunction would be a different definition. The prompt defines the hom adjunction explicitly only in dimension three, where its two hom objects are ordinary categories. Concretely for $y:W\to A$ and $z:W\to B$ we use

$$
 R:\mathrm{Fun}^{\mathrm{lax}}(W,B)(Ly,z)\to\mathrm{Fun}^{\mathrm{lax}}(W,A)(y,rz),\qquad V\mapsto rV\,\eta_y,\quad \Phi(Z)=\varepsilon_z LZ.
$$

**Result.** With this convention CF-L is the class of cocartesian fibrations with **$(\infty,2)$-categorical fibres**, or equivalently cocartesian fibrations in which all cells in dimensions at least three are distinguished. The condition is relative. The base need have no dimension bound. In particular the unrestricted straightening class is strictly larger. Adding a conjunct to CF-L cannot give it. Keep the marked 1-lifts and require the alternating hom lifting conditions below in place of the unrestricted hom adjunction. Equivalently use the comparison on the distinguished subcategory, marking mixed cells in every degree.

Here and below “distinguished” for a cocartesian fibration means cocartesian in odd degrees and cartesian in even degrees, recursively in homs, stable under whiskering. More precisely take the cocartesian cells of the even-opposite map and undo the duality. A cell above an equivalence is distinguished exactly when it is an equivalence. A fibre means the pullback over an object. We justify the fibre formulation in §5, since vertical cells in homs can initially have nonvertical boundaries.

References and conventions for the proof:

* Gepner–Heine, *Fibrations in Oriented Category Theory*, <https://arxiv.org/pdf/2607.18418>, §§2.2–2.3, Corollaries 2.3.23–24 for the hom formulas, 3.1.7 and 3.2.11 for the marked comparison, Definitions 3.2.2–9 and Proposition 3.2.12 for the recursive description, Propositions 4.3.7–9 and Corollary **4.3.15** for the distinguished comparison. Theorem 4.3.14 itself uses the anticocartesian convention. We use the even dual. On a cylinder $D^n\otimes I$ the distinguished test concerns the mixed $(n+1)$-cell, with the corresponding boundary tests.
* Loubaton, *Categorical Theory of (∞, ω)-Categories*, <https://arxiv.org/pdf/2406.05425>, Definition 3.1.1.15, Definition 3.2.2.15, Theorem 3.2.2.24(5) and its dual, and Theorem 4.1.4.2 with Corollary 4.1.4.3. His formulation uses marked left cartesian fibrations over the fully marked base. It is the fully marked corollary that has the cartesian functor object. To compare directly, his left cancellability is the 1-cocartesian hom pullback. Clause (5) gives marked lifts from a source and the dual condition on homs. Markings are stable under composition and lower whiskering by Definition 3.1.1.15. The marked lifts exhaust the universal ones, since two lifts with the same input and universal property are equivalent over that input. Conversely mark the distinguished cells. They have these closure properties and contractible spaces of lifts by the hom pullbacks, at each degree. Apply the alternating globe criterion of Theorem 3.2.2.24, with the sides as fixed by (5) and its dual. This compares the classes directly in complete Segal $\Theta$-spaces. The comparison uses inductive completeness throughout.
* All hom and pullback formulas are derived. We use complete Segal objects, so equivalences can be tested on the spaces of globes with prescribed boundaries. Testing all iterated homs on their cores suffices by the Segal condition. Write $M(x,y)$ for a mapping higher category and $M^\simeq$ for the core.

## 2. Two calculations with oriented arrows

Write $O(M)=\mathrm{Fun}^{\mathrm{oplax}}(I,M)$, $\operatorname{Out}_M(x)$ for its source fibre, $\operatorname{In}_M(y)$ for its target fibre. The hom between $f:x\to y$ and $g:x'\to y'$ in $O(M)$ has objects
$$
 (u:x\to x',v:y\to y',d:vf\to gu).
$$
It is the oriented pullback with first leg $v\mapsto vf$ and second leg $u\mapsto gu$. Between this object and $(u',v',d')$ the hom has objects
$$
 (s:u\to u',t:v\to v',\quad (gs)d\longrightarrow d'(tf)).
 \tag{1}
$$
This is again the oriented pullback, now with first variable $s$, second variable $t$. These descriptions specify the **whole** hom by the oriented pullback formula, including its action on parameters. Thus
$$
 \operatorname{In}_M(y)(d,1_y)\simeq
 \operatorname{Out}_{M(x,y)}(d),\qquad
 \operatorname{Out}_M(x)(1_x,d)\simeq
 \operatorname{In}_{M(x,y)}(d).
 \tag{2}
$$
In particular the first formula gives arrows **out of** $d$.

Here is a useful criterion for $P\to N$. If for every $d$ the map
$$
 \operatorname{Out}_P(d)\longrightarrow\operatorname{Out}_N(pd)
 \tag{3}
$$
is an equivalence, the map is a cocartesian fibration with every positive cell distinguished. Exchange Out and In for its cartesian dual. Conversely the stated fibration gives (3) by the distinguished comparison. In fact it gives the variable-source version
$$
 O(P)\simeq P\times_N O(N)
 \tag{4}
$$
at the source, since then the entire arrow category is distinguished.

Here are details of the forward implication to avoid assuming that fibrewise equivalences over a directed base are automatically equivalences. Taking cores in (3) gives contractible spaces of lifts of arrows with source fixed and target free. By (2) this repeats with alternating ends in every iterated hom. Call these the alternating lifting tests. For two maps over the same base passing the tests in the same variance, a map between them inducing an equivalence of cores is an equivalence. Indeed at a fixed source the cores of outgoing arrows are both equivalent to the same space of base arrows. Take fibres at the other endpoint using the equivalence of object cores. This gives the assertion on cores of homs, and induction repeats it at every depth. The argument starting at a target is identical. These tests are stable by pullback, since taking homs and cores preserves pullbacks.

For any $f:x\to y$ the map
$$
 P(y,z)\to N(py,pz)\times_{N(px,pz)}P(x,z)
$$
is an equivalence on cores. To see this fix a base arrow $k:py\to pz$. Composition with $f$ maps the contractible space of lifts out of $y$ over $k$ to the contractible space of lifts out of $x$ over $kpf$, over the same space of possible targets over $pz$. Take the fibre at $z$. Both sides of the display pass the alternating tests starting at a target, hence the display is an equivalence. Repeat in each hom, reversing the calculation at a target. Thus every cell has the required universal property. Whiskering stability follows since every cell qualifies. This proves the criterion.

## 3. Necessity

The marked adjunction gives 1-cocartesian lifts by the cartesian arrow comparison. In particular $1_x$ may be substituted for its chosen lift. Say $V$ is local for $R$ when
$$
 \operatorname{Mor}(U,V)\longrightarrow \operatorname{Mor}(RU,RV)
 \tag{5}
$$
is an equivalence for all $U$. These are precisely the essential image of the hom right adjoint. This follows by comparing the unit at $V$ with the identity using (5) and then using (5) into the reflected object. It works also when the counit is an equivalence. The same observation implies that the full category of local objects maps equivalently onto the base of $R$.

Fix $x,Y$ and put $M=E(x,Y)$, $N=X(px,pY)$. Take the hom comparison from $1_x$ to $z:x\to Y$, fixing the lower side at $1_x$ and its comparisons at the identity. This gives
$$
 U_z:\operatorname{In}_M(z)\longrightarrow\operatorname{In}_N(pz).
$$
Indeed $R$ retains the lower side, so (5) restricts by pullback to that fibre and the right adjoint takes values there over its specified lower side. The identity of $z$ is local by compatibility with the marked counit. Apply (5) into this identity and use (2). For every $v,z$ and $d:v\to z$ we get
$$
 \operatorname{Out}_{M(v,z)}(d)\simeq
 \operatorname{Out}_{N(pv,pz)}(pd).
 \tag{6}
$$
By §2 the maps of second homs are cocartesian fibrations with every positive cell distinguished. In particular **every 3-cell over an identity is invertible**, and the same is true higher up.

For $\alpha:k\to pz$ take the local lift $d:v\to z$ under $U_z$. It is cartesian for $M\to N$. Indeed apply (5) from any $m:w\to z$ to $d$. Over a base comparison $b:pw\to k$, $pm\simeq\alpha b$ with invertible triangle, the lifts consist of $t:w\to v$ over $b$ and $m\to dt$ over that triangle. This last cell is invertible by (6). Thus the space of factorizations with the given identification is contractible. This is exactly the pullback on cores for
$$
 M(w,v)\to N(pw,pv)\times_{N(pw,pz)}M(w,z).
$$
Both sides pass the tests of §2 by (6), so it is an equivalence in all degrees.

Stability under whiskering also follows from the actual counit, a point worth checking. A local lift into $z$ has the form $\varepsilon_z L Z$. Postcomposition by a pseudo square $V:z\to z'$ gives $\varepsilon_{z'}L(rV\,Z)$ by marked naturality. In particular this applies to $(1,k',1):z\to k'z$. Precomposition by a pseudo square between identity arrows amounts to precomposition by $L$ of its image, by the marked equivalence. For prewhiskering by $j:x'\to x$ the resulting square has lower side $j$ and target $z$. Locality at fixed lower side $j$ is the same In calculation with endpoint $zj$. Hence its filler is cartesian. Uniqueness of cartesian lifts transports these conclusions to all cartesian 2-cells. In dimensions at least three stability is automatic. This proves the recursive fibration criterion and the asserted additional restriction.

## 4. Sufficiency, including all parameters

Suppose $p$ is cocartesian and every cell of degree at least three is distinguished. Let $B_d\subset B$ be the distinguished arrow category. Its objects are cocartesian arrows, its arrows have cartesian square filler, and above that there is no further restriction apart from boundaries. We have $r:B_d\simeq A$ by the distinguished comparison. Choose its inverse $L$. On $A_m$ use the marked comparison. The marked choice maps into $B_d$ since all mixed cells there are equivalences, so the two choices agree over $A_m$ by the equivalence. In particular the marked counit is available.

First let $f=L y$ and $g$ be arbitrary. In $B(f,g)$ every square $P=(u',v',d')$ with cartesian $d'$ is local. To check (5), use (1) for the hom from $(u,v,d)$. Put $Q=E(x,y')(vf,gu')$ with $x$ the source of $f$ and $y'$ the target of $g$, and $Q_0$ its base counterpart. The second leg
$$
 E(y,y')(v,v')\to Q,\qquad t\mapsto d'(tf)
$$
is a pullback of the corresponding base leg. This is the pasted hom pullback for $f$ and cartesian pullback for $d'$. The first variable $s$ is retained by $R$. The intervening arrow out of $(gs)d$ lifts by (4) for $Q\to Q_0$. Substituting these two pullbacks into (1) proves (5) as an equivalence of categories. Every base square lifts this way. First take the cartesian lift at $gu'$ of the base filler, then use the hom pullback for $f$ to present its source as $v'f$ with the specified image. This also proves that local squares are exactly those with cartesian filler. They are stable by precomposition with $L$ of an arrow, by whiskering and composition of cartesian cells.

Here is the coherence argument that promotes the calculation at points to a single lax counit and all hom adjunctions. Form
$$
 H=(A\times B)\times_{B\times B}O(B),\qquad
 D=(A\times B)\times_{A\times A}O(A)
$$
using endpoints $(L,1)$ and $(1,r)$ respectively. The map $F:H\to D$ applies $r$ to the connecting arrow. An object of $H$ is $(y,g,V:Ly\to g)$. Let $J$ be the full subcategory on local $V$. For **any** $V$ and local $P$ the induced map on homs in $H,D$ is an equivalence. Indeed over varying sides $b:y\to y'$, $c:g\to g'$ the mixed datum is
$$
 cV\longrightarrow P Lb.
$$
For precision about varying $b,c$, put $K=B(Ly,g')$ and $K_0=A(y,rg')$. The full local subcategory $K_{\mathrm{loc}}\to K_0$ is an equivalence by the preceding paragraph. The functor $K\to K_0$ has a fully faithful **strong** right adjoint by (5), inverse on that subcategory. The arrow object $O(K)$ restricted at its target to $K_{\mathrm{loc}}$ therefore pulls back from $O(K_0)$ along its source and the target identification. One proof of this last assertion is to test maps $T\otimes I\to K$. For a specified starting diagram and local ending diagram, transposition identifies them with lax transformations in $\mathrm{Fun}^{\mathrm{lax}}(T,K)$. The strong adjunction acts on this functor category by postcomposition, giving the equivalence on these mapping spaces.

A strong unit or counit acts by using $(T\otimes U)\times I$ and the canonical projection from $T\otimes(U\times I)$ to it. Triangles are preserved by functoriality. This proves the pullback by Yoneda. Apply it to the two legs $cV,PLb$ of the oriented pullback, the latter local. This proves the asserted hom equivalence without treating pointwise equivalence of fibres as sufficient.

Hence $J\simeq D$ and $F$ has a fully faithful strong right adjoint $P$ given by this inverse into $H$. These uses of the strong adjunction criterion are just representability of the hom functors, with the comparisons induced by $F$ itself. The adjunction is over $A\times B$ since both functors retain endpoints and the unit corresponds to the identity. More explicitly the hom equivalences commute with endpoint projection, so the unit over the identity and its coherences lift with contractible choice.

Restrict $P$ to $(rg,g,1_{rg})$. Its connecting arrow gives a lax $\varepsilon:Lr\to1$ over the identity. At $L$ the identity is local, hence the triangle there. Over $B_m$ the marked counit is another such diagram of local objects, so $J\simeq D$ compares the two as diagrams. On all of $D$ the formula $\varepsilon_g LZ$ gives the same inverse, since its values are local. Finally apply $\mathrm{Fun}^{\mathrm{lax}}(W,-)$ to this strong adjunction and take fibres at the endpoints. The identification
$$
 \mathrm{Fun}^{\mathrm{lax}}(W,O(B))\simeq
 O(\mathrm{Fun}^{\mathrm{lax}}(W,B))
$$
is currying $W\otimes(-)\otimes I$. Thus the resulting adjunction is exactly the required hom-wise one. Its unit is the naturality cell of $\varepsilon$ at $V$ with the triangles inserted. Both that cell and the unit map to the identity into the same local target, so the hom equivalence identifies them coherently. This proves sufficiency.

## 5. Fibres and separating examples

For a cocartesian fibration, $E(x,Y)_f\simeq E_{pY}(f_!x,Y)$ by a 1-lift. For $v,z:x\to Y$ and $\alpha:pv\to pz$, the fibre of $E(x,Y)(v,z)$ over $\alpha$ is the hom from $v$ to $\alpha^*z$ in $E(x,Y)_{pv}$, by a cartesian 2-lift. Thus if the object fibres have dimension at most two, the second hom maps have space fibres. A cocartesian fibration with space fibres has all arrows distinguished, by factoring through a lift and a vertical equivalence. Its hom maps also have space fibres by the first formula (dually for a cartesian fibration). Iteration gives the claim in every degree. Conversely, all distinguished above dimension two implies all cells there in an object fibre are equivalences.

Take $E=D^3\to1$. It is a cocartesian fibration, and the distinguished comparison is an equivalence. Write its generator as $m:d\to d'$ with $d,d':v\to z$. At the identity source lift the marked counit forces the square $(1,z,1)$ into $z$ to be local. From $(1,v,d)$ to it over the identity the hom is $\operatorname{Out}_{[1]}(0)=[1]$, with objects $(d,1)$ and $(d',m)$. Its map to a point is not an equivalence. This counterexample already works if the hom adjunction is tested on ordinary homotopy categories retaining parallel 3-cells modulo **invertible** higher comparison.

Conversely $D^2\to1$ satisfies CF-L but the comparison on the **full** subcategory of $B$ on cocartesian arrows fails. Between identity arrows it forgets the choice $v\to u$ over $u$. At the upper endpoint of the walking hom interval the fibre is $[1]$. Thus neither meaning of “restrict to cocartesian arrows” gives CF-L. In the distinguished meaning it gives precisely ordinary straightening. For CF-L add the fibre bound to that comparison. In particular the marked 1-comparison alone has no hom-fibration clause.

## 6. Yoneda and the two directions of transfor

Let $S=a\downarrow C$. It is the free cocartesian fibration $\operatorname{Env}(a)$ of Gepner–Heine, *Fibrations*, §4.5, especially Proposition 4.5.4 and Theorem 4.5.6. Its fibre at $c$ is $C(a,c)$ by the fixed-endpoint arrow formula. Consequently **DJ as a package fails**. Already $C=D^4$, $a$ its source, gives the fibre $D^3$. The projection satisfies CF-L exactly when every $C(a,c)$ has dimension at most two. For all $a$ this says that $C$ has dimension at most three. Even then the marked generalized-element statement needs the qualification in §5 of **What the two cotensors imply**. For example restrict the radial family to the vertical arrow $(1,\alpha)$ over the walking $\alpha:f\to g$ of $D^2$. Its filler is an identity but its naturality projects to $\alpha$, so the family is not strong. In general the marked image consists of strong families of pointwise cocartesian arrows, by the marked comparison and its strong counit. At a point in the slice this means precisely an invertible filler. Indeed the canonical lift is composition with the base arrow, and its vertical factor is the filler in the fibre $C(a,c)$.

There is a useful positive answer for the other two clauses. For a target satisfying CF-L, evaluation at $\iota$ gives
$$
 \mathrm{Fun}^{\mathrm{cocart}}_C(S,E)\simeq E_a
 \tag{7}
$$
with cartesian functor objects by Theorem 4.5.6. Here maps preserve distinguished cells at **all** heights. Where both projections satisfy CF-L this is just strength. Indeed $L$ exhibits the distinguished arrow category over the whole comma. An equivalence of the two lift functors carries one such diagram to the other. Conversely preservation gives the comparison by inversion of $r$ there. To detect preservation of 2-cells, present any cartesian 2-cell as a square between identities. Degrees three and above in the target are automatic. This also proves independence of the lift functor, since every CF-L lift factors through $B_d$ by §§3–4. Explicitly $LZ$ is local by the triangle, hence has cartesian filler by §4. The comparison is thus between inverses to the same equivalence.

The section in (7) can be taken to be $tL(e!,\phi)$, where $t$ now denotes target evaluation. Here is a direct check. Write $\chi_x:e\to hx$ for the chosen lift. The square at $(k,\theta):x\to y$ has cartesian filler $c_k:h(k,\theta)\chi_x\to\chi_y$ over $\theta$. If $\theta$ is invertible this identifies the composite with $\chi_y$. Both $\chi_x$ and $\chi_y$ are cocartesian, so cancellation by pasting their hom pullbacks proves preservation. A 2-cell in $S$ over $b:k\to l$ from $(k,\theta)$ to $(l,\psi)$ has mixed comparison $\theta\to\psi(bx)$ by (1). It is cartesian exactly when this comparison is an equivalence. Indeed the hom projection is the pullback of source evaluation on the target slice of $C(a,c')$ along $k\mapsto kx$. The lift at $\psi$ is precomposition by $bx$ with identity comparison. Its cartesian property follows from (1) by pasting, and comparison with that lift is the stated vertical factor. The section sends this triangle to $c_k\simeq c_l(h(b)\chi_x)$ by (1). To see the invertibility explicitly, its mixed 3-cell in $E$ projects to the given equivalence, and every 3-cell is distinguished. Cartesian cancellation and the hom pullback for $\chi_x$ now show its image is cartesian. In that pullback the projection of the pair to the base has cartesian arrows detected on the $E$ side, since it is a base change of a cartesian fibration. Higher preservation is automatic. Thus the section is strong whenever strength is defined, and is the distinguished extension even if $S$ is outside CF-L.

### Why (7) also computes the requested cells

We give the change-of-enrichment detail, since (7) alone would not justify a conclusion about lax transformations.

For $p$ as above, in the functor category of **vertical** transformations of $U$-diagrams over a fixed diagram to $X$, the strong hom between two lifts is the full subcategory of the lax hom on transformations pseudo on every arrow of $U$. The same holds with oplax in place of lax. In particular all higher vertical cells between these transformations are included.

Here is a proof. More generally assume all cells over equivalences in degrees $>d$ are equivalences, and the same condition on iterated homs with the bound decreased by one, for $d=0,1,2$. The vertical functor category has dimension at most $d$. For $d\le1$ the strong and either directed version agree. Test first on disks, using that restriction to a colimit of shapes gives a limit in all three versions. It suffices to use disks and then their globular sums and density. For a point this is the fibre assertion. For a suspension $U=\Sigma V$ the vertical hom between diagrams $F,G$ is the oriented pullback of the two endpoint homs in the fibres over
$$
 K=\mathrm{Fun}^{\mathrm{lax}}(V,E(F0,G1))_{H},
$$
where $H$ is the fixed diagram of base homs. The legs are the two whiskerings of the endpoint components. This follows by taking the fibre at the identity in the suspension formula of Gepner–Heine, *Oriented Category Theory*, <https://arxiv.org/pdf/2510.10504>, Corollary 4.1.2, Proposition 4.1.6 and Corollary 4.1.7. For the strong version use the ordinary pullback and strong $K$, and for the opposite direction the opposite orientation.

By induction on the disk dimension $K$ agrees with its strong version and has dimension at most $\max(d-1,0)$. For $d=0$ the endpoint vertical categories are spaces, as is $K$, and all transformations are equivalences (the strong comparison gives objectwise detection). For $d=1$ the oriented pullback over a space is an ordinary pullback of spaces. For $d=2$ the oriented pullback is an $(\infty,1)$-category. Its full subcategory on equivalences in the connecting arrow of $K$ is the ordinary pullback, since the higher squares in $K$ commute up to equivalence. Equivalences in the strong $K$ are tested at objects of $V$, giving exactly the pseudo test on arrows crossing the suspension. This argument passes to limits, since compatible lifts through full subcategories are determined by their object condition. It proves the assertion for arbitrary $U$ and all heights.

For strong $h,h':S\to E$ let $t_x:\iota\to x$ be the radial arrows. Suppose a vertical lax $\kappa$ is pseudo on these arrows. For any $k:x\to y$ there is a cartesian 2-cell $b:kt_x\to t_y$ over its filler, with identity mixed comparison. Apply naturality of $\kappa$ to $b$. The resulting 3-cell is over an equivalence, hence invertible. It identifies the paste of $h'b$ with the invertible radial comparison with the paste of the comparison at $kt_x$ followed by $hb$ whiskered by $\kappa_y$. Both whiskerings of the images of $b$ are cartesian. Cancellation therefore makes the comparison at $kt_x$ cartesian, hence invertible since vertical. This is the comparison at $k$ whiskered by $ht_x$, up to an invertible factor. The hom pullback for $ht_x$ reflects equivalences with fixed base, so $\kappa$ is pseudo at $k$. For oplax the same cancellation works with the other functor. The paste beginning with the comparison at $kt_x$ ends in $h'b$ whiskered on the right, and the other paste ends in the invertible comparison at $t_y$. In either case it is the **last** cartesian factor that cancels.

Thus for the requested **lax** orientation, being pseudo against the contraction, being pseudo on its components, and belonging to the strong hom agree. Necessity follows by evaluation at points and sufficiency by the preceding argument and the strong square. Formula (7) now gives existence and contractible choices with prescribed boundaries at every height and reflection of equivalences. This uses neither an interchange inverse at two arbitrary directed factors nor an assumption that every lax map into a marked cotensor exists.

### What the oplax straightening formula says

Gepner–Heine, *Colimits in Oriented Category Theory*, <https://arxiv.org/pdf/2608.02592>, Corollaries 1.8.4 and 4.4.3, gives the **left** morphism object with $D^n\otimes F$ on total categories. The fibration paper, Proposition 5.1.4, specifies a map of fibrations into $\mathrm{Fun}^{\mathrm{lax}}(D^n,E)$ over the corresponding base diagram. Thus an $n$-parameter cell preserves distinguished cells including the mixed tests. Over a fixed base, positive mixed cells have degenerate image and must be equivalences wherever the input is distinguished. For a CF-L target only mixed degree two imposes a new test, once all parameter faces are included. It asks for pseudonaturality on cocartesian arrows, with distinguished endpoint functors. This is also sufficient by the mixed-cell description of cells in functor fibrations (the even dual of the cube and disk criterion in §4.2). No extra choice of higher cleavage is present.

On the representable source the oplax test also reduces to (7), by a different argument. Curry the parameter as above and pull back along the constant-diagram map of the base. This is a cocartesian fibration by Corollary 4.2.7(1). Its fibre at $a$ is $\mathrm{Fun}^{\mathrm{lax}}(D^n,E_a)$. Apply Theorem 4.5.6 and take cores. The result is $\operatorname{Map}(D^n,E_a)$ naturally in the parameter. This computes exactly the oplax distinguished cells by evaluation. Strong cells map to these cells by projection to the product, and evaluation commutes with that map. Thus on the representable both directions give the same answer through the strong cells. This gives a second proof for the oplax orientation.

On general sources the two directions genuinely differ. Over the point take the source $I$ and target $D^2=(f\Rightarrow g:0\to1)$. The maps selecting $f,g$ preserve distinguished cells. With endpoint components identities there is an oplax transformation from the first to the second, and no lax one since it would require $g\Rightarrow f$. The endpoint components are forced. The only distinguished arrows of $I$ over the point are identities. Thus even existence between these fixed maps differs. The data of CF-L specify objects and strong maps. They cannot turn the right-hand cylinder into the left-hand one on unmarked fibre arrows.


# Researcher Response 3: which descent gives a total object? (Q3)

Question 3 has an affirmative answer with full lax descent on the indicated maps. There is a short proof for arbitrary shapes. There is also a false version, even on one edge, if “lax” means the directed Gray cocone and one imports descent for **distinguished** functors to justify the total-object claim. The distinction concerns the universal property of maps *out* of a total object.

## 1. A precise statement and proof

Let $J$ be the external indexing shape, for example the free category of the appropriate height on a finite polygraph. Let $S$ be its internal realization. The precise freeness needed is
$$
 S=\operatorname{laxcolim}_J 1.
 \tag{1}
$$
This follows from freeness if that means that maps out of $S$ are coherent $J$-diagrams of points, with the same parameter and cell convention as the constant-point cocones. Indeed that is the representing property on the right. A free object on a polygraph in the enriching category, an object of the enriched category, and a diagram in that category have different types. The listed limits alone do not specify such realizations. In particular a bare 3-category cannot be assumed to contain free objects of unbounded dimension.

Use the cocone direction in which an arrow $f:i\to j$ gives $c_i\to c_j\gamma(f)$. The following are the parts of descent needed at (1).

1. Over the point, families are objects. A coherent diagram $\gamma$ gives descent data over the constant point with these objects and these transports, including its higher cells. These data glue to a CF-L family $P\to S$, with the stated restriction equivalence. Use functorial gluing or an inverse to a descent equivalence for naturality. Constant data at $Z$ correspond to $S\times Z\to S$.
2. In the descent hom **from these data to constant data at $Z$**, maps are the families of maps $c_i:\gamma(i)\to Z$ with the indicated comparison cells along the arrows, and exactly the higher cells of the lax cocone, naturally in $Z$. Restriction gives an equivalence from the hom of maps over $S$ into $S\times Z$. The latter must admit all pairs $(p,u)$ for $u:P\to Z$, with their cells. Equivalently, if a restricted map theory is used, its forgetful map on this hom must give the full mapping object $\mathcal G(P,Z)$.

In the literal formal setting, with the normalized or homotopy conventions of the first analysis, families over the point and product projections have the indicated CF-L structures. For the point use identity lifts and the square filler as the counit naturality. For the product lift by $(f,1)$, applying the identity comparison in the first factor and the point construction in the second. For full descent with arbitrary total-space maps and lax comparisons on unmarked arrows, item 2 is exactly the hom part at a constant target. At a vertex the target fibre is $Z$, at an arrow its transport is $1_Z$ so the comparison is $c_i\to c_j\gamma(f)$, and at a higher generator substituting the constant transport into the descent cell gives the same boundary as the cocone cell. This last identification presupposes the *same* cylinder convention for descent and cocones.

Now, naturally in $Z$,
$$
 \mathcal G(P,Z)
 \simeq \operatorname{Map}_{/S}(P,S\times Z)
 \simeq \operatorname{Desc}_J(\gamma,\Delta Z)
 \simeq \operatorname{Cocone}_{\rm lax}(\gamma,Z).
 \tag{2}
$$
The first map pairs with the projection, the second restricts, and the third reads the cells just listed. A map of cocones and its higher comparisons are treated by the same equivalences. Use mapping spaces if that is the colimit convention, enriched homs if the colimit is enriched. This proves existence of the colimit and identifies it with $P$. The universal cocone corresponds to $1_P$. Its projection to $S$ is the constant-point cocone on the base with the fibre variables forgotten. This follows by taking $u=p$ in (2), so the identification is over the claimed base. The fibres and transports come from item 1. For an arrow of diagrams the induced map on glued families commutes with restriction. Thus precomposition in (2) is the corresponding map on cocones, proving naturality by Yoneda, with the same variance for higher cells. Nothing in the proof uses finiteness or reduction to a graph.

For a fixed gluing in item 1 the **exact** additional condition is the equivalence in (2) from maps out to cocones by restriction, for every $Z$. Necessity follows from the universal property with the specified cocone. In particular only this part of map descent is needed. One does not need descent for every pair of families, universality of all oriented colimits under base change, or a separate induction on cells. If descent is asserted only for existing colimits one still needs (1).

## 2. The edge test

For $F:A\to B$ this is the following explicit test on the gluing $P_F$ over $I$. Let $i,j$ be the fibre inclusions and $d:i\to jF$ the family of transports in the convention at issue. For each $Z$ take
$$
 u\longmapsto (ui,uj,ud).
 \tag{3}
$$
It must give an equivalence onto the comma of $1_{\mathcal G(A,Z)}$ and $F^*:\mathcal G(B,Z)\to\mathcal G(A,Z)$ with precisely the selected square convention on morphisms. At the level of spaces, over fixed $r:A\to Z,s:B\to Z$ this says that maps with these restrictions classify cells $r\to sF$ with their identifications. Under full matching descent this is automatic. Descent for cocartesian-preserving maps to constant families would instead require the comparison along the transport to be invertible. Already for $A=B=1$ and $Z=I$ the identity of $I$ is missed by that restriction.

If a cylinder $A\odot I$ classifies the intended cells and pushouts exist with the intended mapping property, the representing object of the right side is
$$
 (A\odot I)\amalg_{A\odot\{1\}} B .
$$
This follows by mapping the pushout into $Z$ and taking the fibre at the second endpoint. Thus (3) is equivalent to invertibility of the canonical comparison from this pushout to the gluing, including the match of the transport family. This states exactly which comparison is needed when the edge is handled separately.

As a concrete independent check, in ordinary categories the collage has full ends, empty reverse homs and forward homs $B(Fa,b)$. The arrow $1_{Fa}$ is cocartesian by composition, since restriction induces the identity of $B(Fa,b)$. Any cocone extends by sending $v:Fa\to b$ to $s(v)d_a$. The naturality of $d$ gives compatibility with precomposition in $A$, and functoriality of $s$ gives compatibility in $B$. Every forward arrow factors through $1_{Fa}$, forcing this formula, including the square equation for transformations. That proves (3). The same computation with a directed naturality cell would supply a cell between two composites where an identification of them was used.

## 3. The directed edge obstruction

Use the oriented convention in which the cylinder is $A\otimes I$. Take $F=1_I$. The pushout above is the Gray square $I\otimes I$. See Gepner–Heine, *Colimits in Oriented Category Theory*, <https://arxiv.org/pdf/2608.02592>, Theorems 1.8.1 and 4.3.7 for constant diagrams, with tensor order fixed by the cylinder. Write $d_0,d_1$ for the two transport edges and $u_0,u_1$ for the arrows in the two fibres. The forward hom from $(0,0)$ to $(1,1)$ is
$$
 (u_1 d_0\ \longrightarrow\ d_1 u_0)=[1].
$$
The two paths are distinct with one directed comparison. The hom from $(0,1)$ to $(1,1)$ is terminal. Precomposition with $d_0$ includes just the first endpoint. This is not an equivalence, so $d_0$ fails even the marked 1-lift property. Nor is there a different lift from $(0,0)$ with the same transport. Its target must be $(0,1)$ and that edge is unique. Even without prescribing transport a target $(1,1)$ would have no forward factorization to $(0,1)$. The projection is forced by the specified cocone over $I$. Reversing the directed comparison exchanges endpoints and changes none of these conclusions.

Both fibres in this example are ordinary categories. The product $I\times I\to I$ is the CF-L gluing with identity transport, and its comparison from the Gray square identifies the two paths. Test (3) at $Z=I\otimes I$. The universal Gray cocone cannot factor through that product, because its two composites are inequivalent. This is a failure on mapping spaces, prior to any higher uniqueness question.

This example is in the genuine directed model. It cannot be a counterexample to the full descent theorem in §1. It proves that the directed cylinder and that map descent cannot both apply to this diagram. It also cannot serve as a model of the simultaneous representability assumptions of Question 1. Even in the directed model restricted to $(\infty,2)$-categories one has object gluing and descent for distinguished functors along oriented colimits via classification into the corresponding classifier, but this does not identify the maps in (2). More explicitly, restriction of ordinary straightening to fibres of dimension at most two just restricts the classifying objects. On the walking edge the data $I\xrightarrow{1} I$ classify the product. The oriented colimit still has the hom $[1]$ just computed.

For unrestricted higher fibres another premise must be checked even before forming (2). The hom-wise CF-L axiom permits only fibres of dimension at most two by the higher analysis. Already over one vertex $D^3$ cannot be such a fibre. Descent for diagrams of existing CF-L families does not put an arbitrary object into the domain of that descent statement.

Thus the full matching descent reading gives the claimed Grothendieck formula, including the edge, while the Gray-colimit reading in the intended higher model fails. A statement using only the words “descent for CF-L fibrations” without specifying maps, cells, realizations and cylinder does not select between these assertions. The ordinary lax colimit of a constant diagram uses a cartesian product. It and the oriented colimit agree on the constant point, which explains why testing (1) alone cannot settle the question.


## Verification (2026-12-22, thread "Re-derive DJ and its consequences over L", S58)

Checked in-house by the owner thread, by rereading each argument against the prompt's definitions and recomputing the examples. An independent check is requested (below). The integration plan is in `notes/dj-over-l.md` §11.

**Response 1 (Q1).**
- *§1, the cotensor obstruction: correct, and it exposes an error in our prompt, not in the spec.* The prompt said the marked cotensor has "the same 1-cells W → (–)" as the lax one. Read literally, this makes j : [D¹, C]^♮ → [D¹, C] bijective on 1-cells out of every W, hence an isomorphism, and then the identity-sided square with filler d shows that every 3-cell is invertible. The spec's marked cotensor is the partially lax limit with the generating cell marked (chapter 6). Its 1-cells out of W are the maps W ⊗ D¹ → C that send the marked cells to invertible ones, i.e. *pseudo* transformations, which is the researcher's reading of "the actual strict model". So the obstruction does not touch the kernel.
- *§3, the FF lemma: correct.* We had missed this step (`dj-over-l.md` §5.2 item 3 said the marked clause gives (FF) only on invertible cells). The point is that ℓ^♮ is a 2-functor on the *whole* marked comma. Its 2-cells between marked 1-cells are unrestricted, so the comma 2-cell (m, 1) : D_v ⇒ D_w between (vχ, 1_b, 1) and (wχ, 1_b, 1) exists for every m over the identity. Its image under ℓ^♮, conjugated by the marked comparisons j_v, j_w and cancelled along the equivalence d_Y = ℓ(i_Y), lifts m along χ. We checked each step: the comma 2-cell condition reduces to pm = 1; p d_Y = 1 holds because r ℓ = 1; d_Y is an equivalence through the marked counit at 1_Y; and the conjugations commute with precomposition by χ. Faithfulness by the factorisation D_v = D⁰_v D_χ also checks. With §5.2 item 3 (or the response's "coherence of the counits", which is the same argument), **CF-L⁻ ⇒ CF-L holds in strict 2-categories with lax transformations**. This answers our in-house question positively and refutes our expectation that (FF) on non-invertible cells might fail.
- *§4, cartesian-filler criterion and strength of h: correct at the level we checked.* We checked "local ⟺ cartesian filler", using the hom-wise adjunction and FF with a prescribed base cell. We also checked the computation for a ↓ C: c_l (h(b) χ_x) = c_k and cancellation of cartesian cells. This is a complete proof of Theorem 5.1 (DJ-sec_L's h is strongly cocartesian) for strict 2-Cat_lax, with no local posetality. It supersedes our general sketch (§5.1), and the CF-L clause is no longer an extra hypothesis there.
- *§5, families: correct.* We recomputed the example. In 0 ↓ D², restrict the contraction t : ι! ⇒ 1 along W = I picking (1, α) : (1, f) → (1, g). Its components are (f, 1) and (g, 1), with identity fillers. Its naturality cell at (1, α) is the comma 2-cell with base component α, which is not invertible. So the family has invertible filler at every point but is not pseudo, and it is not in the marked image. Spec §9.4's DJ-cocart_L clause "a cell τ into a ↓ C is cocartesian iff Θ_τ is invertible" is false for cells in a non-empty context. The repair is "iff τ is pseudo, i.e. factors through the marked cotensor, and Θ_τ is pointwise invertible".
- *§2 and the strict-fibre example* concern the prompt's literal setting with strict equations over the base. They are correct, and they do not affect the kernel, whose "over" is up to the specified cells.

**Response 2 (Q2).**
- *The full-height reading: correct.* Recomputed for E = D³ → 1, with m : d ⇛ d′ the generating 3-cell. The hom in Fun^oplax(I, E) from (1, v, d) to the counit square (1, z, 1), over the identity, is Out_{M(v,z)}(d) ≅ [1], not a point. So the hom-wise adjunction fails at height 3, although E → 1 is a cocartesian fibration in every sense. Read at full height (Mor(V, ΦZ) ≃ Mor(RV, Z) as (∞,ω)-categories), CF-L is therefore the subclass of cocartesian fibrations whose cells of dimension ≥ 3 are all distinguished, i.e. those with (∞,2)-categorical fibres. In particular π_a : a ↓ C is not CF-L when some C(a, c) has a non-invertible 3-cell (C = D⁴, a its source), so DJ-cocart_L fails at full height. In strict 2-Cat_lax there are no 3-cells, which is why the in-house work (all of it at that height) did not see this.
- *The repair: adopted.* Use Gepner–Heine's cocartesian fibrations: 1-cocartesian lifts (the marked clause) together with the alternating hom conditions ("distinguished" = cocartesian in odd and cartesian in even degrees, recursively, stable under whiskering). Equivalently, r restricted to the distinguished arrow object is an equivalence (2607.18418, Cor. 4.3.15). We checked that this agrees with CF-L whenever fibres are (∞,2) (the response's §4, sufficiency). It also agrees with our 2-dimensional finite checks, where all hom functors are cartesian (`dj-over-l.md` §9.6 (B′)).
- *§6, Yoneda: correct at citation level.* (7) is Gepner–Heine 2607.18418 Thm 4.5.6 (Env(a) = a ↓ C is the free cocartesian fibration). We followed the argument that, for the lax orientation, "pseudo on the radial arrows", "pseudo on components" and "strong" agree, by cancelling the last cartesian factor. The I → D² example (an oplax but no lax transformation between the maps picking f and g) is correct, and it confirms `dj-over-l.md` §9.6 (B′): the two orientations genuinely differ.

**Response 3 (Q3).**
- *The criterion (2)–(3): correct.* It is the Yoneda argument. The total object of a gluing is the lax colimit exactly when maps out of it into constant families are the descent maps with the *same* cylinder as the cocones.
- *The Gray square: correct, and it refutes a kernel rule as read in the intended model.* For the edge diagram 1_I over D¹, the cocartesian fibration with fibres I and identity transport is I × D¹. The Gray collage is I ⊗ I (Gepner–Heine 2608.02592, Thm 4.3.7), whose hom from (0,0) to (1,1) is the walking arrow u₁d₀ → d₁u₀. A map I × D¹ → Z over the pieces has pseudo comparison, so the universal Gray cocone (Z = I ⊗ I) is not in the image of restriction. Spec §9.2's Desc^μ reads the comparison along an unmarked arrow as a Gray (lax) cell, so **DESC₁ at the lax marking of D¹, for all maps of fibrations, is false in Cat_ω** (take u = glue(I, I, 1), u′ = glue(I⊗I, I⊗I, 1) and θ the universal Gray cocone). Theorem G ("the lax colimit is the total space") is false for the same diagram. Both survive when the fibres are groupoids: then A ⊗ D¹ ≃ A × D¹, because x ⊗ y is invertible when either factor is (chapter 3's Gray factor rule). That covers encode–decode, T-graph and T-loc, whose fibres are sets.

**Requested.** An independent check of this verification, especially the two refutations of kernel readings (full-height CF-L, and DESC₁ at lax markings with Gray comparison cells), before the spec repairs are merged.
