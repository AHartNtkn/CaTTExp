# Wanted results, from the literature

**Stage 1 of 2.** This list was written before reading the kernel rules, the checker, or the first list ([wanted-results.md](wanted-results.md)), so that it says what a user of higher category theory would want, not what this kernel is good at. The comparison is in [wanted-results-literature-compared.md](wanted-results-literature-compared.md).

What the author did know while writing: the project's instructions (CaTT-style, no universes, ambient ω-category may be external), and the coordinator's few examples from the first list. So the choice is not perfectly blind. No row was dropped for being hard, or for looking impossible here.

**How to read a row.** *Kind*: D is a definition or construction, T is a theorem. *Source*: where a reader would look it up. A theorem number was checked in the PDF unless the source carries †, which means "standard reference, cited from memory, not opened". A source with no number was found and identified by title and author, but the row's exact place in it was not looked up. **(U)** marks a row whose usual statement needs a universe or a category of all categories; those are collected in section J with the closest form that has none.

## A. Ordinary category theory

| # | Kind | Result | Source |
|---|---|---|---|
| A1 | T | Yoneda lemma: Nat(C(–,c), F) ≅ F(c), natural in both | [Riehl CTC] 2.2.4 |
| A2 | T | Yoneda embedding is fully faithful (**U** for the target) | [Riehl CTC] 2.2.8 |
| A3 | T | Limits and colimits are unique up to a unique isomorphism | [Riehl CTC] 3.1.7 |
| A4 | T | Right adjoints preserve limits; left adjoints preserve colimits | [Riehl CTC] ch. 4; [Bardomiano] 3.8 |
| A5 | T | An equivalence is the same as fully faithful and essentially surjective | [Riehl CTC] 1.5.9; [CCNW] 6.3.3 |
| A6 | T | General adjoint functor theorem (solution-set form) | [Riehl CTC] 4.7.3 |
| A7 | T | Monadicity (Beck) | [Riehl CTC] 5.5.1 |
| A8 | D/T | Eilenberg–Moore and Kleisli categories, and that they are terminal and initial among adjunctions giving the monad | [Riehl CTC] ch. 5; [van der Weide] 5.9, 6.4 |
| A9 | T | Limits, adjunctions and Yoneda are all instances of Kan extension | [Riehl CTC] 6.5.1, 6.5.3, 6.5.6 |
| A10 | T | Density: every presheaf is a colimit of representables | [Riehl CTC] 6.5.9, 6.5.10 |
| A11 | D/T | Ends and coends, with the Fubini theorem | Mac Lane CWM IX† |
| A12 | D/T | Profunctors and their composition by coends; the bicategory Prof | Bénabou†; [Johnson–Yau] 2.1.26 for bimodules |
| A13 | T | Idempotent completion, and its universal property | [CCNW] 13.8 |
| A14 | D/T | Localisation of a category at a class of arrows; calculus of fractions | [CCNW] 3.3, 10.3 |
| A15 | D/T | Factorisation systems, orthogonality, reflective subcategories | [RSS]; agda-unimath `orthogonal-factorization-systems` |
| A16 | T | Small object argument (existence of generated factorisations) | HTT A.1.2†; Riehl, *Categorical Homotopy Theory*† |
| A17 | T | Quillen's Theorem A | [Johnson–Yau] 7.3.1 (bicategories); [CCNW] 8.3.8 |
| A18 | T | Quillen's Theorem B | [CCNW] 9.9.5 |
| A19 | D/T | Regular and exact categories; relations in a regular category form a bicategory | 1Lab `Cat.Regular`, `Cat.Bi.Instances.Relations` |
| A20 | D/T | Free cartesian closed category on a signature, with normalisation | 1Lab `Cat.CartesianClosed.Free` |
| A21 | D | Internal categories in a category with pullbacks | 1Lab `Cat.Internal.Base`; [Johnson–Yau] 6.4.9 |
| A22 | D/T | Displayed categories, and fibrations as displayed categories with lifts | [Ahrens–Lumsdaine] |
| A23 | D/T | The simplex category, and simplicial objects in any category | [CCNW] 11.3 |
| A24 | T | Dold–Kan correspondence | [HA] 1.2.4.1 (stable form); Kerodon 2.5.6 |

## B. (∞,1)-category theory

| # | Kind | Result | Source |
|---|---|---|---|
| B1 | T | Composition is unique up to contractible choice; associativity and units | [RS17] 5.8, 5.9 |
| B2 | T | Dependent Yoneda (directed path induction): for covariant C over B and b initial, sections of C are C(b) | [RS17] 9.1, 9.7; [RV] 5.7.2 |
| B3 | T | Being an isomorphism is a proposition; isomorphisms in a functor category are pointwise | [RS17] 10.2, 10.4; [CCNW] 6.2.11 |
| B4 | T | Transposing, unit/counit and half-adjoint adjunctions agree; adjoints are unique | [RS17] 11.8, 11.13, 11.14, 11.23; [RV] 2.1.10 |
| B5 | T | An adjunction extends to a homotopy coherent one, uniquely | [RV-coh] 4.3.9, 4.3.11, 4.4.11 |
| B6 | T | A pointwise criterion for adjoints: one universal arrow for each object gives a functor | [CCNW] 5.9.14; HTT 5.2.4.2† |
| B7 | D | Comma, arrow, slice and cone ∞-categories, with their universal property | [RV] 3.2.1, 3.4.1, 3.4.6, 4.2.1 |
| B8 | D/T | Joins, and join ⊣ slice | [RV] 4.2.5; [CCNW] 3.6, 3.7 |
| B9 | D/T | Cartesian and cocartesian fibrations; closure under pullback and composition; the internal (adjoint) characterisation | [RV] 5.2.1, 5.2.4, 5.2.8; [BW] |
| B10 | T | Yoneda for cartesian fibrations | [RV] 5.7.3, 5.7.19 |
| B11 | T | Fibrewise equivalence of cocartesian functors is an equivalence | [CCNW] 6.4.7 |
| B12 | D/T | Two-sided fibrations and modules, with the two-sided Yoneda lemma | [RV] 7.3.2, 7.4.8 |
| B13 | D/T | The calculus of modules: a virtual equipment, with companions and conjoints | [RV] 8.2.1, 8.2.4, 8.4.1, 8.4.4 |
| B14 | T | Pointwise Kan extensions, their formula, and existence | [RV] 9.3, 12.3; [CCNW] 9.7.6; HTT 4.3.2.15 |
| B15 | D/T | Initial and final functors; final functors preserve colimits | [CCNW] 8.1.8; HTT 4.1.3.1 |
| B16 | T | Smooth and proper base change | [CCNW] 8.4.1, 8.4.6 |
| B17 | D/T | Pointed and stable ∞-categories; fibre and cofibre sequences agree; equivalent definitions | [RV] 4.4.6, 4.4.11, 4.4.12 |
| B18 | T | The homotopy category of a stable ∞-category is triangulated | [HA] 1.1.2.14 |
| B19 | D/T | Spectra as a limit of loop functors, and their universal property | [CCNW] 14.2.4; [HA] 1.4 |
| B20 | D/T | t-structures and their truncations | [HA] 1.2.1.5 |
| B21 | T | ∞-categorical Barr–Beck | [HA] 4.7.3.5; [RV-coh] 7.2.4, 7.2.7 |
| B22 | D/T | Localisations as idempotent monads | HTT 5.2.7.4 |
| B23 | T | Presheaves as the free cocompletion (**U**) | HTT 5.1.5.6; [CCNW] 9.6.11 |
| B24 | T | Straightening and unstraightening (**U**) | HTT 3.2.0.1; [CCNW] 7.7.8 |
| B25 | T | Adjoint functor theorem for presentable ∞-categories (**U**) | HTT 5.5.2.9 |
| B26 | D/T | Ind-completion, compact objects, filtered colimits commute with finite limits | HTT 5.3.5.10; [CCNW] 12.2.5, ch. 13 |
| B27 | T | Descent and Giraud's axioms for ∞-topoi (**U** for the object classifier) | HTT 6.1.0.6, 6.1.3.9 |
| B28 | D/T | Twisted arrow category, and Hom as a two-sided discrete fibration | [CCNW] 9.2.4 |
| B29 | D/T | Opposite ∞-category as a functor; groupoid core as right adjoint to the inclusion | [CCNW] 9.4.4, 7.6.11; [RV] 12.1 |
| B30 | D/T | Exponentiable (Conduché) functors | [CCNW] 3.5; [Loubaton] 2.2.2.10 (ω) |
| B31 | T | Directed univalence: a map in the category of spaces is a function (**U**) | [GWB-dua]; [GWB-cat] 2.16, 5.5 |
| B32 | T | Localisation of an ∞-category at a set of arrows, and at all arrows (its classifying space) | [CCNW] 3.3, 3.4 |
| B33 | D/T | K-theory of a stable or Waldhausen category: additivity and localisation | [CCNW] 15.6.5, 15.7.3 |

## C. 2-categories, bicategories, tricategories

| # | Kind | Result | Source |
|---|---|---|---|
| C1 | T | Mates correspondence, and its compatibility with pasting | Kelly–Street†; [HHLN]; [Johnson–Yau] 6.1 |
| C2 | T | Every equivalence improves to an adjoint equivalence | [Gurski-Biequiv] 1.9; [RV] 2.1.12 |
| C3 | T | Bicategorical pasting theorem | [Johnson–Yau] 3.6.6; [Johnson–Yau pasting] |
| C4 | T | Whitehead theorem for bicategories: biequivalence is local equivalence and essential surjectivity | [Johnson–Yau] 7.4.1 |
| C5 | T | Bicategorical Yoneda lemma | [Johnson–Yau] 8.3 |
| C6 | T | Every bicategory is biequivalent to a 2-category (**U** in the usual proof) | [Johnson–Yau] 8.4.1 |
| C7 | D/T | Fibrations inside a 2-category, as pseudo-algebras for the slice 2-monad | Street 1974†; [Johnson–Yau] 9.5.6 |
| C8 | T | The Grothendieck construction is a lax colimit | [Johnson–Yau] 10.2.3 |
| C9 | T | The Grothendieck construction is a 2-equivalence (**U**) | [Johnson–Yau] 10.6.16 |
| C10 | T | Fibred bicategories and their Grothendieck construction | [Buckley] 2.2.11, 3.3.12 |
| C11 | D/T | Formal theory of monads: the 2-category Mnd(K), Eilenberg–Moore objects as a right adjoint | Street 1972†; [van der Weide] 3.5, 5.9, 8.9 |
| C12 | D/T | Distributive laws as monads in Mnd(K); composite monads; iterated laws and the Yang–Baxter condition | Beck†; Street 1972†; [Cheng-IDL] |
| C13 | D/T | Lax-idempotent (KZ) monads: structure is adjoint to unit | Kock†; Zöberlein†; nLab "lax-idempotent 2-monad" |
| C14 | D/T | Weighted bilimits; comma objects, inserters, equifiers; construction from products, inserters, equifiers | Kelly 1989†; [Johnson–Yau] ch. 5 |
| C15 | D/T | Yoneda structures and 2-toposes, with a discrete-opfibration classifier (**U**) | Street–Walters†; [Weber] |
| C16 | D/T | Biadjunctions and biequivalences improve to coherent ones (swallowtail equations) | [Gurski-Biequiv] 3.2, 4.5 |
| C17 | T | Coherence for tricategories: every tricategory is triequivalent to a Gray-category (**U** in the usual proof) | Gordon–Power–Street†; Gurski's book† |
| C18 | T | Bicat is not triequivalent to Gray (**U**) | [Lack-Bicat] |
| C19 | D/T | Bicategories form a tricategory (**U**) | [Johnson–Yau] 11.6.25 |
| C20 | D/T | Double categories; framed bicategories (equipments); their equivalences | [Shulman-framed] 4.1, 7.8 |
| C21 | D/T | The framed bicategory of monoids and bimodules, Mod(D) | [Shulman-framed] 11.5 |
| C22 | D/T | The bicategory of spans; monads in Span are categories | [Johnson–Yau] 2.1.22, 6.4.9; 1Lab `Cat.Bi.Diagram.Monad.Spans` |
| C23 | T | Adjunction cores: when half the data of an adjunction determines it | [Street-core] 2 |

## D. Lax and (∞,n)- or ω-categorical results

| # | Kind | Result | Source |
|---|---|---|---|
| D1 | D | Lax and oplax functors, lax transformations, modifications, icons | [Johnson–Yau] 4.1, 4.2, 4.4, 4.6 |
| D2 | D/T | Lax functors compose; monads are lax functors from the point; enriched categories are lax functors from an indiscrete category | Bénabou†; [Johnson–Yau] 4.1.30, 6.4 |
| D3 | D/T | The lax functor classifier (lax morphism classifier) and its universal property | [lax-classifier] main theorem |
| D4 | D/T | Lax limits and colimits; lax cones; preservation by adjoints | [Loubaton] 4.2.3.17; [GHL-fib] Thm 2 |
| D5 | T | Finality for lax colimits | [Loubaton] 4.2.3.21, 4.2.3.22 |
| D6 | T | A lax colimit is computed from the fibration by inverting cocartesian arrows | [AGH-free] Thm F |
| D7 | D/T | Four variances of fibration over a 2-category, with arrows and 2-cells lifted in independent directions | [GHL-fib] Thm 1 (**U** for the classification) |
| D8 | T | A lax transformation has an adjoint exactly when its components do and the mates are invertible | [Haugseng-lax] 4.6; [AGH-str] Thm B |
| D9 | T | Lax transformations of right adjoints ≃ oplax transformations of left adjoints | [AGH-str] Thm C; [HHLN] |
| D10 | T | Functor categories with lax transformations are closed under Gray tensor: Fun(A⊗B,C) ≃ Fun(A,Fun(B,C)^lax), up to the lax/oplax convention | [GHL-Gray]; [AGH-str] 2.2.4; Gray 1974† |
| D11 | D/T | The Gray tensor product on ω-categories is associative and biclosed | [Campion-Gray]; [Loubaton] 1.2.4.1; [Gray-grids] |
| D12 | D/T | Join and slices of ω-categories; the slice as a Gray functor | [AM-joint]; [Ara–Guetta] 4.9 |
| D13 | T | The comma construction is functorial in lax triangles | [Ara–Guetta] 5.3 |
| D14 | T | Lax Grothendieck construction for (∞,ω)-categories (**U**) | [Loubaton] 4.1.4.2, 4.1.4.3; [Ara–Guetta] 7.7 |
| D15 | T | Yoneda for (∞,ω)-categories (**U** as an embedding) | [Loubaton] 4.2.1.14, 4.2.1.20 |
| D16 | T | Hom of a functor category is a lax end: Hom(f,g) ≃ laxlim Hom(f a, g a) | [Loubaton] 4.2.3.20 |
| D17 | T | Adjoints and Kan extensions for (∞,ω)-categories | [Loubaton] 4.2.2.4, 4.2.4.2 |
| D18 | D/T | k-transfors for every k, and (∞,n)-categories of lax and oplax functors | [JFS] 1.15, 5.19 |
| D19 | T | Pasting theorem for (∞,n)-categories | [Campion-paste] |
| D20 | D/T | Free ω-categories on a computad; homs of a computad are free | [Computads]; [Hom-free] |
| D21 | D/T | Orientals, and nerves of ω-categories | Street 1987†; [Loubaton] 1.2 |
| D22 | D/T | Coinductively invertible cells: closed under composites, 2-out-of-3, uniqueness of inverses | [FHM] 3.3.7, 3.3.15–17; [Rice]; [Invertible] 33, 34 |
| D23 | T | Coinductive invertibility agrees with a bi-invertible form | [Walking-ω] 1.19 |
| D24 | D/T | The coherent walking ω-equivalence, and that it is contractible | [Walking-ω] 1.33 |
| D25 | D/T | Computads with invertible generators generate the same weak ω-categories as ordinary ones | [Inv-gen] 4.5, 4.6 |
| D26 | D/T | Core of a weak ω-category, and truncations to n-categories | [FHM]; [Walking-ω] |
| D27 | T | Eckmann–Hilton in every pair of directions, and the coherences among them | [BeyondEH] 4.4–4.6 |
| D28 | T | Naturality for all pasting diagrams: cylinders and cones, composed | [Naturality] 3.1, 4.2, 4.3, 5.2 |
| D29 | D/T | Hom ω-categories, suspension, and opposites in each dimension | [Cottrell–Fujii]; [Computads] |
| D30 | D/T | ω-categories as a terminal coalgebra for iterated enrichment | [Cheng–Leinster] |
| D31 | D/T | Condensation monads and the n-categorical Karoubi envelope | [Condensation] 2.3.2, 2.3.11 |
| D32 | D/T | (∞,n)-categories of iterated spans | [Haugseng-spans] 1.2 |
| D33 | D/T | Higher Morita categories of E_n-algebras, with duals and adjoints | [Morita]; [JFS] 1.12 |
| D34 | D/T | Presentation of (∞,2)-categories by squares; the squares functor | [Squares] |
| D35 | T | Folk (canonical) model structure on strict ω-categories (**U**) | [Walking-ω] 1.20, citing Lafont–Métayer–Worytkiewicz |

## E. Monoidal structure and higher algebra

| # | Kind | Result | Source |
|---|---|---|---|
| E1 | T | Mac Lane's coherence theorem | [Johnson–Yau] 1.2.23 |
| E2 | D/T | Lax, oplax and strong monoidal functors; lax monoidal right adjoint ↔ oplax monoidal left adjoint | [HHLN]; Kelly's doctrinal adjunction† |
| E3 | D/T | Braided, sylleptic and symmetric monoidal bicategories | [Johnson–Yau] 12.1 |
| E4 | T | Degenerate cases: a doubly degenerate tricategory is a braided monoidal category (and extra structure) | [Cheng–Gurski II] 2.1; [Cheng–Gurski I] |
| E5 | T | Stabilisation: k-fold monoidal n-categories stabilise at k = n+2 | [Baez–Lauda]; [BvDR] for groupoids |
| E6 | D/T | Drinfeld centre of a monoidal category is braided; the E_n-centre and its universal property | Joyal–Street†; [HA] 5.3.1.14, 5.3.1.30 |
| E7 | D | Rigid, pivotal, ribbon, traced and compact closed monoidal categories, with string diagrams | [HA] 4.6.1.7 (duals); Selinger's survey†; [Johnson–Yau] 3.7 |
| E8 | T | Duals are unique, and duality is functorial | [HA] 5.2.5.10; [Johnson–Yau] 6.1 |
| E9 | T | Int construction: every traced monoidal category embeds in a compact closed one | Joyal–Street–Verity† |
| E10 | D/T | Fully dualisable objects; the cobordism hypothesis (n-category of bordisms given by generators) | [Lurie-TFT] 1.2.16, 2.4.6; [Defects] |
| E11 | T | Lax twisted field theories are classified by lax arrows | [JFS] 1.5, 1.6 |
| E12 | D | Multicategories, coloured operads, polycategories, and their algebras | [Johnson–Yau] 2.4, 2.5; [Leinster] |
| E13 | D/T | Free operad, free monoidal category, free symmetric monoidal category on given data | [Leinster]; [Johnson–Yau] 2.4 |
| E14 | D/T | E_n-algebras as coherent nested operations; additivity E_m ⊗ E_n ≃ E_{m+n} | [HA] 5.1.2.2 |
| E15 | T | Recognition: grouplike E_n-spaces are n-fold loop spaces | [HA] 5.2.6.10, 5.2.6.15 |
| E16 | D/T | A∞-monoids and their modules as internal structure, and relative tensor (bar construction) | [HA] 5.2.2.5, ch. 4 |
| E17 | D/T | Day convolution | [Glasman]; 1Lab `Cat.Monoidal.Instances.Day` |
| E18 | D/T | Enriched categories, functors, and the enriched Yoneda lemma | Kelly†; [Hinich]; [Gepner–Haugseng]; [Johnson–Yau] 1.3 |
| E19 | D/T | Enriched categories as a free cocompletion | [Garner–Shulman] |
| E20 | D/T | Polynomial functors; polynomial comonads are categories | [Niu–Spivak]; [Cat#]; agda-unimath `polynomial-endofunctors` |
| E21 | T | Univalent monoidal categories are identified by monoidal equivalence | *Univalent Monoidal Categories*, arXiv:2212.03146 (abs) |
| E22 | D/T | Tannaka reconstruction | Joyal–Street†; Deligne† |

## F. Homotopy theory

| # | Kind | Result | Source |
|---|---|---|---|
| F1 | T | ΩS¹ ≃ ℤ | HoTT 8.1.9, 8.1.10; [Licata–Shulman] |
| F2 | T | Eckmann–Hilton: Ω² is commutative; the syllepsis on Ω³ | HoTT 2.1.6; [BeyondEH] |
| F3 | D/T | Truncation, connectedness, and the n-connected/n-truncated factorisation | HoTT 7.3.2, 7.6.6 |
| F4 | T | Long exact sequence of a fibration | HoTT 8.4.6 |
| F5 | D/T | Hopf fibration, π₃(S²) = ℤ | HoTT 8.5.1, 8.6.19; [Cayley–Dickson] for the quaternionic one |
| F6 | T | Freudenthal suspension; πₙ(Sⁿ) = ℤ | HoTT 8.6.4, 8.6.17 |
| F7 | T | Seifert–van Kampen, for homotopy pushouts | HoTT 8.7.4, 8.7.12 |
| F8 | T | Blakers–Massey, for any modality | HoTT 8.10.2; [ABFJ] 4.1.1 |
| F9 | T | π₄(S³) = ℤ/2 and the James construction | [Brunerie]; [Brunerie-James]; [Ljungström–Mörtberg] |
| F10 | D/T | Eilenberg–Mac Lane spaces; ordinary and cellular cohomology | HoTT 8.10.3; [BvDR] 1; [Buchholtz–Hou] |
| F11 | T | Whitehead's theorem, for truncated types, and its failure in general | HoTT 8.8.4; HTT 7.2.2† |
| F12 | D/T | Higher groups: G ≃ ΩBG; actions as families over BG; orbits and fixed points | [BvDR] Cor. 3; agda-unimath `higher-group-theory` |
| F13 | T | Mather's cube theorems; descent and flattening for pushouts and sequential colimits | agda-unimath `mathers-second-cube-theorem`, `flattening-lemma-*` |
| F14 | D/T | Modalities, localisation at a map, separated types | [RSS] 1.13, 1.16; [CORS] 2.25 |
| F15 | T | Classification of covering spaces | HoTT 8.10.4 |
| F16 | D/T | Pushouts, joins and smash products, with associativity | [Brunerie] 1.8.6, 1.8.9 (3×3 lemma) |
| F17 | T | Homotopy hypothesis for groupoids: weak ω-groupoids model homotopy types | Grothendieck†; [CCNW] 2.2 |
| F18 | T | Every type is a weak ω-groupoid | [Lumsdaine]; [van den Berg–Garner]; [AFS] Thm 3 |
| F19 | T | The classifying space of a category; a category with an initial object, or an adjoint pair, gives contractible or equivalent spaces | [CCNW] 8.3.3; HTT 4.1 |
| F20 | D | Prespectra, spectra, and generalised cohomology theories | agda-unimath `spectra`; [HA] 1.4 |

## G. Data: inductive, coinductive and nested

| # | Kind | Result | Source |
|---|---|---|---|
| G1 | D/T | ℕ, induction, arithmetic; ℕ is homotopy-initial | HoTT 5.4.5; [CCNW] 11.2.6 |
| G2 | D/T | W-types and indexed W-types are homotopy-initial algebras | HoTT 5.4.7; [Sojakova] |
| G3 | D/T | Lists, trees and terms; the free monoid, with its universal property | HoTT 6.11.7; agda-unimath `trees` |
| G4 | D/T | M-types and indexed M-types: final coalgebras, bisimulation is identity | [ACS] 7, 18, 21 |
| G5 | D/T | Streams: map, zip, corecursion up to guards, coinduction principle | [ACS]; Rutten† |
| G6 | D/T | Nested fixed points νX.μY: stream processors represent continuous functions | [Hyvernat] 4.1, quoting Ghani–Hancock–Pattinson |
| G7 | D | Nested data types (perfect trees, finger trees, de Bruijn terms) | Bird–Meertens†; Hinze–Paterson† |
| G8 | D/T | Inductive–inductive and inductive–recursive definitions | Nordvall Forsberg†; Dybjer–Setzer† (**U** for the main use of the second) |
| G9 | D | Interaction trees, with recursion and weak bisimulation | [ITrees] |
| G10 | D/T | Set quotients, effectiveness, unique choice | HoTT 3.9.2, 6.10, 10.1.9 |
| G11 | D/T | General higher inductive types as homotopy-initial algebras | [Sojakova]; HoTT ch. 6 |
| G12 | D | Cauchy reals as a higher inductive–inductive type | HoTT ch. 11 |
| G13 | T | Hedberg's theorem; decidable equality | HoTT 7.2.5 |
| G14 | D | Directed higher inductive types: a type generated by points and non-invertible arrows (directed circle, whose endomorphisms are ℕ) | [Weaver-thesis]; [Altenkirch–Neumann] |
| G15 | D/T | Finite presentation: word problems, coherent presentations, Squier's theorem | [Polygraphs]; [Guiraud–Malbos FDT] |
| G16 | D | Coinductive structures: ω-graded types with composition at each level (globular types, noncoherent ω-categories, coinductive isomorphisms) | agda-unimath `globular-types`, `wild-category-theory` |

## H. Structure, internal models and reasoning about structures

| # | Kind | Result | Source |
|---|---|---|---|
| H1 | T | Structure identity principle: isomorphic structures satisfy the same statements | HoTT 9.8.2; [Univalence-principle] 17.11 |
| H2 | D | Semisimplicial types, and Segal-type definitions of ∞-categories inside the theory | [Kraus]; [Kraus–Sattler]; [2LTT]† |
| H3 | D | ∞-groupoids and ∞-categories as internal coinductive structures (opetopic types) | [AFS] |
| H4 | D | Homotopy-coherent diagrams of any finite or infinite shape | [Kraus–Sattler]; HTT 4.2.4.1 |
| H5 | D/T | Models of a theory in a category; categorical semantics of type theory (CwFs, comprehension categories) | [GWB-dua] 4.2; 1Lab `Cat.Displayed.Comprehension` |
| H6 | D/T | Comprehension bicategories: semantics of directed type theory | [ANvdW] |
| H7 | D/T | Lawvere theories, and the monad–theory correspondence | Lawvere†; Linton† |
| H8 | D/T | Internal language results: a statement about groups, rings or posets proved once and used in any topos | Johnstone's *Elephant*†; [Shulman-topos] |
| H9 | D/T | Order theory: lattices, frames, Knaster–Tarski, dcpos and fixed points | 1Lab `Order.*` |
| H10 | D/T | Basic algebra: groups, rings, modules, exact sequences, tensor products | Mathlib†; 1Lab `Algebra.*` |

## J. Rows that need a universe, with the closest form that has none

The usual form quantifies over, or names, a category whose objects are all small types or categories.

| # | Rows | Usual form | Closest form with no universe |
|---|---|---|---|
| J1 | A2, D15 | y : C → Fun(C^op, Space) is fully faithful | Transformations between the families Hom(–,a) and Hom(–,b) over C are arrows a → b |
| J2 | B23 | PSh(C) is the free cocompletion | Each family over C is the colimit of its representables; a functor out of C extends along each given family where the colimits exist |
| J3 | B24, C9, D14 | Fun(C, Cat) ≃ coCart(C) | A type depending covariantly on C is a cocartesian fibration, with transport, composites and fibrewise maps matched one family at a time |
| J4 | B25 | Presentable categories, all left adjoints | For a given functor with a given small generating family (solution set), the adjoint exists |
| J5 | B27 | Object classifier | Descent for a given family over a given colimit |
| J6 | B31 | Hom(A,B) in Space is A → B | A type over the walking arrow is a function between its two fibres |
| J7 | C6, C17 | Strictify by embedding in Cat or Gray | One given bicategory or tricategory is strictified directly, with lists of arrows as 1-cells (`strictification-without-a-universe.md`). No universe is needed |
| J8 | C15 | A discrete-opfibration classifier | Yoneda structure for the families that are given |
| J9 | C18, C19 | Statements about the category of all bicategories or ω-categories | The composition operations on functors, transformations and modifications, for variable categories. For C18, two given 2-categories with a functor that is not equivalent to a strict one |
| J10 | D7 | coCar(B) ≃ Fun(B, Cat) in four variances | The four kinds of dependent type over a 2-dimensional base, each with its lifting rule |
| J11 | G8 | Inductive–recursive universes | Induction–recursion with values in a fixed type |
| J12 | D30 | The object of all ω-categories is a terminal coalgebra | An object is an n-category if its homs are (n−1)-categories, and cells detect equivalences |
| J13 | D35 | A model structure on all strict ω-categories | The two factorisations of a given functor, and the lifts |
| J14 | E19 | The equipment of all V-categories is a free cocompletion | Each given V-category is the collage of its homs, and a map out of V extends to given ones |

## Sources

Items marked (abs) were identified by title and author only.

- **[Riehl CTC]** E. Riehl, *Category Theory in Context*. **[RV]** Riehl, Verity, *Elements of ∞-Category Theory*. **[RV-coh]** Riehl, Verity, arXiv:1310.8279.
- **[RS17]** Riehl, Shulman, *A type theory for synthetic ∞-categories*, arXiv:1705.07442. **[BW]** Buchholtz, Weinberger, arXiv:2105.01724. **[Bardomiano]** Bardomiano Martínez, arXiv:2202.12386.
- **[CCNW]** Cisinski, Cnossen, Nguyen, Walde, *Synthetic Category Theory* (book draft). **[GWB-dua]** Gratzer, Weinberger, Buchholtz, arXiv:2407.09146. **[GWB-cat]** *The ∞-category of ∞-categories in simplicial type theory*, arXiv:2602.02218.
- **HTT** Lurie, *Higher Topos Theory*, arXiv:math/0608040. **[HA]** Lurie, *Higher Algebra*. **[Lurie-TFT]** arXiv:0905.0465. **Kerodon** kerodon.net (section titles).
- **[Johnson–Yau]** *2-Dimensional Categories*, arXiv:2002.06055. **[Johnson–Yau pasting]** arXiv:1910.01220. **[Buckley]** arXiv:1212.6283. **[Gurski-Biequiv]** arXiv:1102.0979. **[Lack-Bicat]** arXiv:math/0612299 (abs). **[Weber]** *Strict 2-toposes*, arXiv:math/0606393 (abs). **[Shulman-framed]** arXiv:0706.1286. **[Street-core]** arXiv:1112.0094. **[van der Weide]** arXiv:2212.08515. **[Cheng-IDL]** arXiv:0710.1120 (abs).
- **[Loubaton]** *Categorical Theory of (∞,ω)-Categories*, arXiv:2406.05425. **[GHL-fib]** Gagna, Harpaz, Lanari, arXiv:2012.04537. **[GHL-Gray]** the same authors' paper on the Gray tensor product, cited through [AGH-str] 2.2.4. **[AGH-str]** *Straightening for lax transformations and adjunctions*, arXiv:2404.03971. **[AGH-free]** *Free fibrations, lax colimits and Kan extensions*, arXiv:2602.07604. **[lax-classifier]** arXiv:2510.27557. **[Haugseng-lax]** arXiv:2002.01037. **[HHLN]** arXiv:2011.08808 (abs). **[Haugseng-spans]** arXiv:1409.0837. **[JFS]** Johnson-Freyd, Scheimbauer, arXiv:1502.06526. **[Campion-Gray]** arXiv:2311.00205 (abs). **[Campion-paste]** arXiv:2311.00200 (abs). **[Gray-grids]** arXiv:2606.27574 (abs). **[Squares]** Loubaton, Ruit, arXiv:2507.07807 (abs). **[AM-joint]** Ara, Maltsiniotis, arXiv:1607.00668 (abs). **[Ara–Guetta]** arXiv:2503.08832. **[Condensation]** Gaiotto, Johnson-Freyd, arXiv:1905.09566. **[Morita]** arXiv:1804.10924 (abs). **[Defects]** Stewart, arXiv:2609.32723 (abs).
- **[Computads]** arXiv:2208.08719. **[Hom-free]** arXiv:2402.01611. **[Invertible]** *Invertible cells in ω-categories*, arXiv:2406.12127. **[FHM]** Fujii, Hoshino, Maehara, arXiv:2303.14907. **[Rice]** *Coinductive Invertibility in Higher Categories*, arXiv:2008.10307 (abs). **[Walking-ω]** arXiv:2404.14509. **[Inv-gen]** arXiv:2606.30254. **[BeyondEH]** arXiv:2501.16465. **[Naturality]** arXiv:2501.11620. **[Cottrell–Fujii]** arXiv:2111.00439 (abs). **[Cheng–Leinster]** arXiv:1212.5853 (abs). **[Leinster]** *Higher Operads, Higher Categories*, arXiv:math/0305049 (abs). **[Polygraphs]** arXiv:2312.00429 (abs). **[Guiraud–Malbos FDT]** arXiv:1402.2587, arXiv:0810.1442 (abs).
- **[Cheng–Gurski I, II]** arXiv:0708.1178 (abs), arXiv:0706.2307. **[Baez–Lauda]** arXiv:0908.2469 (abs). **[Hinich]** arXiv:1805.07635 (abs). **[Gepner–Haugseng]** arXiv:1312.3178 (abs). **[Glasman]** arXiv:1308.4940 (abs). **[Garner–Shulman]** arXiv:1301.3191 (abs). **[Niu–Spivak]** arXiv:2312.00990 (abs). **[Cat#]** arXiv:2305.02571 (abs).
- **HoTT** *Homotopy Type Theory: Univalent Foundations of Mathematics* (numbers from the 2013 online edition). **[Licata–Shulman]** arXiv:1301.3443 (abs). **[Brunerie]** thesis, arXiv:1606.05916. **[Brunerie-James]** arXiv:1710.10307 (abs). **[Ljungström–Mörtberg]** arXiv:2302.00151. **[ABFJ]** arXiv:1703.09050. **[RSS]** arXiv:1706.07526. **[CORS]** arXiv:1807.04155. **[BvDR]** arXiv:1802.04315. **[Buchholtz–Hou]** arXiv:1802.02191 (abs). **[Cayley–Dickson]** arXiv:1610.01134 (abs). **[Lumsdaine]** arXiv:0812.0409 (abs). **[van den Berg–Garner]** arXiv:0812.0298 (abs). **[AFS]** Allioux, Finster, Sozeau, arXiv:2105.00024.
- **[ACS]** Ahrens, Capriotti, Spadotti, arXiv:1504.02949. **[Hyvernat]** arXiv:1902.10971. **[Sojakova]** arXiv:1402.0761 (abs). **[ITrees]** arXiv:1906.00046 (abs). **[Weaver-thesis]** M. Weaver, Princeton thesis (found, not opened). **[Altenkirch–Neumann]** arXiv:2410.19520 (abs).
- **[Univalence-principle]** Ahrens, North, Shulman, Tsementzis, arXiv:2102.06275. **[Kraus]** arXiv:2009.01883 (abs). **[Kraus–Sattler]** arXiv:1704.04543 (abs). **[2LTT]** arXiv:1705.03307 (abs). **[ANvdW]** *Bicategorical type theory*, arXiv:2201.10662 (abs). **[Shulman-topos]** arXiv:1904.07004 (abs). **[Ahrens–Lumsdaine]** *Displayed Categories*, arXiv:1705.04296 (abs).
- **Libraries**: 1Lab (1lab.dev), agda-unimath (its module index), Mathlib†.
