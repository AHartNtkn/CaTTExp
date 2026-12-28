(* The rule (img), assumption 11 (spec/kernel-summary.md §8), over any heads (Core/Kernel.v takes it
   in as the family `image`):

     (img)  L, G : ⋆,  g₀ : G → Core(L),  i : Inv(δ : G → G ×_{Core L} G)
              ⟹   Inv(Core(j) : Core(G) → Core(Img(ι ∘ g₀)))

   Inv(t) for t : a → b is the pair c : a ≡ b, d : |c| ≡ t, so (img) is two operation symbols, image_c and
   image_d, with one arity, and the type of image_d mentions image_c. A row has no premises other than its
   arity and its result, which Typing.v checks wherever it is used.

     Core(L), ι : Core(L) → L, Core(j)     Core/FillRows.v (a last structure and a lift to it)
     G ×_{Core L} G                         `pull` of Core/Desc.v along g₀ and g₀
     δ                                      the lift of (1, 1) with the coherence at 1 ; g₀
     Img(g), j : G → Img(g)                 Core/Image.v, the full image, a first structure

   Each is a former of Structures.v, or a lift. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Desc Core.FibData Core.ShapeInputs Core.Products Core.FillRows Core.Image.
From CaTTExp Require Core.ConeLists.
Import ListNotations.

Inductive image_name := image_c | image_d.
Definition image_eqb (a b : image_name) : bool := match a, b with image_c, image_c | image_d, image_d => true | _, _ => false end.
Lemma image_eqb_sound a b : image_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.
Lemma image_eqb_refl a : image_eqb a a = true.
Proof. now destruct a. Qed.

Section Terms.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (mm : mm_name -> K) (sh : sh_name -> K) (pr : prod_name -> K) (cl : ConeLists.cl_name -> K).
Local Notation Tm := (Tm K). Local Notation Ty := (Ty K). Local Notation Ctx := (Ctx K).
Local Notation v := (@var K). Local Notation hom := (@FibData.hom K). Local Notation ctx_of := (@ctx_of K).
Definition CoreL (L : Tm) : Tm := Core st cell mm sh pr cl L.
(* G ×_{Core L} G and its diagonal *)
Definition pairs (L G g0 : Tm) : Tm := pull st G (CoreL L) g0 G g0.
Definition diagonal (L G g0 : Tm) : Tm :=
  pair_ st G (CoreL L) g0 G g0 G (id1 G) (id1 G) (refl_ cell (hom G (CoreL L)) (comp G G (id1 G) (CoreL L) g0)).
(* ι ∘ g₀ : G → L, its full image and Core(j) *)
Definition under_L (L G g0 : Tm) : Tm := comp G (CoreL L) g0 L (core st cell mm sh pr cl 2 L).
Definition image_of (L G g0 : Tm) : Tm := Img st cell G L (under_L L G g0).
Definition core_j (L G g0 : Tm) : Tm := Coref st cell mm sh pr cl G (image_of L G g0) (img_j st cell G L (under_L L G g0)).

(* The rule, over L = 0, G = 1, g₀ = 2, i = (3, 4) *)
Definition image_arity : Ctx := let P := pairs (v 0) (v 1) (v 2) in
  ctx_of [star; star; hom (v 1) (CoreL (v 0)); eqv star (v 1) P;
    eqv (hom (v 1) P) (arrow_of cell star (v 1) P (v 3)) (diagonal (v 0) (v 1) (v 2))].
Context (self : image_name -> K).
Definition image_at (k : image_name) (l : list Tm) : Tm := former (self k) d_nil (subs l).
Definition image_type (k : image_name) : Ty := let A := CoreL (v 1) in let B := CoreL (image_of (v 0) (v 1) (v 2)) in match k with
  | image_c => eqv star A B
  | image_d => eqv (hom A B) (arrow_of cell star A B (image_at image_c (map v (seq 0 5)))) (core_j (v 0) (v 1) (v 2)) end.
Definition image_rows (k : image_name) (ix : Data K) : option (row K) :=
  match ix with d_nil => Some {| premises := []; arity := image_arity; result := image_type k |} | _ => None end.
End Terms.
