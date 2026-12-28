(* (img), assumption 9 (spec/kernel-summary.md §8), in the kernel's table (Core/Kernel.v, the family
   `image`; the rows and the terms are in Core/ImgRows.v):
     (img)  L, G : ⋆,  g₀ : G → Core(L),  i : Inv(δ : G → G ×_{Core L} G)
              ⟹   Inv(Core(j) : Core(G) → Core(Img(ι ∘ g₀)))
   Its parts have the types that the rule writes ([parts_ok]), its two symbols are typed at their arity
   ([image_c_ok], [image_d_ok]), and premises and conclusions near it are refused, each over a context that
   is well formed. A refusal says that the rule does not take that premise as it is. It does not say that the
   conclusion cannot be derived from it in another way.
   Not here: a validity test beyond typing, soundness (argument level, notes/kernel-soundness.md), and D. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.FillRows Core.Image Core.ImgRows.
Import ListNotations.
Local Abbreviation K := (head Empty_set). Local Abbreviation T := bare_kernel.
Local Notation v := (@var K). Local Notation cell := (@rule Empty_set). Local Notation st := (@structure Empty_set).
Local Abbreviation all f := (f st cell (@multimap Empty_set) (@shape Empty_set) (@product Empty_set) (@cone_list Empty_set)).
Definition ctx (As : list (Ty K)) : Ctx K := ctx_of As.
Definition checks (G : Ctx K) t A := Typing.checks K T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx K T G * ok_tm K T G t A.
Proof. exact (checks_sound K T 60 G t A). Qed.
Definition ctx_ok (G : Ctx K) := check_ctx K T (check_premises K T 60) G.
Definition CL := all CoreL (v 0). Definition CG := all CoreL (v 1).
Definition P := all pairs (v 0) (v 1) (v 2). Definition delta := all diagonal (v 0) (v 1) (v 2).
Definition g := all under_L (v 0) (v 1) (v 2). Definition I := all image_of (v 0) (v 1) (v 2). Definition CI := all CoreL I.
Definition Cj := all core_j (v 0) (v 1) (v 2).
Definition arity : Ctx K := all (@image_arity K).
Definition v5 := map v (seq 0 5).
Definition at_ k := image_at (@image Empty_set) k v5.
Definition bar_ (x y c : Tm K) : Tm K := arrow_of cell star x y c.

(* Over L, G, g₀ *)
Definition Three := ctx [star; star; hom (v 1) CL].
Example parts_ok : (checks Three P star, checks Three delta (hom (v 1) P), checks Three g (hom (v 1) (v 0)), checks Three I star,
  checks Three (img_j st cell (v 1) (v 0) g) (hom (v 1) I), checks Three Cj (hom CG CI)) = (true, true, true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
Definition c_type : Ty K := eqv star CG CI.
Definition d_type : Ty K := eqv (hom CG CI) (bar_ CG CI (at_ image_c)) Cj.
Example image_c_ok : checks arity (at_ image_c) c_type = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example image_d_ok : checks arity (at_ image_d) d_type = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma image_d_typed : ok_ctx K T arity * ok_tm K T arity (at_ image_d) d_type.
Proof. exact (accepted arity (at_ image_d) d_type image_d_ok). Qed.

(* ---- Refused premises ---- *)
Local Ltac refused := vm_cast_no_check (eq_refl (true, false)).
Definition with_premise (B t : Tm K) : Ctx K := ctx [star; star; hom (v 1) CL; eqv star (v 1) B; eqv (hom (v 1) B) (bar_ (v 1) B (v 3)) t].
Definition rule_at (G : Ctx K) := checks G (at_ image_c) c_type.
Example with_its_premise : rule_at (with_premise P delta) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
(* 1. The pairs that agree in L up to ≡, G ×_L G along ι ∘ g₀, in place of the pairs that agree in Core(L) *)
Definition PL := pull st (v 1) (v 0) g (v 1) g.
Definition deltaL := pair_ st (v 1) (v 0) g (v 1) g (v 1) (id1 (v 1)) (id1 (v 1)) (refl_ cell (hom (v 1) (v 0)) (comp (v 1) (v 1) (id1 (v 1)) (v 0) g)).
Example over_L_refused : (ctx_ok (with_premise PL deltaL), rule_at (with_premise PL deltaL)) = (true, false).
Proof. refused. Qed.
(* 2. The pairs with no condition, G × G. Then nothing is said about g₀ *)
Definition GG := prodAt st (v 1) (v 1). Definition dGG := last_at st s_lift 2 2 (Eprod (K := K)) [v 1; v 1; v 1; id1 (v 1); id1 (v 1)].
Example all_pairs_refused : (ctx_ok (with_premise GG dGG), rule_at (with_premise GG dGG)) = (true, false).
Proof. refused. Qed.
(* 3. Another map t : G → G ×_{Core L} G than the diagonal, as an entry *)
Definition other : Ctx K := ctx [star; star; hom (v 1) CL; eqv star (v 1) P; hom (v 1) P; eqv (hom (v 1) P) (bar_ (v 1) P (v 3)) (v 4)].
Example other_map_refused : (ctx_ok other, checks other (image_at (@image Empty_set) image_c [v 0; v 1; v 2; v 3; v 5]) c_type) = (true, false).
Proof. refused. Qed.
(* 4. An arrow G → G ×_{Core L} G where c : G ≡ G ×_{Core L} G is asked *)
Definition arrow_c : Ctx K := ctx [star; star; hom (v 1) CL; hom (v 1) P; eqv (hom (v 1) P) (v 3) delta].
Example arrow_refused : (ctx_ok arrow_c, rule_at arrow_c) = (true, false).
Proof. refused. Qed.

(* ---- Refused conclusions: the type is well formed over the arity, and the symbol does not have it ---- *)
Definition type_ok (A : Ty K) := check_ty K T (check_premises K T 60) arity A.
(* G ≡ Img(ι ∘ g₀), which is false when L has arrows between points of G that G has not *)
Example no_core_refused : (type_ok (eqv star (v 1) I), checks arity (at_ image_c) (eqv star (v 1) I)) = (true, false).
Proof. refused. Qed.
(* G ≡ Core(Img(ι ∘ g₀)), the form of the rule before 2026-12-28; it follows with (core-grpd), as G is a groupoid *)
Example without_core_G_refused : (type_ok (eqv star (v 1) CI), checks arity (at_ image_c) (eqv star (v 1) CI)) = (true, false).
Proof. refused. Qed.
(* |c| ≡ m for a map m : Core(G) → Core(Img(ι ∘ g₀)) of the context, in place of Core(j). (By "Review the Rocq port".) *)
Definition with_m : Ctx K := extend arity (hom CG CI).
Definition at_m : Ty K := eqv (hom CG CI) (bar_ CG CI (at_ image_c)) (v 5).
Example other_arrow_refused : (check_ty K T (check_premises K T 60) with_m at_m && ctx_ok with_m, checks with_m (at_ image_d) at_m) = (true, false).
Proof. refused. Qed.
Example same_arrow_accepted : checks with_m (at_ image_d) d_type = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
