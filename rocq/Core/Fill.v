(* (fill), assumption 10 (spec/kernel-summary.md §8; S137), as rows of a table over the kernel's:
     (fill)  X, Y : ⋆,  f : X → Y,  i : Inv(Im(gap(Cube(f))) → Lifts(Cube(f)))   ⟹   Inv(f)
   Inv(t) for t : a → b is the pair c : a ≡ b, d : |c| ≡ t, so (fill) is two operation symbols, fill_c
   and fill_d, with one arity, and the type of fill_d mentions fill_c. An operation symbol is a row with no
   premises other than its arity and its result, and Typing.v checks both wherever it is used.

   The table is the kernel's table (Core/Kernel.v), where the names of `defined` are the two fill symbols below.
   Cube, Lifts, gap, ℕ and the spheres are the kernel's own terms (Core/FillFormers.v, Core/FillGap.v),
   read in the larger table by [in_tm], which changes nothing but the type of names.

   The relative image in the premise is the ordinary based first structure
   of Core/RelativeImage.v, over the kernel's pullback.

   Not here: a validity test beyond typing, soundness (argument level, S137), and D. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.FibData Core.Equations Core.RelativeImage.
From CaTTExp Require Core.MultimapStructures Core.FillFormers Core.FillGap.
Import ListNotations.

Inductive fill_name := fill_c | fill_d.
Definition fill_eqb (a b : fill_name) : bool := match a, b with
  | fill_c, fill_c | fill_d, fill_d => true | _, _ => false
  end.
Lemma fill_eqb_sound a b : fill_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; congruence. Qed.

Definition K := head fill_name.
Local Notation Tm := (Tm K). Local Notation v := (@var K).
Local Notation cell := (@rule fill_name). Local Notation st := (@structure fill_name).
Local Notation path := (path cell). Local Notation turn := (turn cell). Local Notation pre_ := (pre_ cell). Local Notation post_ := (post_ cell).
Local Notation assoc := (assoc cell). Local Notation one_l := (one_l cell). Local Notation one_r := (one_r cell).
Definition ctx (As : list (Ty K)) : Ctx K := ctx_of As.

(* The kernel's terms, read in the larger table *)
Definition into (k : head Empty_set) : K := match k with
  | rule c => rule c | multimap c => multimap c | structure c => structure c | descent c => descent c
  | shape c => shape c | product c => product c | cone_list c => cone_list c | defined n => match n with end end.
Fixpoint in_ty (A : Ty (head Empty_set)) : Ty K := match A with
  | star => star | arrg B t u g => arrg (in_ty B) (in_tm t) (in_tm u) g | eqv B t u => eqv (in_ty B) (in_tm t) (in_tm u) end
with in_tm (t : Core.Syntax.Tm (head Empty_set)) : Tm := match t with
  | var i => var i | coh D A s => coh (in_ctx D) (in_ty A) (in_sub s) | former k ix s => former (into k) (in_data ix) (in_sub s) end
with in_ctx (G : Ctx (head Empty_set)) : Ctx K := match G with empty => empty | extend G A => extend (in_ctx G) (in_ty A) end
with in_sub (s : Sub (head Empty_set)) : Sub K := match s with sub_empty => sub_empty | sub_extend s t => sub_extend (in_sub s) (in_tm t) end
with in_data (d : Data (head Empty_set)) : Data K := match d with
  | d_nil => d_nil | d_ctx G l d => d_ctx (in_ctx G) l (in_data d) | d_ty A d => d_ty (in_ty A) (in_data d)
  | d_tm t d => d_tm (in_tm t) (in_data d) | d_sub s d => d_sub (in_sub s) (in_data d) end.

Definition Im := relative_image st cell.
Definition im_projection := relative_image_projection st cell.
Definition im_factor := relative_image_factor st cell.
Definition im_factor_comparison := relative_image_factor_comparison st cell.
Definition im_diagonal := relative_image_diagonal st cell.
Definition to_ G H a := mp (Im G H a) H (im_projection G H a).

(* ---- (fill) ---- *)
Definition bar_ (x y c : Tm) : Tm := arrow_of cell star x y c.
Definition of_map (t : Core.Syntax.Tm (head Empty_set)) (X Y f : Tm) : Tm := subst_tm (in_tm t) (subs [X; Y; f]).
Definition CX := in_tm (FillFormers.Cube (var 0)). Definition CY := in_tm (FillFormers.Cube (var 1)).
Definition Cf := in_tm (FillFormers.Cubef (var 0) (var 1) (var 2)).
(* S, ℕ, p : S → ℕ *)
Definition SN : list Tm := map in_tm [FillFormers.Sph FillFormers.NN FillFormers.suc; FillFormers.NN; FillFormers.pS FillFormers.NN FillFormers.suc].
(* Lifts(g), G × ℕ and gap(g), for g : G → H *)
Definition at_g (t : Core.Syntax.Tm (head Empty_set)) (G H g : Tm) : Tm := subst_tm (in_tm t) (subs (SN ++ [G; H; v 0; g])).
Definition Lifts := at_g FillGap.L. Definition GN := at_g FillGap.GN. Definition gap := at_g FillGap.gap.
Definition ImG G H g := Im (GN G H g) (Lifts G H g) (gap G H g).
Definition toG G H g := im_projection (GN G H g) (Lifts G H g) (gap G H g).
Definition fill_arity : Ctx K := let I := ImG CX CY Cf in let L := Lifts CX CY Cf in
  ctx [star; star; ob 0 1; eqv star I L; eqv (hom I L) (bar_ I L (v 3)) (toG CX CY Cf)].
Definition fill_at (k : fill_name) (l : list Tm) : Tm := former (defined k) d_nil (subs l).
Definition fill_row (k : fill_name) : row K :=
  {| premises := []; arity := fill_arity;
     result := match k with
       | fill_c => eqv star (v 0) (v 1)
       | fill_d => eqv (ob 0 1) (bar_ (v 0) (v 1) (fill_at fill_c (map v (seq 0 5)))) (v 2)
       end |}.
Definition base := kernel fill_eqb fill_eqb_sound.
Definition T : table K := {|
  term_rows := fun k ix => match k, ix with defined k, d_nil => Some (fill_row k) | defined _, _ => None | _, _ => term_rows K base k ix end;
  same_name := same_name K base; same_name_sound := same_name_sound K base; pasting := pasting K base;
  coherence_case := coherence_case K base; operation_case := operation_case K base; width := width K base;
  width_subst := width_subst K base; width_former := width_former K base |}.
Definition checks (G : Ctx K) t A := Typing.checks K T 60 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx K T G * ok_tm K T G t A.
Proof. exact (checks_sound K T 60 G t A). Qed.
Definition ctx_ok (G : Ctx K) := check_ctx K T (check_premises K T 60) G.
Definition v5 := map v (seq 0 5).
Lemma fill_arity_ok : ok_ctx K T fill_arity.
Proof.
  apply (check_ctx_sound K T (check_premises K T 60) (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.

Lemma fill_c_typed G s :
  ok_sub K T G s fill_arity ->
  ok_tm K T G (former (defined fill_c) d_nil s) (subst_ty (eqv star (v 0) (v 1)) s).
Proof.
  intros args. refine (ok_former K T G (defined fill_c) d_nil (fill_row fill_c) s eq_refl _ args).
  constructor; [apply ok_is_ty; [exact fill_arity_ok|]|constructor].
  apply ok_eqv; [constructor|apply ok_var; reflexivity|apply ok_var; reflexivity].
Qed.

Lemma bar_typed G X Y c :
  ok_tm K T G X star -> ok_tm K T G Y star -> ok_tm K T G c (eqv star X Y) ->
  ok_tm K T G (bar_ X Y c) (hom X Y).
Proof.
  intros x y comparison.
  set (P := ctx [star; star; eqv star (v 0) (v 1)]).
  assert (checked : checks P (bar_ (v 0) (v 1) (v 2)) (ob 0 1) = true)
    by (vm_compute; reflexivity).
  pose proof (snd (accepted _ _ _ checked)) as pattern.
  assert (args : ok_sub K T G (subs [X; Y; c]) P).
  { repeat apply ok_snoc; first [constructor|exact x|exact y|exact comparison]. }
  exact (tm_subst K T P G _ args eq_refl _ _ pattern).
Qed.

Lemma fill_id_substitution : ok_sub K T fill_arity (ids 5) fill_arity.
Proof. exact (ids_into K T _ _ (fun _ _ found => found) fill_arity_ok).
Qed.

Lemma fill_d_typed G s :
  ok_sub K T G s fill_arity ->
  ok_tm K T G (former (defined fill_d) d_nil s)
    (subst_ty (eqv (ob 0 1) (bar_ (v 0) (v 1) (fill_at fill_c v5)) (v 2)) s).
Proof.
  intros args. refine (ok_former K T G (defined fill_d) d_nil (fill_row fill_d) s eq_refl _ args).
  constructor; [apply ok_is_ty; [exact fill_arity_ok|]|constructor].
  assert (x : ok_tm K T fill_arity (v 0) star) by (apply ok_var; reflexivity).
  assert (y : ok_tm K T fill_arity (v 1) star) by (apply ok_var; reflexivity).
  apply ok_eqv.
  - apply ok_arr; [reflexivity|constructor|exact x|exact y].
  - apply bar_typed; [exact x|exact y|exact (fill_c_typed _ _ fill_id_substitution)].
  - apply ok_var. reflexivity.
Qed.
