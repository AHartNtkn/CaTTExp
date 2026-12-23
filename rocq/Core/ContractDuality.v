(* The duality D of the kernel (spec: D reverses every cell of dimension 2 and
   above, D_{≥2}) on the theory with the coherence rule for ≡ of
   Core/Contract.v. D sends every typed term to a typed term, in every table
   with the rows of the rule, given images for the other formers; the table of
   Core/ContractTable.v has none, so there nothing is assumed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractDeep Core.ContractInduction Core.ContractShapes Core.ContractTable Core.ContractDual Core.ContractDualSide Core.ContractDualRow Core.ContractDualImages.
Import ListNotations.

Section Shapes.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
(* Every type of cells has a shape. *)
Lemma proper_code (A : Ty K) : proper A = true -> { mk | generic A = shape (fst mk) (snd mk) /\ dim A = fst mk + snd mk /\ len (poles A) = dim A + dim A }.
Proof.
  induction A as [|B IH t u|B IH t u|]; cbn [proper]; try discriminate; intros h.
  - now exists (0, 0).
  - exists (dim (arr B t u), 0). destruct (arrows_shape (arr B t u) h) as (m & g & d & l). cbn [fst snd]. rewrite l, d, Nat.add_0_r. now split.
  - destruct (IH h) as [[m k] [g [e l]]]. exists (m, S k). cbn [fst snd] in *. destruct (sphere_eqv B t u) as [-> [-> _]]. cbn [shape dim len]. rewrite g, l, e. split; [reflexivity|]. split; lia.
Qed.
Lemma shapes : shapes_good cell T.
Proof.
  constructor.
  - intros A p. destruct (proper_code A p) as [[m k] [g _]]. apply (shape_facts cell T A). rewrite g. apply refl_every; auto.
  - intros A p star_. destruct (proper_code A p) as [[m k] [g [e _]]]. cbn [fst snd] in *. apply (shape_facts cell T A). rewrite g. apply pattern_every; auto. rewrite <- e. now destruct A.
  - intros A p. destruct (proper_code A p) as [[m k] [g _]]. cbn [fst snd] in *. destruct (generic_shape A) as [_ [ep _]]. pose proof (shape_ok T m k) as h. rewrite <- g, ep in h. exact h.
Qed.
End Shapes.

Section Duality.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = coh_rows cell (same_name K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation shapes := (shapes cell T (has_rows cell T rows) name_refl).
Hypothesis sides : (pasting K T = is_pasting) /\ (coherence_case K T = gray_coherence) /\ (operation_case K T = gray_operation).


(* The images of the other formers *)
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (name_of_sound : forall k c, name_of k = Some c -> k = cell c).
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)) (types_ : K -> Data K -> option (nat * Ty K)).
Hypothesis type_image : forall k ix n A, types_ k ix = Some (n, A) -> exists l iy s, A = tformer l iy s.
(* No other former is sent to a variable. *)
Hypothesis solid_terms : forall k ix0 ix n t, terms k ix0 ix = Some (n, t) -> is_var t = false.
Local Notation D := (dual cell T name_of terms types_).
Hypothesis others : forall k ix r, name_of k = None -> term_rows K T k ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise D) (given r)) ->
  { t & (terms k ix (map_data D ix) = Some (len (arity r), t)) * ok_tm K T (map_ctx D (arity r)) t (map_ty D (result r)) }%type.
Hypothesis other_types : forall k ix r, type_rows K T k ix = Some r -> ok_all K T (type_given r) -> ok_all K T (map (map_premise D) (type_given r)) ->
  { A & (types_ k (map_data D ix) = Some (len (type_arity r), A)) * ok_ty K T (map_ctx D (type_arity r)) A }%type.

Lemma dual_images k ix r : term_rows K T k ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise D) (given r)) ->
  { t & (tm_image D k ix (map_data D ix) = Some (len (arity r), t)) * ok_tm K T (map_ctx D (arity r)) t (map_ty D (result r)) }%type.
Proof.
  intros found all all'. change (tm_image D k ix (map_data D ix)) with (dual_image cell T name_of terms k ix (map_data D ix)). destruct (name_of k) as [c|] eqn:nk.
  - apply name_of_sound in nk. subst k. rewrite rows in found. destruct c as [|co|co].
    + eexists. now apply (plain_image cell T rows name_refl sides shapes name_of name_of_cell terms types_ type_image solid_terms).
    + eexists. now apply (via_image cell T rows name_refl sides shapes name_of name_of_cell terms types_ type_image solid_terms).
    + assert (form : {G | ix = d_ty G d_nil}) by (destruct ix as [| |G [| | | |]| |]; try (exfalso; discriminate found); now exists G). destruct form as [G ->].
      eexists. now apply (eqv_image cell T rows name_refl sides name_of name_of_cell terms types_ type_image).
  - destruct (others k ix r nk found all all') as [t [e d]]. exists t. split; [|exact d]. unfold dual_image. now rewrite nk.
Qed.
Local Notation coherences := (dual_coherences (dual_image cell T name_of terms) types_ T T sides sides).
(* D of a derivation is a derivation. *)
Definition dual_ok_ctx := map_ok_ctx D T T coherences dual_images other_types.
Definition dual_ok_ty := map_ok_ty D T T coherences dual_images other_types.
Definition dual_ok_tm := map_ok_tm D T T coherences dual_images other_types.
Definition dual_ok_sub := map_ok_sub D T T coherences dual_images other_types.
End Duality.

(* The table with the coherence rule and nothing else *)
Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation T := (kernel_table eq_name eq_sound).
Definition rule_of (k : named N) : option coh_name := match k with rule c => Some c | defined _ => None end.
Definition kernel_dual : @table_map (named N) (named N) := dual rule T rule_of (fun _ _ _ => None) (fun _ _ => None).
Theorem kernel_dual_ok G t A : ok_tm (named N) T G t A -> ok_tm (named N) T (map_ctx kernel_dual G) (map_tm kernel_dual t) (map_ty kernel_dual A).
Proof.
  apply (dual_ok_tm rule T).
  - reflexivity.
  - exact (same_named_refl eq_name eq_refl_).
  - repeat split.
  - reflexivity.
  - intros [c|n] c'; [now intros [= ->]|discriminate].
  - discriminate.
  - discriminate.
  - intros [c|n] ix r none; discriminate.
  - discriminate.
Qed.
End Kernel.
