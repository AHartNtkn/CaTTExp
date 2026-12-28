(* The duality D of the kernel (spec: D reverses every cell of dimension 2 and
   above, D_{≥2}) on the theory with the coherence rule for ≡ of
   Core/Contract.v. D sends every typed term to a typed term, in every table
   with the rows of the rule, given images for the other formers; the table of
   Core/ContractTable.v has none, so there nothing is assumed.
   One row is limited: D turns the cell con(p)[u, refl_u] ≡ p round, and for that
   refl has to exist at its type. This table has refl in the last gap only (the
   planar rule of the kernel has it in the middle gaps, Core/MiddleTowersKernel.v), so
   the derivations that D is applied to use (con-β) at types C in the last gap ([turnable]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Shared.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractDeep Core.ContractInduction Core.ContractShapes Core.ContractTable Core.ContractDual Core.ContractDualSide Core.ContractDualRow Core.ContractDualImages.
Import ListNotations.

Section Shapes.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
(* Every type of cells has a shape. *)
Lemma proper_code (A : Ty K) : proper A = true -> { mk | generic A = shape (fst mk) (snd mk) /\ dim A = fst mk + snd mk /\ len (poles A) = dim A + dim A }.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; cbn [proper]; try discriminate; intros h.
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
  - intros A u ix s p e. destruct (proper_code A p) as [[m k] [g [d _]]]. cbn [fst snd] in *. 
    destruct (refl_glob cell A m k u ix s g ltac:(rewrite <- (proj1 (proj2 (generic_shape A))), g; reflexivity) d e) as (D & A' & A0 & keep & -> & h). exact h.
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
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)).
(* No other former is sent to a variable. *)
Hypothesis solid_terms : forall k ix0 ix n t, terms k ix0 ix = Some (n, t) -> is_var t = false.
(* Duality is read over one-input sources: at a middle gap the generic type keeps a
   list former, which the images do not read yet (S127 (i)) *)
Hypothesis narrow : forall t, width K T t <= 1.
Local Notation D := (dual cell T name_of terms).
Hypothesis others : forall k ix r, name_of k = None -> term_rows K T k ix = Some r -> ok_all K T (given r) -> ok_all K T (map (map_premise D) (given r)) ->
  { t & (terms k ix (map_data D ix) = Some (len (arity r), t)) * ok_tm K T (map_ctx D (arity r)) t (map_ty D (result r)) }%type.

(* (con-β) at a type in the last gap *)
Definition turnable (k : K) (ix : Data K) : bool := match name_of k with Some (con_name true) => last_gaps (result_of ix) | _ => true end.
(* The table with (con-β) at these types only *)
Definition turned_table : table K := {| term_rows := fun k ix => if turnable k ix then term_rows K T k ix else None; same_name := same_name K T; same_name_sound := same_name_sound K T;
  pasting := pasting K T; coherence_case := coherence_case K T; operation_case := operation_case K T; width := width K T; width_subst := width_subst K T; width_former := width_former K T |}.
Local Notation src := turned_table.
Lemma turned_rows k ix r : term_rows K src k ix = Some r -> term_rows K T k ix = Some r.
Proof. cbn. now destruct (turnable k ix). Qed.
Lemma dual_images k ix r : term_rows K src k ix = Some r -> ok_all K src (given r) -> ok_all K T (map (map_premise D) (given r)) ->
  { t & (tm_image D k ix (map_data D ix) = Some (len (arity r), t)) * ok_tm K T (map_ctx D (arity r)) t (map_ty D (result r)) }%type.
Proof.
  intros found' all0 all'. pose proof (turned_rows _ _ _ found') as found. pose proof (Shared.same_all src T turned_rows (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl _ all0) as all. change (tm_image D k ix (map_data D ix)) with (dual_image cell T name_of terms k ix (map_data D ix)). destruct (name_of k) as [c|] eqn:nk.
  - assert (low : turnable k ix = true) by (cbn in found'; now destruct (turnable k ix)). unfold turnable in low. rewrite nk in low. apply name_of_sound in nk. subst k. rewrite rows in found. destruct c as [|co|co|co].
    + eexists. now apply (plain_image cell T rows name_refl sides shapes name_of name_of_cell terms solid_terms narrow).
    + eexists. now apply (via_image cell T rows name_refl sides shapes name_of name_of_cell terms solid_terms narrow).
    + assert (form : {G | ix = d_ty G d_nil}) by (destruct ix as [| |G [| | | |]| |]; try (exfalso; discriminate found); now exists G). destruct form as [G ->].
      eexists. now apply (eqv_image cell T rows name_refl sides name_of name_of_cell terms).
    + eexists. apply (con_image cell T rows name_refl sides name_of name_of_cell terms narrow); auto. now intros ->.
  - destruct (others k ix r nk found all all') as [t [e d]]. exists t. split; [|exact d]. unfold dual_image. now rewrite nk.
Qed.
Local Notation coherences := (dual_coherences (dual_image cell T name_of terms) src T sides sides).
(* D keeps the direction of 1-cells, so a cell between maps keeps its gap; the
   gap stays within the inputs when D does not lower the width of a source. *)
Hypothesis dual_width : forall G t, ok_tm K T G t star -> Nat.max 1 (width K T t) <= Nat.max 1 (width K T (map_tm D t)).
Lemma dual_gaps G A g : ok_ty K src G A -> gap_ok (width K T) A (S g) = true -> gap_ok (width K T) (map_ty D A) (S g) = true.
Proof.
  intros d. destruct A as [|B t u [|g']|B t u]; try (cbn [gap_ok]; discriminate);
    [rewrite step_arr|rewrite step_gap]; destruct B as [|B' t' u' g''|B' t' u']; cbn [dim back Nat.eqb negb]; try destruct (back _); cbn [gap_ok]; intros e;
    first [exact e | discriminate | apply Nat.leb_le in e; apply Nat.leb_le; (eapply Nat.le_trans; [exact e|]); apply (dual_width G); inversion d; subst; eapply (Shared.same_tm src T turned_rows (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl); eassumption | (destruct g''; [rewrite step_arr|rewrite step_gap]; destruct (back _); exact e) | (rewrite step_eqv; destruct (back _); exact e)].
Qed.
(* D of a derivation is a derivation. *)
Definition dual_ok_ctx := map_ok_ctx D src T coherences dual_gaps dual_images.
Definition dual_ok_ty := map_ok_ty D src T coherences dual_gaps dual_images.
Definition dual_ok_tm := map_ok_tm D src T coherences dual_gaps dual_images.
Definition dual_ok_sub := map_ok_sub D src T coherences dual_gaps dual_images.
End Duality.

(* The table with the coherence rule and nothing else *)
Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation T := (kernel_table eq_name eq_sound).
Definition rule_of (k : named N) : option coh_name := match k with rule c => Some c | defined _ => None end.
Definition kernel_dual : @table_map (named N) (named N) := dual rule T rule_of (fun _ _ _ => None).
Theorem kernel_dual_ok G t A : ok_tm (named N) (turned_table T rule_of) G t A -> ok_tm (named N) T (map_ctx kernel_dual G) (map_tm kernel_dual t) (map_ty kernel_dual A).
Proof.
  apply (dual_ok_tm rule T).
  - reflexivity.
  - exact (same_named_refl eq_name eq_refl_).
  - repeat split.
  - reflexivity.
  - intros [c|n] c'; [now intros [= ->]|discriminate].
  - discriminate.
  - intros; apply le_n.
  - intros [c|n] ix r none; discriminate.
  - intros; apply le_n.
Qed.
End Kernel.
