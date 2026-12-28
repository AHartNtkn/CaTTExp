(* The duality D (Core/ContractDual.v) on the coherence rule with multimap heads,
   as the kernel's table has it (Core/Kernel.v: coh_rows_with rule same_head
   in_patterns accept, with the planar cases of Core/PlanarTree.v).

   Core/ContractDual.v sends a plain coherence to the coherence over the dual
   pattern, reordered by the dual pasting order (pcd, pcq of PasteDual.v), and
   the rule's own `arranged` puts the contracted Δ of the image into that order.
   A planar pattern has multimap heads, so it is not pure: `arranged` leaves it
   in the order of Δ. [word_case] reads the pattern as a CaTT context Θ′, the chain
   of its input word (word_reading), so mapped in place it can be read in the wrong
   order, and the globular rule refuses the reading (the operation case, coh_case
   and cell_case read no order).

   So here the image of a planar coherence coh_{Δ,A}[s] is the coherence over Δ*,
   the mapped Δ with its entries permuted, at the permuted arguments:
     Θ′ := the reading of the pattern (Γ₀, A₀), with the position in Γ₀ of each
           of its entries;
     σ  := pcq on Θ′, moved to the positions of Γ₀ and along keep to those of Δ;
     Δ* := the entry σ(e) of D(Δ) at e, renamed by σ⁻¹;   A* := D(A) renamed.
   A pattern whose type has no cells under it is read by no order; its image is the
   coherence at the mapped index. A pattern with only coherence heads that is a pasting
   context has the image of Core/ContractDual.v.
   This is the image of a raw CaTT coherence (DualCoh.v, coh_dual) for a context
   read through the tree. The term is a coherence over Δ* whose arguments are the
   variables of D(Δ), so it is a term over D(Δ), as an image must be.

   Checked here: the definition. ContractDualPlanarExamples.v checks that D sends
   each of the 20 accepted planar patterns of PlanarTreeExamples.v to a typed
   term at the dual type. Not yet proved: that it does so for every pattern, which
   is what Core/ContractDuality.v needs to be stated at the kernel's table
   (notes/open-issues.md S129). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require PasteDual.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.Multimap Core.PlanarTree Core.ContractDual.
Import ListNotations.

Section Planar.
Context {K : Type} (rule_ : coh_name -> K) (T : table K) (view_ : K -> option mm_name).
Local Notation same := (same_name K T).
Context (name_of : K -> option coh_name) (terms : K -> Data K -> Data K -> option (nat * Tm K)).

(* The reading Θ′ of a planar pattern, with the position in Γ₀ of each entry of Θ′
   that is an entry of Γ₀ (the others are the objects that the reading adds) *)
Definition reading (G0 : Ctx K) (A0 : Ty K) : option (Ctx K * (nat -> option nat)) :=
  match Generic.word_reading rule_ same view_ G0 A0 with
  | Some (Th, _, pos) => Some (Th, fun t => match nth_error pos t with Some (Some e) => Some e | _ => None end)
  | None => None end.
Fixpoint find_pos (pos : nat -> option nat) (e : nat) (n : nat) : option nat := match n with
  | 0 => None | S n => match pos n with Some e' => if Nat.eqb e e' then Some n else find_pos pos e n | None => find_pos pos e n end end.
(* σ e: the old entry at the new position e;  τ i: the new position of the old entry i *)
Definition perms (G0 : Ctx K) (A0 : Ty K) : (nat -> nat) * (nat -> nat) :=
  match reading G0 A0 with
  | Some (Th, pos) =>
      let P := plain_ctx Th in let q := PasteDual.pcq P in let qi := PasteDual.pcq (PasteDual.pcd P) in let n := len Th in
      ((fun e => match find_pos pos e n with Some t => match pos (q t) with Some e' => e' | None => e end | None => e end),
       (fun i => match find_pos pos i n with Some t => match pos (qi t) with Some e' => e' | None => i end | None => i end))
  | None => (fun e => e, fun i => i) end.
Definition renaming (tau : nat -> nat) (n : nat) : Sub K := arguments (map (fun i => var (tau i)) (seq 0 n)).
Definition re_ctx (G' : Ctx K) (sg tau : nat -> nat) : Ctx K :=
  fold_left (fun G e => extend G (match lookup G' (sg e) with Some B => subst_ty B (renaming tau (len G')) | None => star end)) (seq 0 (len G')) empty.
Definition var_at (s : Sub K) (e : nat) : nat := match sub_lookup s e with var x => x | _ => e end.
Fixpoint find_in (keep : Sub K) (x : nat) (n : nat) : option nat := match n with
  | 0 => None | S n => if Nat.eqb (var_at keep n) x then Some n else find_in keep x n end.
(* A permutation of the positions of Γ₀, moved along keep to those of Δ *)
Definition lift_perm (keep : Sub K) (p : nat -> nat) (x : nat) : nat :=
  match find_in keep x (sub_len keep) with Some e => var_at keep (p e) | None => x end.

(* The image of a plain coherence: as in Core/ContractDual.v for a pure pattern,
   and over Δ* for a planar one *)
Definition plain_dual_planar (ix0 ix : Data K) : Tm K :=
  match ix0, ix with
  | d_ctx D _ (d_ty _ (d_ctx G0 _ (d_ty A0 (d_sub keep _)))), d_ctx D' _ (d_ty A' _) =>
      if mixed_ctx rule_ same G0 && is_pasting G0 then plain_dual rule_ T ix0 ix
      else if Generic.wcell A0 then let '(sg, tau) := perms G0 A0 in
        let sD := lift_perm keep sg in let tD := lift_perm keep tau in let n := len D' in
        coh_ rule_ (re_ctx D' sD tD) (subst_ty A' (renaming tD n)) (renaming sD n)
      else former (rule_ plain_name) ix (ids (len D'))
  | _, _ => plain_dual rule_ T ix0 ix end.
Definition planar_image (k : K) (ix0 ix : Data K) : option (nat * Tm K) := match name_of k with
  | Some plain_name => Some (len (arity_of ix), plain_dual_planar ix0 ix)
  | _ => dual_image rule_ T name_of terms k ix0 ix end.
Definition planar_dual : @table_map K K := dual_map planar_image.
End Planar.
