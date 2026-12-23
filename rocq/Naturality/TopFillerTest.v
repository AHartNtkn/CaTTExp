From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Syntax TypingWith GrayMarks Kernel.Names Kernel.Marks Naturality.Glue Naturality.Cylinder
  Naturality.Lid Naturality.Triangle Naturality.LidTwo Naturality.TopFiller.
Import ListNotations.

(* Evaluated checks, not theorems: the build fails if any of them changes. *)
Local Notation K := kernel_name.
Definition Kf := kernel_filler 6.
Definition accepts ms (G : Ctx K) (c : cell) : bool :=
  match infer_term 1 no_definitions ms G (fst c) with Some A => eqb_ty K kernel_name_eqb A (snd c) | None => false end.
Definition sel_of n (chosen : list nat) : Sel := map (fun i => existsb (Nat.eqb i) chosen) (seq 0 n).

(* The filler of the composite of two discs, with type exactly cyl_ty, and with
   no mark on anything. *)
Definition composite_ok p q k chosen : bool :=
  let Q := glue p q k in let B := glue_ty p q k in let Y := sel_of (len Q) chosen in
  accepts [] (cyl_ctx Kf Q Y) (Kf Q B Y, cyl_ty Kf (gen Y) (coh_id Q B) B).
(* Vertical composites of cells of dimension 1 to 4, everything from the
   boundary of the two cells up selected. *)
Example vertical_ok : composite_ok 1 1 0 [0;1;2;3;4] && composite_ok 2 2 1 [2;3;4;5;6] &&
  composite_ok 3 3 2 [4;5;6;7;8] && composite_ok 4 4 3 [6;7;8;9;10] = true.
Proof. vm_compute. reflexivity. Qed.
(* Whiskers of θ, with θ and its source and target selected *)
Example whisker_left_ok : composite_ok 1 2 0 [4;5;6] && composite_ok 1 3 0 [6;7;8] && composite_ok 2 3 1 [6;7;8] &&
  composite_ok 2 4 1 [8;9;10] = true.
Proof. vm_compute. reflexivity. Qed.
Example whisker_right_ok : composite_ok 2 1 0 [2;3;4] && composite_ok 3 1 0 [4;5;6] && composite_ok 3 2 1 [4;5;6] &&
  composite_ok 4 3 2 [6;7;8] = true.
Proof. vm_compute. reflexivity. Qed.
(* The filler is inv when the squares of the selected top cells are. *)
Definition composite_inv p q k chosen tops : bool :=
  let Q := glue p q k in let B := glue_ty p q k in let Y := sel_of (len Q) chosen in
  let ms := map (fun i => (base_of Y i + 2, inv)) tops in
  accepts ms (cyl_ctx Kf Q Y) (Kf Q B Y, cyl_ty Kf (gen Y) (coh_id Q B) B) &&
  jinv (judge_term no_definitions ms (cyl_ctx Kf Q Y) (Kf Q B Y)).
Example fillers_inv : composite_inv 3 3 2 [4;5;6;7;8] [6;8] && composite_inv 1 3 0 [6;7;8] [8] &&
  composite_inv 2 3 1 [6;7;8] [8] && composite_inv 3 1 0 [4;5;6] [6] && composite_inv 3 2 1 [4;5;6] [6] = true.
Proof. vm_compute. reflexivity. Qed.
Example filler_not_inv : composite_inv 2 3 1 [6;7;8] [] = false.
Proof. vm_compute. reflexivity. Qed.

(* The cylinders of the cone over (x, y, f, g, α : f ⇒ g), with the legs selected
   and no marks: p_x ∗ f, p_x ∗ α, and p_f · (p_x ∗ α). *)
Example cone_ok : composite_ok 1 1 0 [2] && composite_ok 1 2 0 [2] && composite_ok 2 2 1 [2;3;4;5;6] = true.
Proof. vm_compute. reflexivity. Qed.
(* α ∗ h with only h selected goes the other way: with no marks there is none. *)
Example right_leg_needs_mark : composite_ok 2 1 0 [6] = false.
Proof. vm_compute. reflexivity. Qed.
(* The boundary selected from a lower dimension up: vertical composites, and a
   (j+1)-cell followed by a (j+2)-cell along j. No opposites are used. *)
Definition plain_ok p q k m : bool :=
  let Kf := top_filler kernel_name_eqb (fun _ => junk) 6 in
  let Q := glue p q k in let B := glue_ty p q k in let Y := sel_of (len Q) (seq (2 * m) (len Q - 2 * m)) in
  accepts [] (cyl_ctx Kf Q Y) (Kf Q B Y, cyl_ty Kf (gen Y) (coh_id Q B) B).
Example deep_ok : plain_ok 2 2 1 0 && plain_ok 3 3 2 1 && plain_ok 1 2 0 0 && plain_ok 2 3 1 1 = true.
Proof. vm_compute. reflexivity. Qed.
(* A selection that is not covered *)
Example not_covered : composite_ok 1 1 0 [2;3;4] = false.
Proof. vm_compute. reflexivity. Qed.

(* The interchanger of ρ and G, natural in G. It needs the reverse coherence, so
   ρ must be inv. Context: x y e₀ e₁ ρ z g₀ g₁ G. *)
Definition two_columns : Ctx K := glue 2 2 0.
Definition rho : cell := ctx_cell two_columns 4.
Definition G : cell := ctx_cell two_columns 8.
Definition interchanger : cell := fst (by_coh [face rho; face G]
  (fun e => [cc 0 (fst e 0 0) (snd e 1 0); cc 0 (snd e 0 0) (fst e 1 1)])
  (fun e => [cc 0 (snd e 0 0) (fst e 1 0); cc 0 (fst e 0 1) (snd e 1 0)])).
Definition moved ms (c : cell) : bool :=
  let Y := sel_of 9 [8] in
  accepts ms (cyl_ctx Kf two_columns Y) (cyl Kf (gen Y) (fst c), cyl_ty Kf (gen Y) (fst c) (snd c)).
Example interchanger_ok : accepts [] two_columns interchanger && moved [(4, inv)] interchanger = true.
Proof. vm_compute. reflexivity. Qed.
Example interchanger_inv : let Y := sel_of 9 [8] in
  jinv (judge_term no_definitions [(4, inv)] (cyl_ctx Kf two_columns Y) (cyl Kf (gen Y) (fst interchanger))) = true.
Proof. vm_compute. reflexivity. Qed.
Example interchanger_needs_mark : moved [] interchanger = false.
Proof. vm_compute. reflexivity. Qed.
