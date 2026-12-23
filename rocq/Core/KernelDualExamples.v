(* The claim (H) of notes/open-issues.md S129, at examples of the bare kernel.
   (H): a plain row of the kernel at an index that passes the strict test of
   Core/ContractStrict.v is the globular row. As first worded (coherence heads
   only in Δ and A) it is false: the planar rule also reads a cell in another gap
   than the last, and a coherence inside a type of Δ by its value, and the
   globular rule reads neither. The strict test asks Δ to hold variables only,
   with every cell in the last gap, and refuses both. At the eight examples of
   [agreeing], all accepted by the planar rule, the strict test passes and the
   globular rule gives the same row. At [tails] it passes and the rules differ,
   because the planar rule is wrong there (S136). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.ContractStrict Core.Multimap Core.Kernel.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation T := bare_kernel.
Local Abbreviation rl := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation sm := (same_name K T).
Definition cx (As : list (Ty K)) : Ctx K := fold_left (@extend K) As empty.
Definition c_ D A := coh_ rl D A (ids (len D)).
Definition v : nat -> Tm K := var.
Definition ar a b : Ty K := arr star (v a) (v b).
Definition ixof (t : Tm K) := match t with former _ ix _ => Some ix | _ => None end.
Definition has {X} (o : option X) : bool := match o with Some _ => true | None => false end.
(* planar row, globular row, strict test *)
Definition verdict D A : bool * bool * bool := match ixof (c_ D A) with
  | Some ix => (has (term_rows K T (rl plain_name) ix), has (coh_rows rl sm plain_name ix), wm_data rl sm true ix) | None => (false, false, false) end.

(* x, y : ⋆, f g h : (x ▸ y), a : f ⇒ g and b : g ⇒ h in the first gap; their composite *)
Definition hom1 : Ty K := arr star (objlist mm [0]) (v 1).
Definition first_gap := cx [star; star; hom1; hom1; hom1; arrg hom1 (v 2) (v 3) 1; arrg hom1 (v 3) (v 4) 1].
Example first_gap_planar_only : verdict first_gap (arrg hom1 (v 2) (v 4) 1) = (true, false, false). Proof. vm_compute. reflexivity. Qed.
(* x, y, f g : x → y, a : |f| ⇒ g with |f| the unary composite of f, and a coherence a ⇒ a over it, *)
Definition unary := c_ (cx [star; star; ar 0 1]) (ar 0 1).
Definition inside := cx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) unary (v 3)].
(* Its Δ and A have coherence heads only, in the last gap, so the planar rule reads it as
   the globular one (PlanarTree.v, classic), which refuses it: the cell is a substitution
   instance of the one over a variable in place of |f|. *)
Example inside_refused : verdict inside (arr (ar 0 1) (v 2) (v 3)) = (false, false, false). Proof. vm_compute. reflexivity. Qed.

(* Where the strict test passes, the two rules agree *)
Definition P2 := cx [star; star; ar 0 1; star; ar 1 3].
Definition comp := c_ P2 (ar 0 3).
Definition disk1 := cx [star; star; ar 0 1].
Definition with_eqv := cx [star; star; ar 0 1; ar 0 1; eqv (ar 0 1) (v 2) (v 3)].
Definition agreeing : list (Ctx K * Ty K) := [
  (P2, arr (ar 0 3) comp comp); (P2, eqv (ar 0 3) comp comp); (P2, ar 0 3);
  (disk1, arr (ar 0 1) (c_ disk1 (ar 0 1)) (v 2)); (disk1, arr (ar 0 1) (v 2) (c_ disk1 (ar 0 1)));
  (cx [star; star; ar 0 1; ar 0 1; arr (ar 0 1) (v 2) (v 3)], arr (ar 0 1) (v 2) (v 3));
  (with_eqv, arr (ar 0 1) (v 2) (v 3)); (with_eqv, arr (ar 0 1) (v 3) (v 2))].
Example strict_agrees : map (fun p => verdict (fst p) (snd p)) agreeing = repeat (true, true, true) (length agreeing). Proof. vm_compute. reflexivity. Qed.

(* S136, found while testing (H): from α : f ⇒ f' the planar rule typed
   f;g ⇒ f';g' for any g g' : y → z. `word_case` read both composites through
   the first node of the vertex z only, so as f and f'. Repaired: a vertex that
   the reading does not cover has one node (`word_reading`), and the cell is
   refused. *)
Definition args (l : list nat) : Sub K := arguments (map v l).
Definition comp_at (a b c f g : nat) : Tm K := match comp with former k ix _ => former k ix (args [a; b; f; c; g]) | t => t end.
Definition tails := cx [star; star; star; ar 0 1; ar 0 1; arr (ar 0 1) (v 3) (v 4); ar 1 2; ar 1 2].
Definition tails_ty := arr (ar 0 2) (comp_at 0 1 2 3 6) (comp_at 0 1 2 4 7).
Example parallel_tails_refused : checks K T 10 tails (c_ tails tails_ty) tails_ty = false. Proof. vm_compute. reflexivity. Qed.
Example parallel_tails_verdict : verdict tails tails_ty = (false, false, true). Proof. vm_compute. reflexivity. Qed.
