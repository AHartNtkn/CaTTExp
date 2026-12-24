(* Reconstruct a map into a pullback from its displayed cone. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.PointMorphisms Core.LastLifts Core.Cells.
From CaTTExp Require Core.PullLiftLoops Core.PullLifts.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation turn := (turn cell).
Local Abbreviation pre_ := (pre_ cell).
Local Abbreviation post_ := (post_ cell).
Local Abbreviation path := (path cell).
Local Abbreviation assoc := (assoc cell).

Local Abbreviation E := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation p := (v 2).
Local Abbreviation R := (v 3).
Local Abbreviation u := (v 4).
Local Abbreviation W := (v 5).
Local Abbreviation P := (pull st E B p R u).
Local Definition q := mp W P (v 6).
Local Definition left := mp P E (p_up st E B p R u).
Local Definition right := mp P R (p_down st E B p R u).
Local Definition m := mp E B p.
Local Definition n := mp R B u.
Definition pullback_reconstruction_context :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; hom W P].
Definition reconstructed_left := tm (cmp q left).
Definition reconstructed_right := tm (cmp q right).

Local Definition defining_cell :=
  eqn P B (tm (cmp left m)) (tm (cmp right n)) (p_cell st E B p R u).
Definition reconstructed_cell :=
  pf (path (post_ (same cell (cmp q left)) m)
    [assoc q left m; pre_ q defining_cell; turn (assoc q right n);
      turn (post_ (same cell (cmp q right)) n)]).
Definition reconstructed_map :=
  pair_ st E B p R u W reconstructed_left reconstructed_right reconstructed_cell.

Definition pullback_reconstruction :=
  let ps := [E; B; p; R; u] in
  let original := [P; tm left; tm right; pf defining_cell] in
  let canonical := [W; reconstructed_left; reconstructed_right; reconstructed_cell] in
  let lifted := pair_ st E B p R u P (tm left) (tm right) (pf defining_cell) in
  let unit := eqn P P lifted (tm (id_ P))
    (last_unit st cell bare_same (@multimap Empty_set) 5 PullLifts.PS ps) in
  let compatibility := eqv (hom W B)
    (tm (cmp (cmp q left) m)) (tm (cmp (cmp q right) n)) in
  let args := subs (ps ++ canonical ++ original ++
    [tm q; pf (same cell (cmp q left)); pf (same cell (cmp q right));
      refl_ cell compatibility reconstructed_cell]) in
  let fused := eqn W P (tm (cmp q (mp P P lifted))) reconstructed_map
    (subst_tm PullLiftLoops.PFs args) in
  pf (path (turn (one_r cell q)) [turn (pre_ q unit); fused]).

Theorem pullback_reconstruction_ok :
  ok_tm K bare_kernel pullback_reconstruction_context pullback_reconstruction
    (eqv (hom W P) (tm q) reconstructed_map).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions pullback_reconstruction_ok.
