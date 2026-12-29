(* ⊤, discarding an input, tensors, homs, and the core (spec/kernel-summary.md §§6, 8). Definitions only: (prod) enters as the
   operation symbols 0 and 1, whose types are in Operations.v. *)
From CaTTExp.Kernel Require Export Structures.
Local Abbreviation v := var.

Definition top_sg : sg := Sg Last [carrier].
Definition top : tm := gen top_sg 0.
Definition bang (X : tm) : tm := lft top_sg [X] 0.                                (* ! : X → ⊤ *)
(* f ≡ g for f, g : X → ⊤, by (unit): both are ≡ to [X] *)
Definition to_bang (X f : tm) : tm := con (ordinary_motive (eLift top_sg [X])) (eqT (maps [wk 1 X] top) (bang (wk 1 X)) (var 0)) (reflT (maps [X] top) (bang X)) [f].
Definition top_eq (X f g : tm) : tm := glue (last_gap (view (maps [X] top))) [bang X; f; g] [(0, 1, to_bang X f); (0, 2, to_bang X g)] 1 2.
Definition point_sg : sg := Sg First [field (maps [] (v 0)) []; carrier].          (* μ(X, x : ( ▸ X)) *)
Definition point : tm := gen point_sg 0.

(* The residuals A\C and C/A with their evaluations (A, A\C ▸ C) and (C/A, A ▸ C) *)
Definition res_sg (left : bool) (A C : tm) : sg :=
  sig Last 2 [carrier; op_ (maps (if left then [v 0; v 2] else [v 2; v 0]) (v 1))] [A; C].
Definition resid (left : bool) (A C : tm) : tm := gen (res_sg left A C) 0.
Definition eval_at (left : bool) (A C : tm) (Ws : list tm) (f : tm) : tm :=     (* f ; υ, with f in the slot of the residual *)
  let R := resid left A C in
  term (whisk (if left then [None; Some (Ws, f)] else [Some (Ws, f); None]) None (map_cel (if left then [A; R] else [R; A]) C (gen (res_sg left A C) 1))).

(* The types of (prod): an inverse of μ(X, x : ( ▸ X)) → ⊤ *)
Definition prod0 (c : tm) : ty * ty := (Inv1 point top, Inv2 point top (bang point) c).
Definition back (X Y c : tm) : tm := gencoh [star; star; eqT star (v 0) (v 1)] (maps [v 1] (v 0)) [X; Y; c].      (* the map Y → X of c : X ≡ Y *)
(* the projections (A, B ▸ A) and (A, B ▸ B), which discard an input: B → ⊤ → ⟦x⟧ → A\A, x ↦ 1_A *)
Definition discard (left : bool) (A B : tm) : tm :=
  let R := resid left A A in let f := lft point_sg [res left A A [] (id_ob A) 0; R] 0 in
  eval_at left A A [B] (thenm B point R (thenm B top point (bang B) (back point top (op 0 []))) f).
Definition proj1 (A B : tm) : tm := discard true A B.
Definition proj2 (A B : tm) : tm := discard false B A.

Definition tensor_sg (A B : tm) : sg := sig First 2 [carrier; op_ (maps [v 0; v 1] (v 2))] [A; B].
Definition tensor (A B : tm) : tm := gen (tensor_sg A B) 0.
(* N ↓ X and X ↓ N for maps n : N → P and x : X → P, with r in the gap g. The leg to the source of r comes first *)
Definition comma_ob_sg (flip : bool) (g : nat) (N X P n x : tm) : sg :=
  let leg i X x := thenm (v 5) X (v 2) (v i) x in let P_ := maps [v 5] (v 2) in
  sig Last 5 (if flip then [carrier; op_ (maps [v 5] (v 1)); op_ (maps [v 5] (v 0)); op_ (cell To g P_ (leg 6 (v 1) (v 4)) (leg 7 (v 0) (v 3)))]
              else [carrier; op_ (maps [v 5] (v 0)); op_ (maps [v 5] (v 1)); op_ (cell To g P_ (leg 6 (v 0) (v 3)) (leg 7 (v 1) (v 4)))]) [N; X; P; n; x].
Definition comma_leg (flip : bool) : nat := if flip then 1 else 2.               (* the entry that is the leg to X *)
(* A × B, as A ↓ B over ⊤, so that A may be a carrier. Its entry 1 is the map to A and its entry 2 the map to B *)
Definition times_sg (A B : tm) : sg := comma_ob_sg true 1 B A top (bang B) (bang A).
Definition times (A B : tm) : tm := gen (times_sg A B) 0.
(* W → A × B from W → A and W → B *)
Definition pairing (A B W a b : tm) : tm :=
  let H := set_gap 1 (view (maps [W] top)) in let f := thenm W A top a (bang A) in let g := thenm W B top b (bang B) in
  lft (times_sg A B) [arrow_of H f g (top_eq W f g); b; a; W] 0.
Definition can (A B : tm) : tm :=                                                   (* A ⊗ B → A × B *)
  let T := tensor_sg A B in pairing A B (gen T 0) (lft T [proj1 A B; A] 0) (lft T [proj2 A B; B] 0).

(* Core(Y) := ∀(X; ι : X → Y; k, k′ : X × I → X ⊗ I, k ; can ≡ 1, can ; k′ ≡ 1). X × I is X ↓ I over ⊤. The last cell has the
   tensor X ⊗ I as its source, so it is an entry from the list (X, I) *)
Definition core_sg (Y : tm) : sg :=
  let X := v 1 in let XI := times X I_ in let T := tensor X I_ in let m := gen (tensor_sg X I_) 1 in
  let on f := term (postc (map_cel [X; I_] T m) T f) in
  sig Last 1 [carrier; op_ (maps [X] (v 0)); op_ (maps [XI] T); op_ (maps [XI] T);
    op_ (eqT (maps [XI] XI) (thenm XI T XI (v 3) (can X I_)) (id_ob XI)); op_ (eqT (maps [X; I_] T) (on (thenm T XI T (can X I_) (v 4))) m)] [Y].
Definition core (Y : tm) : tm := gen (core_sg Y) 0.
Definition incl (Y : tm) : tm := gen (core_sg Y) 1.
