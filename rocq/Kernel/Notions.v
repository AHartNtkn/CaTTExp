(* Notions that the sheet defines and that no rule mentions: maps of fibrations (§7), object data (§§6, 9), the free groupoid (§8) and
   the instances of §6 *)
From CaTTExp.Kernel Require Export Operations.
Local Abbreviation v := var.
Definition idc (c : cel) : cel := Cel (with_face (hom_of c) To (term c) (term c)) (idt (hom_of c) (term c)).

(* ** Instances. Pullbacks, commas and the residuals are in Limits.v and Core.v *)
Definition hom_sg (C x y : tm) : sg :=                                                                          (* Hom_C(x, y), x y : ⊤ → C *)
  sig Last 3 [carrier; op_ (cell To 1 (maps [v 3] (v 0)) (thenm (v 3) top (v 0) (bang (v 3)) (v 1)) (thenm (v 3) top (v 0) (bang (v 3)) (v 2)))] [C; x; y].
Definition functions_sg (A C : tm) : sg := sig Last 2 [carrier; op_ (maps [times (v 2) (v 0)] (v 1))] [A; C].            (* A\ᵐC *)
Definition sum_sg (A B : tm) : sg := sig First 2 [carrier; op_ (maps [v 0] (v 2)); op_ (maps [v 1] (v 2))] [A; B].
Definition pushout_sg (C A B f g : tm) : sg := sig First 5 [carrier; op_ (maps [v 1] (v 5)); op_ (maps [v 2] (v 5));
  op_ (eqT (maps [v 0] (v 5)) (thenm (v 0) (v 1) (v 5) (v 3) (v 6)) (thenm (v 0) (v 2) (v 5) (v 4) (v 7)))] [C; A; B; f; g].
Definition circle_sg : sg := sig First 0 [carrier; op_ (maps [top] (v 0)); op_ (eqT (maps [top] (v 0)) (v 1) (v 1))] [].
Definition streams_sg (A : tm) : sg := sig Last 1 [carrier; op_ (maps [v 1] (v 0)); op_ (maps [v 1] (v 1))] [A].
(* ⟦Θ⟧ for a globular context Θ: its objects are the points ( ▸ X) *)
Fixpoint placed_in (X : tm) (A : ty) : ty := match A with
  | star => maps [] X | maps Xs Z => cell To 0 (maps [] X) (hd (v 0) Xs) Z | cell k _ A t u => cell k 0 (placed_in X A) t u end.
Fixpoint free_entries (Θ : list ty) : list entry := match Θ with [] => [carrier] | A :: Θ => field (placed_in (v (length Θ)) A) [] :: free_entries Θ end.
Definition free_sg (Θ : list ty) : sg := Sg First (free_entries Θ).

(* ** Universal cells. P_m(C) has the universal pairs of parallel cells of the levels 0, …, m − 1 between maps to C, with their cells in the
   gap g, and C_kC the universal k-cell. In the list of entries, C is the entry 0, the apex the entry 1, and the pair i the entries
   2i + 2 and 2i + 3 *)
Fixpoint level_ty (g k : nat) (W C : tm) (pair_ : nat -> tm * tm) : ty := match k with 0 => maps [W] C
  | S k => cell To g (level_ty g k W C pair_) (fst (pair_ k)) (snd (pair_ k)) end.
Definition pair_at (k i : nat) : tm * tm := (v (2 * i + 2), v (2 * i + 3)).
Definition pairs (g m : nat) : list entry := flat_map (fun i => repeat (op_ (level_ty g i (v 1) (v 0) (pair_at 0))) 2) (seq 0 m).
Definition parallel_sg (g m : nat) (C : tm) : sg := sig Last 1 (carrier :: pairs g m) [C].                                      (* P_m(C) *)
Definition cell_sg (g k : nat) (C : tm) : sg := sig Last 1 (carrier :: pairs g k ++ [op_ (level_ty g k (v 1) (v 0) (pair_at 0))]) [C].
Definition cell_object (g k : nat) (C : tm) : tm := match k with 0 => C | _ => gen (cell_sg g k C) 0 end.                      (* C_kC *)
Definition ends (g k : nat) (C : tm) (i : nat) : tm * tm := (gen (cell_sg g k C) (2 * i + 1), gen (cell_sg g k C) (2 * i + 2)).
Definition ev (g k : nat) (C : tm) : cel :=                                                                                       (* ev_k *)
  match k with 0 => map_cel [C] C (id_ob C) | _ => Cel (view (level_ty g k (cell_object g k C) C (ends g k C))) (gen (cell_sg g k C) (2 * k + 1)) end.
(* C is grpd_k: Inv(ev_k) *)
Definition inverse1 (g : nat) (c : cel) : ty := let H := hom_of c in let k := dim H - 1 in eq_ (set_gap g (upto k H)) (src H k) (tgt H k).
Definition inverse2 (g : nat) (c : cel) (e : tm) : ty := let H := hom_of c in let k := dim H - 1 in
  eq_ H (arrow_of (set_gap g (upto k H)) (src H k) (tgt H k) e) (term c).
Definition grpd (g k : nat) (C : tm) : ty * (tm -> ty) := (inverse1 g (ev g k C), inverse2 g (ev g k C)).
(* the relative form, for p : S → T: the same for the universal k-cell a of S with a cell c : u ▹ p ≡ v ▹ p such that |c| ≡ a ▹ p. These are the
   k-cells of S whose image in T is an identity, S_k ×_{T_k} T_{k−1} *)
Definition vertical_sg (g k : nat) (S_ T p : tm) : sg :=
  let W := v 3 in let pr i := (v (2 * i + 4), v (2 * i + 5)) in let n := 2 * k + 4 in
  let a := Cel (view (level_ty g k W (v 0) pr)) (v n) in let b := postc a (v 1) (v 2) in
  sig Last 3 (carrier :: flat_map (fun i => repeat (op_ (level_ty g i W (v 0) pr)) 2) (seq 0 k) ++ [op_ (ty_of (hom_of a)); op_ (inverse1 g b); op_ (inverse2 g b (v (n + 1)))]) [S_; T; p].
Definition vertical (g k : nat) (S_ T p : tm) : cel :=
  let P := vertical_sg g k S_ T p in Cel (view (level_ty g k (gen P 0) S_ (fun i => (gen P (2 * i + 1), gen P (2 * i + 2))))) (gen P (2 * k + 1)).
Definition grpd_over (g k : nat) (S_ T p : tm) : ty * (tm -> ty) := (inverse1 g (vertical g k S_ T p), inverse2 g (vertical g k S_ T p)).
(* the entries of grpd_k at an unbased carrier with the index x of a first signature *)
Definition grpd_entries (g k x : nat) : list entry := [field (fst (grpd g k (v x))) [Some 1]; field (snd (grpd g k (v (S x))) (v 0)) [Some 1]].

(* ** Truncation (§9). [trunc g m C] has the datum of `trunc n` for m = n + 2: the type of s, and the type of ε over s *)
Definition delta (g m : nat) (C : tm) : tm :=                                                                    (* δ_n : C_mC → P_{n+2}(C) *)
  let n := m - 2 in let x := ev g n C in let W := cell_object g n C in
  let below := flat_map (fun i => [fst (ends g n C i); snd (ends g n C i)]) (seq 0 n) in
  match m with 0 => bang C | 1 => lft (parallel_sg g 1 C) [id_ob C; id_ob C; C] 0
  | _ => let x := match n with 0 => Cel (Hom (Some ([C], C)) g []) (id_ob C) | _ => x end in let i := term (idc x) in
         lft (parallel_sg g m C) (rev (W :: below ++ [term x; term x; i; i])) 0 end.
Definition trunc (g m : nat) (C : tm) : ty * (tm -> ty) :=
  let W := cell_object g (m - 2) C in let P := match m with 0 => top | _ => gen (parallel_sg g m C) 0 end in
  (maps [P] W, fun s => match m with 0 => eqT (maps [C] C) (thenm C top C (bang C) s) (id_ob C)
                                  | _ => eqT (maps [P] P) (thenm P W P s (delta g m C)) (id_ob P) end).
(* spec/kernel-summary.md §9: "a section of it, and at n = −2 an inverse."
   The level m is n + 2. At m = 0 the inverse satisfies both equations. *)
Fixpoint diagonals (m : nat) (X Y f : tm) : tm * tm := match m with 0 => (Y, f) | S m => diagonals m X (pull X X Y f f) (diagonal X Y f) end.
Definition trunc_over (m : nat) (X Y f : tm) : ty * (tm -> list ty) :=
  let '(Z, d) := diagonals m X Y f in
  (maps [Z] X, fun s => match m with
   | 0 => [eqT (maps [X] X) (thenm X Z X d s) (id_ob X);
           eqT (maps [Z] Z) (thenm Z X Z s d) (id_ob Z)]
   | S _ => [eqT (maps [Z] Z) (thenm Z X Z s d) (id_ob Z)]
   end).

(* ** The free groupoid |W|: μ(X; η : W → X; c : src ≡ tgt, |c| ≡ ev) *)
Definition free_groupoid_sg (W : tm) : sg :=
  let es := [field (maps [wk 1 W] (v 0)) [None]; carrier] in match grpd_entries 1 1 1 with [a; b] => Sg First (b :: a :: es) | _ => Sg First es end.

(* ** Mixed cells. mix(A|B) for m : (A, B ▸ X) is Inv of [square A B X m] (Operations.v), as in [mix_sg]. A cell t between maps B → C in the first gap
   is pseudo if its Gray cell with the universal arrow (I, I\B ▸ B) is invertible *)
Definition gray (B : tm) (t : cel) : cel := at_arrow (the_I 0) (whisk [Some ([I_; resid true I_ B], gen (res_sg true I_ B) 1)] None t).
Definition pseudo (B : tm) (t : cel) : ty * (tm -> ty) := (inverse1 0 (gray B t), inverse2 0 (gray B t)).

(* ** Maps of fibrations F → F′ over b : X → X′: h, s : h ; p′ ≡ p ; b and the two entries that say that ℓ ▹ h is cocartesian (cartesian) for p′ *)
Definition fib_map (o : sign) (s : side) (X X' b : tm) (F F' : list tm) (h : tm) : list ty * (tm -> ty) :=
  let E := part_of F 0 in let p := part_of F 1 in let E' := part_of F' 0 in let p' := part_of F' 1 in
  let T := comma o s E X p in let on := fun f => thenm (T 0) E E' f h in
  let a := term (postc (celv o s (T 0) E (T 1) (part_of F 2) (part_of F 4)) E' h) in
  ([maps [E] E'; eqT (maps [E] X') (thenm E E' X' h p') (thenm E X X' p b); cart1 o s E' X' p' (T 0) (on (T 1)) (on (part_of F 2)) a],
   cart2 o s E' X' p' (T 0) (on (T 1)) (on (part_of F 2)) a).
