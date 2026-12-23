(* Core/SortedWords.v in small dimensions, in the table of ContractExamples.v *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.ContractOrder Core.SortedWords Core.SortedTyped Core.SortedForms Core.SurfaceTheory Core.SurfaceClauses Core.SortedSurface Core.ContractExamples.
From CaTTExp Require Core.Subst Surface.TwoSorts Surface.NormalForm Surface.NormalFormSound.
Import ListNotations.
Local Abbreviation K := name.

(* The sorts m and the dimensions k < p, q ≤ n of the composites whose type has a level ≡.
   One of p, q is k + 1. *)
Definition cases n : list (nat * nat * nat * nat) := let d := seq 0 (S n) in
  flat_map (fun p => flat_map (fun q => flat_map (fun k =>
    if (k <? p) && (k <? q) && ((p =? S k) || (q =? S k)) then map (fun m => (m, k, p, q)) (seq 1 (Nat.max p q)) else []) d) d) d.
Definition in_every n (f : nat -> nat -> nat -> nat -> bool) := forallb (fun c => let '(m, k, p, q) := c in f m k p q) (cases n).
Example how_many : length (cases 4) = 50. Proof. reflexivity. Qed.
(* The kernel accepts each generic composite. *)
Example all_accepted : in_every 4 (fun m k p q => accepted (glued m k p q) (glued_type rule_ m k p q)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma name_refl k : same_name K T k k = true.
Proof. destruct k as [[|[]|[]]|n]; try reflexivity. exact (Nat.eqb_refl n). Qed.
(* SortedTyped.v at this table: every composite with typed arguments is typed, for all dimensions and sorts *)
Theorem every_composite m k p q G s : 0 < m -> k < p -> k < q -> p = S k \/ q = S k -> ok_sub K T G s (glued m k p q) ->
  ok_tm K T G (composite rule_ m k p q s) (subst_ty (glued_type rule_ m k p q) s).
Proof.
  apply composite_typed; try reflexivity.
  - intros c ix r e _. exact e.
  - exact (with_reads rule_ T _ _ (fun _ => eq_refl)).
  - exact name_refl.
Qed.

(* (i≡): for a composite c of type ≡ between arrows, |c| is joined to the composite of the
   arrows of its factors. So |c · d| ≡ |c| ; |d|, and |·| commutes with whiskers. The two have literally the same type. *)
Definition top_arrows n (G : Ctx K) : Sub K := arguments (map (fun i => match lookup G i with
  | Some (eqv B a b) => if S (dim B) =? n then arrow_of rule_ B a b (var i) else var i | _ => var i end) (seq 0 (len G))).
Definition bar_law k p q : bool := let n := Nat.max p q in let G := glued n k p q in let s := top_arrows n G in
  match glued_type rule_ n k p q with
  | eqv B a b => eqb_ty K name_eqb (subst_ty (glued_type rule_ (S n) k p q) s) (arr B a b) &&
      accepted G (eqv (arr B a b) (arrow_of rule_ B a b (composite rule_ n k p q (ids (len G)))) (composite rule_ (S n) k p q s))
  | _ => false end.
Example bar_accepted : in_every 3 (fun m k p q => bar_law k p q) = true.
Proof. vm_compute. reflexivity. Qed.

(* SortedForms.v: for c, d : x ≡ x, the composites c · d and d · c are typed, and they are not equal as words. *)
Definition loops : Ctx K := extend (extend (extend empty star) (eqv star (var 0) (var 0))) (eqv star (var 0) (var 0)).
Definition loop i : @Core.Words.cell K := (eqv star (var 0) (var 0), var i).
Example both_typed : typed_in T loops (join rule_ 0 (loop 1) (loop 2)) /\ typed_in T loops (join rule_ 0 (loop 2) (loop 1)).
Proof. split; constructor; apply every_composite; cbn; auto; repeat econstructor. Qed.
Example no_exchange : ~ word_eq rule_ loops (typed_in T loops) (join rule_ 0 (loop 1) (loop 2)) (join rule_ 0 (loop 2) (loop 1)).
Proof.
  intros e. set (x0 := exist (fun i => (i <? len loops) = true) 0 eq_refl : variable_of loops).
  set (x1 := exist (fun i => (i <? len loops) = true) 1 eq_refl : variable_of loops). set (x2 := exist (fun i => (i <? len loops) = true) 2 eq_refl : variable_of loops).
  assert (h := equal_words rule_ T (fun c ix r e _ => e) (with_reads rule_ T _ _ (fun _ => eq_refl)) name_refl loops eq_refl (fun _ _ => NormalForm.Leaf x0)).
  specialize (h ltac:(intros l [[|[|[|i]]] lt]; [| | |discriminate lt]; (split; [exact I|now destruct l])) (TwoSorts.WComp (TwoSorts.WLeaf x1) (TwoSorts.WLeaf x2)) (TwoSorts.WComp (TwoSorts.WLeaf x2) (TwoSorts.WLeaf x1))).
  specialize (h ltac:(cbn; auto) ltac:(cbn; auto) e). vm_compute in h. discriminate h.
Qed.

(* SortedSurface.v: let t : (c · d) · c ≡ c · (d · c). The composite t · t is typed in T_≈: its two factors meet
   only by associativity. *)
Definition dot a b := join rule_ 0 a b.
Definition cycle : Ctx K := let l := dot (dot (loop 1) (loop 2)) (loop 1) in let r := dot (loop 1) (dot (loop 2) (loop 1)) in extend loops (eqv (eqv star (var 0) (var 0)) (snd l) (snd r)).
Definition four : Ty K := match lookup cycle 3 with Some A => A | None => star end.
Definition atoms (x : nat) : @Core.Words.cell K := match x with 0 => (star, var 0) | 1 => loop 1 | 2 => loop 2 | _ => (four, var 3) end.
Definition ends (l : bool) (x : nat) : TwoSorts.word := let c := TwoSorts.WLeaf 1 in let d := TwoSorts.WLeaf 2 in
  match x with 0 | 1 | 2 => TwoSorts.WLeaf 0 | _ => if l then TwoSorts.WComp c (TwoSorts.WComp d c) else TwoSorts.WComp (TwoSorts.WComp c d) c end.
Definition twice := TwoSorts.WComp (TwoSorts.WLeaf 3) (TwoSorts.WLeaf 3).
Section Cycle.
Context (same_value : Ctx K -> Tm K -> Tm K -> Prop).
Local Abbreviation comparable := (fun (_ : K) (ix iy : Data K) => ix = iy).
Local Abbreviation surface := (surface K T comparable same_value rule_).
Lemma loop_typed i : i = 1 \/ i = 2 -> ok_tm K T loops (var i) (eqv star (var 0) (var 0)).
Proof. intros h. assert (e : lookup loops i = Some (eqv star (var 0) (var 0))) by (destruct h as [-> | ->]; reflexivity). now constructor. Qed.
Lemma loops_ok : ok_ctx K T loops. Proof. repeat (first [apply ok_extend|apply ok_empty|apply ok_star|apply ok_eqv]; try reflexivity); constructor; reflexivity. Qed.
Lemma dot_typed (a b : @Core.Words.cell K) : fst a = eqv star (var 0) (var 0) -> fst b = eqv star (var 0) (var 0) -> ok_tm K T loops (snd a) (fst a) -> ok_tm K T loops (snd b) (fst b) ->
  ok_tm K T loops (snd (dot a b)) (eqv star (var 0) (var 0)).
Proof. destruct a as [A a], b as [B b]. cbn [fst snd]. intros -> -> da db. apply (every_composite 1 0 1 1); auto. cbn. repeat econstructor; assumption. Qed.
Lemma cycle_ok : ok_ctx K T cycle.
Proof.
  apply ok_extend; [exact loops_ok|]. apply ok_eqv; [repeat constructor| |]; repeat (apply dot_typed; [reflexivity|reflexivity| |]); apply loop_typed; auto.
Qed.
Theorem twice_typed : typed_cell T surface comparable cycle (read rule_ atoms twice).
Proof.
  assert (at_ok : forall x, SortedSurface.typed_cell T surface comparable cycle (atoms x)).
  { intros x. assert (d : ok_tm K T cycle (snd (atoms x)) (fst (atoms x))) by (destruct x as [|[|[|x]]]; constructor; reflexivity).
    split; constructor; [apply T_ty; exact (Subst.typed_type K T _ _ _ cycle_ok d)|now apply T_tm]. }
  apply (SortedSurface.read_typed T surface comparable (surface_subst K T comparable same_value rule_) (fun _ _ => eq_refl) (fun _ _ _ e => eq_sym e) rule_ (fun c ix r e _ => e) (with_reads rule_ T _ _ (fun _ => eq_refl)) name_refl
    (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) cycle) with (asort := fun _ => 1) (aface := ends) (m := 1).
  - intros D c d s g lD e size. apply surface_fixed. now apply (clause_sorted K T same_value rule_ _ _ _ D).
  - constructor. now apply T_ctx, cycle_ok.
  - reflexivity.
  - intros [|[|[|x]]]; apply word_variable; reflexivity.
  - exact at_ok.
  - intros [|[|[|x]]]; reflexivity.
  - intros [|[|[|x]]]; cbn; auto with arith.
  - intros l [|[|[|x]]] pos; [inversion pos|reflexivity|reflexivity|]. destruct l; cbn; auto 10 with arith.
  - intros l [|[|[|x]]]; try reflexivity. now destruct l.
  - intros l [|[|[|x]]] pos; [exact I..|]. destruct l; cbn; auto 20 with arith.
  - intros l [|[|[|x]]] pos; [inversion pos|inversion pos as [|? h]; inversion h..|]. destruct l; reflexivity.
  - intros l x pos. assert (e : end_ l (atoms x) = read rule_ atoms (ends l x)) by (destruct x as [|[|[|x]]]; [inversion pos|destruct l; reflexivity..]). rewrite <- e. apply cell_refl, end_typed, at_ok.
  - split; cbn; auto 20 with arith.
Qed.
End Cycle.
