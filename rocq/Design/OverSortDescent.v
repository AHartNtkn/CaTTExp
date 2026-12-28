(* Descent from first structures over ⋆, in two cases, for Design/OverSort.v (notes/structures-over-a-base.md §7a).

   Let F0, F1 be families over A, and h a map F0 → F1 over A, or θ an equivalence F0 ≡ F1 over A. The base to glue over is
     U := μ( X;  b0, b1 : A → X;  r : b0 → b1  (or b0 ≡ b1) ),
   the cylinder of A or its form with ≡. Take the same signature over ⋆,
     U′ := μ( X over ⋆;  b0 : A → X over F0;  b1 : A → X over F1;  r over h  (or θ) ).
   All its values are families over Γ, and the test accepts it ([glued_signature]). The entries without El are a structure of the first
   signature on U′, so there is u : U → U′ with cells b_i ; u ≡ b_i′ and the kernel's lift cell at r ([glue_ok]). The family over U is
   u ; El′. At the ends it is F0 and F1: b_i′ ; El′ ≡ F_i is a generator ([glued_generators]), so (b_i ; u) ; El′ ≡ F_i ([restrict_ok]). The
   transport along r′ is h (or θ) by the generators o_r.

   So in these two cases (lift) at the object U′ gives the family that (lift) into ⋆ would give, up to what is not written out:
     - that the equivalences of [restrict_ok] are over A, and the transport of u ; El′ along r as one cell;
     - that the left end of the lift cell at r is υ_r ▹ u, moved along the two end cells. Checked is its right end r′ ([lift_r_end]);
     - uniqueness: that a family over U with these restrictions is u ; El′;
     - other signatures, such as the pushout with j ; b ≡ k ; c. The general case is §7a, on paper.
   All is typed in [star_table], whose rows for ⋆ are assumptions. The strength of descent is in the first structure over ⋆. The
   kernel's table alone does not give it. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel Core.InductionEvery.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators.
Import ListNotations.
Local Notation v := (@var name).
Local Notation path := (path n_cell). Local Notation turn := (turn n_cell). Local Notation pre_ := (pre_ n_cell). Local Notation post_ := (post_ n_cell).
Local Notation assoc := (assoc n_cell). Local Notation one_l := (one_l n_cell).
Definition holds (G : Ctx name) (l : list (Tm name * Ty name)) : bool := remembers star_table (map (fun '(t, A) => is_tm G t A) l).
(* cells between objects *)
Definition back_cell (a b c : Tm name) : Tm name := FibData.under n_cell [star; star; eqv star (v 0) (v 1)] star (v 1) (v 0) [a; b; c].
Definition then_cell (a b c x y : Tm name) : Tm name := FibData.under n_cell [star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2)] star (v 0) (v 2) [a; b; c; x; y].
Definition arrow (a b c : Tm name) : map_ (K := name) := mp a b (arrow_of n_cell star a b c).

(* b ≡ b′ and F ≡ b′ ; El give b ; El ≡ F, by induction on ≡ *)
Definition totals : Ctx name := ctx [star; star; star; arr star (v 0) (v 1); arr star (v 2) (v 1); arr star (v 2) (v 1); eqv (arr star (v 2) (v 1)) (v 4) (v 5);
  star; eqv star (v 7) (pull n_st (v 0) (v 1) (v 3) (v 2) (v 5))].
Definition same_total : Tm name := let P b := pull n_st (v 0) (v 1) (v 3) (v 2) b in
  then_cell (P (v 4)) (P (v 5)) (v 7) (InductionEvery.J n_cell (Brep.take 5 totals) (arr star (v 2) (v 1)) (v 4) (eqv star (P (v 4)) (P (v 5))) (ids 5) (refl_ n_cell star (P (v 4))) (v 5) (v 6))
    (back_cell (v 7) (P (v 5)) (v 8)).
Example same_total_ok : holds totals [(same_total, eqv star (pull n_st (v 0) (v 1) (v 3) (v 2) (v 4)) (v 7))] = true. Proof. vm_cast_no_check (eq_refl true). Qed.

(* 1. The parameters: 0 A; 1–8 F0 and 9–16 F1 over A; 17 h : F0 → F1 or θ : F0 ≡ F1; 18 it lies over A.  d: with → *)
Section Gluing.
Context (d : bool).
Definition cell_ty (B : Ty name) a b := if d then arr B a b else eqv B a b.
Definition over_map := if d then mp (v 1) (v 9) (v 17) else arrow (v 1) (v 9) (v 17).
Definition Par : Ctx name :=
  let two := instantiate (fib_ctx n_st n_cell (ctx [star]) (v 0)) 1 (subs [v 0]) (fib n_st n_cell) in
  fold_left extend [cell_ty star (v 1) (v 9); eqv (arr star (v 1) (v 0)) (tm (cmp over_map (mp (v 9) (v 0) (v 10)))) (v 2)] two.

(* 2. The signature over ⋆: 19 X, 20 E, 21 p, …; 28 b0 and 29–32 over F0; 33 b1 and 34–37 over F1; 38 r, 39 40 over h *)
Definition Ends := op_ (op_ (over_star_ Par) 19 (v 0) (v 1) (v 2)) 19 (v 0) (v 9) (v 10).
(* the pullback of El along the end b (28 or 33), its map to A, and the equivalence F → b ; El, where F is at f *)
Definition at_end b := pull n_st (v 20) (v 19) (v 21) (v 0) (v b).
Definition down b := mp (at_end b) (v 0) (p_down n_st (v 20) (v 19) (v 21) (v 0) (v b)).
Definition into f b := mp (v f) (at_end b) (pair_ n_st (v 20) (v 19) (v 21) (v 0) (v b) (v f) (v (1 + b)) (v (1 + f)) (v (2 + b))).
(* F → b ; El → A is the map of F *)
Definition into_down f b := eqn (v f) (v 0) (v (1 + f)) (tm (cmp (into f b) (down b))) (pair_down n_st n_cell (v 20) (v 19) (v 21) (v 0) (v b) (v f) (v (1 + b)) (v (1 + f)) (v (2 + b))).
Definition is_into f b := eqn (v f) (at_end b) (tm (arrow (v f) (at_end b) (v (3 + b)))) (tm (into f b)) (v (4 + b)).
Definition P := at_end 28.
Definition out_ := arrow P (v 1) (back_cell (v 1) P (v 31)).                   (* b0 ; El → F0 *)
Definition out_into := eqn P P (tm (cmp out_ (arrow (v 1) P (v 31)))) (tm (id_ P))
  (FibData.under n_cell [star; star; eqv star (v 0) (v 1)] (hom (v 1) (v 1)) (tm (cmp (arrow (v 1) (v 0) (back_cell (v 0) (v 1) (v 2))) (arrow (v 0) (v 1) (v 2)))) (unit_ star (v 1)) [v 1; P; v 31]).
Definition out_down := path (pre_ out_ (into_down 1 28)) [turn (assoc out_ (into 1 28) (down 28)); post_ (path (pre_ out_ (turn (is_into 1 28))) [out_into]) (down 28); one_l (down 28)].
(* b0 ; El → F0 → F1 → El, over b1. With ≡ it is given by a cell b0 ; El ≡ F0 ≡ F1 ≡ b1 ; El over A *)
Definition E_ := mp (v 20) (v 19) (v 21). Definition p1 := mp (v 9) (v 0) (v 10). Definition b1 := mp (v 0) (v 19) (v 33). Definition k1 := mp (v 9) (v 20) (v 34).
Definition over_A := eqn (v 1) (v 0) (tm (cmp over_map p1)) (v 2) (v 18).
Definition Q := at_end 33.
Definition omega := then_cell P (v 1) Q (back_cell (v 1) P (v 31)) (then_cell (v 1) (v 9) Q (v 17) (v 36)).
Definition over_om := path (post_ (let t := cmp out_ over_map in let i := arrow (v 9) Q (v 36) in
    eqn P Q (tm (arrow P Q omega)) (tm (cmp t i)) (FibData.under n_cell [star; star; star; star; eqv star (v 0) (v 1); eqv star (v 1) (v 2); eqv star (v 2) (v 3)] (hom (v 0) (v 3))
      (tm (arrow (v 0) (v 3) (then_cell (v 0) (v 1) (v 3) (v 4) (then_cell (v 1) (v 2) (v 3) (v 5) (v 6))))) (tm (cmp (cmp (arrow (v 0) (v 1) (v 4)) (arrow (v 1) (v 2) (v 5))) (arrow (v 2) (v 3) (v 6))))
      [P; v 1; v 9; Q; back_cell (v 1) P (v 31); v 17; v 36])) (down 33))
  [assoc (cmp out_ over_map) (arrow (v 9) Q (v 36)) (down 33); pre_ (cmp out_ over_map) (path (post_ (is_into 9 33) (down 33)) [turn (into_down 9 33)]); assoc out_ over_map p1; pre_ out_ over_A; out_down].
Definition om := if d then cmp (cmp out_ over_map) k1 else glue_map 19 (v 0) (v 28) (v 33) omega.
Definition om_over : eq_ := let t := cmp out_ over_map in
  if d then path (assoc t k1 E_) [pre_ t (eqn (v 9) (v 19) (tm (cmp k1 E_)) (tm (cmp p1 b1)) (v 35)); turn (assoc t p1 b1); post_ (path (assoc out_ over_map p1) [pre_ out_ over_A; out_down]) b1]
  else glue_over 19 (v 0) (v 28) (v 33) omega (pf over_om).
Definition Glued : Ctx name := let t := transport 19 d (v 0) (v 28) (v 33) (v 38) in let w := tm (cmp (down 28) b1) in
  fold_left extend [cell_ty (arr star (v 0) (v 19)) (v 28) (v 33); eqv (arr star P (v 20)) t (tm om);
    eqv (eqv (arr star P (v 19)) (comp P (v 20) t (v 19) (v 21)) w) (transport_over 19 d (v 0) (v 28) (v 33) (v 38)) (over_by 19 P t (tm om) (v 39) w (pf om_over))] Ends.

(* 3. The base U in the kernel, 19 X, 20 21 b_i, 22 r; and u *)
Definition Base : Ctx name := fold_left extend [star; arr star (v 0) (v 19); arr star (v 0) (v 19); cell_ty (arr star (v 0) (v 19)) (v 20) (v 21)] Par.
Definition part k i := at_head n_st k true 19 i (sig_ix Base) (ids 19).
Definition U := part s_form 19.
(* over Base, for any structure of it (19 to 22): the lift, and its cells at the ends and at r *)
Definition lift k i := at_head n_st k true 19 i (sig_ix Base) (ids 23).
Definition lift_end i := usual_lift_cell_at n_st n_cell Kernel.bare_same Kernel.multimap true 19 i (sig_ix Base) (ids 23).
Definition lift_r_ty : Ty name := match term_rows name Kernel.bare_kernel (n_st (mk_st s_lift_cell true 19 22)) (sig_ix Base) with Some r => result r | None => star end.
Definition lifted (b : nat) (h : Tm name) := comp (v 0) U (part s_gen b) (v 19) h.
Definition lift_types : list (Tm name * Ty name) := [(lift s_lift 19, arr star U (v 19)); (lift_end 20, eqv (arr star (v 0) (v 19)) (lifted 20 (lift s_lift 19)) (v 20));
  (lift_end 21, eqv (arr star (v 0) (v 19)) (lifted 21 (lift s_lift 19)) (v 21)); (lift s_lift_cell 22, lift_r_ty)].
(* the structure on U′ *)
Definition new i := gen_term n_st true 19 (sig_ix Glued) Glued i.               (* the generators of U′ *)
Definition U' := new 19.
Definition onto := subs (map v (seq 0 19) ++ [U'; new 28; new 33; new 38]).
Definition u := subst_tm (lift s_lift 19) onto.
Definition end_cell i := subst_tm (lift_end i) onto.
(* (b_i ; u) ; El′ ≡ F_i, for i = 20, 21, with b_i′ at j and F_i at f *)
Definition bu i := comp (v 0) U (part s_gen i) U' u.
Definition total b := pull n_st (new 20) U' (new 21) (v 0) b.
Definition restrict i j f := subst_tm same_total (subs [new 20; U'; v 0; new 21; bu i; new j; end_cell i; v f; new (3 + j)]).
End Gluing.

Example glued_context : ok_ctx_ (Glued true) && ok_ctx_ (Glued false) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example glued_signature : star_signature 19 (Glued true) && star_signature 19 (Glued false) = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma context_of G : ok_ctx_ G = true -> ok_ctx name star_table G.
Proof. intros h%remembers_sound. inversion h as [|? ? p _]; subst. now inversion p. Qed.
Theorem glued_generators d : ok_sub name star_table (Par d) (gens true 19 (Glued d)) (Glued d).
Proof.
  destruct (proj1 (andb_true_iff _ _) glued_context) as [w1 w2]. destruct (proj1 (andb_true_iff _ _) glued_signature) as [s1 s2].
  assert (e : Par d = Brep.take 19 (Glued d)) by (destruct d; vm_compute; reflexivity). rewrite e.
  apply generators_ok; [destruct d; now apply context_of|destruct d; assumption|intros k i [->| ->]; destruct d; vm_compute; reflexivity].
Qed.
Example base_signature : forallb (fun d => ok_ctx_ (Base d) && signature n_st n_cell Kernel.bare_same Kernel.multimap true 19 (Base d)) [true; false] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Example lift_ok : forallb (fun d => holds (Base d) (lift_types d)) [true; false] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma onto_ok : forallb (fun d => remembers star_table [is_sub (Par d) (onto d) (Base d)]) [true; false] = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma tms_of G l : holds G l = true -> forall t A, In (t, A) l -> inhabited (ok_ctx name star_table G * ok_tm name star_table G t A).
Proof.
  unfold holds. intros h%remembers_sound. induction l as [|[s B] l IH]; intros t A m; [destruct m|]. cbn [map] in h. inversion h as [|? ? p more]; subst.
  destruct m as [[= -> ->]|m]; [|exact (IH more t A m)]. inversion p; subst. now constructor.
Qed.
(* u : U → U′, b_i ; u ≡ b_i′, and the cell of u at r, whose right end is r′ *)
Theorem glue_ok d t A : In (t, A) (lift_types d) -> inhabited (ok_tm name star_table (Par d) (subst_tm t (onto d)) (subst_ty A (onto d))).
Proof.
  intros m. destruct (tms_of _ _ (proj1 (forallb_forall _ _) lift_ok d ltac:(destruct d; cbn; auto)) t A m) as [[w h]]. constructor.
  pose proof (proj1 (forallb_forall _ _) onto_ok d ltac:(destruct d; cbn; auto)) as s. cbv beta in s. apply remembers_sound in s. inversion s as [|? ? p _]; subst. inversion p; subst.
  eapply (tm_subst name star_table); [eassumption|exact (ctx_scope _ _ _ w)|exact h].
Qed.
Example lift_r_end : forallb (fun d => match lift_r_ty d with eqv (arrg _ x y _) _ r | eqv (eqv _ x y) _ r => forallb (fun '(a, b) => eqb_tm name Kernel.bare_same a b) [(x, v 20); (y, v 21); (r, v 22)] | _ => false end) [true; false] = true.
Proof. vm_compute. reflexivity. Qed.
(* at b0 for e = false and at b1 for e = true *)
Definition args_at d (e : bool) := let '(i, j, f) := if e then (21, 33, 9) else (20, 28, 1) in subs [new d 20; U' d; v 0; new d 21; bu d i; new d j; end_cell d i; v f; new d (3 + j)].
Lemma args_ok : forallb (fun d => remembers star_table [is_sub (Par d) (args_at d false) totals; is_sub (Par d) (args_at d true) totals]) [true; false] = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque new U' u U bu end_cell.
Theorem restrict_ok d (e : bool) : ok_tm name star_table (Par d) (if e then restrict d 21 33 9 else restrict d 20 28 1) (if e then eqv star (total d (bu d 21)) (v 9) else eqv star (total d (bu d 20)) (v 1)).
Proof.
  assert (s : ok_sub name star_table (Par d) (args_at d e) totals).
  { pose proof (proj1 (forallb_forall _ _) args_ok d ltac:(destruct d; cbn; auto)) as a. cbv beta in a. apply remembers_sound in a. inversion a as [|? ? a1 a2]; subst. inversion a2 as [|? ? a3 _]; subst.
    destruct e; [now inversion a3|now inversion a1]. }
  pose proof same_total_ok as g. unfold holds in g. cbn [map] in g. apply remembers_sound in g. inversion g as [|? ? g1 _]; subst. inversion g1 as [| |? ? ? w t|]; subst.
  pose proof (tm_subst name star_table _ _ _ s (ctx_scope _ _ _ w) _ _ t) as r. destruct e; unfold args_at in r; exact r.
Qed.
Print Assumptions restrict_ok.
