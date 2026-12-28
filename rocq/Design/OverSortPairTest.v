(* The test of Design/OverSort.v accepts the signature of Design/OverSortPair.v: X over ⋆ with d : a → b over g and e : h ◃ d ≡ r over κ
   ([full_pair_accepted]). It refuses e without o_e, and an o_e whose κ or equation mentions e or o_e.

   The entries of e are too large to be written out. So each condition of the test is computed with the parts of H and E as variables.
   Only that E is read as a last structure, and that the pullback of E_El to it is read, are computed with the real ones. That κ and its equation
   do not mention e or o_e follows from their scope. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators Design.OverSortFull Design.OverSortPair.
From CaTTExp Require Core.TransportBaseChange Core.TransportOverBase Core.TransportCells Core.ContractSteps.
Import ListNotations.
Local Notation v := (@var name).

Definition F3 (A B C : Ty name) := extend (extend (extend Dfull A) B) C.
Lemma bare_refl a : Kernel.bare_same a a = true. Proof. apply Kernel.same_head_refl. intros []. Qed.
Lemma eqT_ (a b : Ty name) : a = b -> eqb_ty name Kernel.bare_same a b = true. Proof. intros ->. apply (proj1 (eqb_refl name Kernel.bare_same bare_refl)). Qed.
Lemma eqt_ (a b : Tm name) : a = b -> eqb_tm name Kernel.bare_same a b = true. Proof. intros ->. apply (proj1 (proj2 (eqb_refl name Kernel.bare_same bare_refl))). Qed.
Lemma star0 A B C : over_star 0 (F3 A B C) 0 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma cls (A B C : Ty name) : classify 0 (extend (extend (extend Dfull A) B) C) (gE 9) = Some p_open.
Proof. vm_cast_no_check (eq_refl (Some p_open)). Qed.
Lemma early (A B C : Ty name) : let F := extend (extend (extend Dfull A) B) C in
  forallb (fun j => match lookup F j with Some A => star_entry 0 F j A | None => false end) (seq 0 12) && existsb (over_star 0 F) (seq 0 15) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma roles_ (A B C : Ty name) : map (role_at 0 (extend (extend (extend Dfull A) B) C)) [12; 13; 14] = [plain; plain; plain].
Proof. vm_cast_no_check (eq_refl [plain; plain; plain]). Qed.
Lemma cls_pull (A B C : Ty name) : classify 0 (extend (extend (extend Dfull A) B) C) (gPw (Hx 0) (gx 0 10) (gE 9) (gE 10)) = Some p_open.
Proof. vm_cast_no_check (eq_refl (Some p_open)). Qed.
Definition two (A : Ty name) := match cshape_of A with Some (c_op Sr Tg) | Some (c_cells _ Sr Tg) => Some (Sr, Tg) | _ => None end.
Section Accepts.
Context (H a b g gX d o o' W h r k k' : Tm name).
Definition ty_ i := nth (13 + i) (types H a b g gX d o o' W h r k k' (v 12) (v 13)) star.
Notation F := (F3 (ty_ 0) (ty_ 1) (ty_ 2)).
Lemma twos : (two (ty_ 0), two (ty_ 1), two (ty_ 2)) = (Some (W, v 0), Some (gPw H a W h, v 1), Some (gPw H a W h, v 0)).
Proof. vm_cast_no_check (eq_refl (Some (W, v 0), Some (gPw H a W h, v 1), Some (gPw H a W h, v 0))). Qed.
Hypothesis kap : mentions 12 (pf (gkap H a b g d o W h r k)) = false.
Hypothesis la12 : mentions 12 (gla H a b g gX d o o' W h r k k') = false.
Hypothesis la13 : mentions 13 (gla H a b g gX d o o' W h r k k') = false.
Lemma e_over_ (F0 : Ctx name) : lookup F0 12 = Some (ty_ 0) -> lookup F0 13 = Some (ty_ 1) -> lookup F0 14 = Some (ty_ 2) -> over_star 0 F0 0 = true -> cell2_over 0 F0 12 = true.
Proof.
  intros l0 l1 l2 s. unfold cell2_over. change (1 + 12) with 13. change (2 + 12) with 14. rewrite l0, l1, l2. unfold ty_. cbn [nth Nat.add types].
  rewrite s. cbn [andb]. cbv zeta. rewrite !andb_true_iff, !negb_true_iff, orb_false_iff.
  repeat match goal with |- _ /\ _ => split end.
  all: lazymatch goal with |- eqb_ty _ _ ?l _ = true => apply eqT_; vm_cast_no_check (eq_refl l) | |- eqb_tm _ _ ?l _ = true => apply eqt_; vm_cast_no_check (eq_refl l)
    | |- mentions 13 _ = false => exact la13 | |- mentions 12 (gla _ _ _ _ _ _ _ _ _ _ _ _ _) = false => exact la12 | |- mentions 12 _ = false => exact kap end.
Qed.
End Accepts.
Lemma read_ E A Sr k : two A = Some (Sr, v k) -> classify 0 E Sr = Some p_open -> classify 0 E (v k) = Some (p_sort k) -> ends_read 0 E true A = true.
Proof. unfold two, ends_read. destruct (cshape_of A) as [[]|]; try discriminate; intros [= -> ->] -> ->; reflexivity. Qed.
Lemma sorts_ A B C : (classify 0 (F3 A B C) (v 0), classify 0 (F3 A B C) (v 1)) = (Some (p_sort 0), Some (p_sort 1)). Proof. vm_cast_no_check (eq_refl (Some (p_sort 0), Some (p_sort 1))). Qed.
Lemma ends_base E A Sr : two A = Some (Sr, v 0) -> classify 0 E (v 0) = Some (p_sort 0) -> over_star 0 E 0 = true -> ends_at 0 E A = at_base 0.
Proof. unfold two, ends_at. destruct (cshape_of A) as [[]|]; try discriminate; intros [= -> ->] -> s; cbn [is_sort_]; now rewrite s. Qed.
Lemma ends_total E A Sr : two A = Some (Sr, v 1) -> classify 0 E (v 1) = Some (p_sort 1) -> over_star 0 E 1 = false -> over_star 0 E 0 = true -> ends_at 0 E A = at_total.
Proof. unfold two, ends_at. destruct (cshape_of A) as [[]|]; try discriminate; intros [= -> ->] -> s0 s; cbn [is_sort_]. all: rewrite s0; change (1 - 1) with 0; now rewrite s. Qed.
Lemma star1 A B C : over_star 0 (F3 A B C) 1 = false. Proof. vm_cast_no_check (eq_refl false). Qed.
Section Tests.
Context (E : Ctx name) (A : Ty name).
Lemma entry12 : role_at 0 E 12 = plain -> ends_at 0 E A = at_base 0 -> ends_read 0 E true A = true -> cell2_over 0 E 12 = true -> star_entry 0 E 12 A = true.
Proof. unfold star_entry. intros -> -> -> ->. now rewrite !orb_true_r. Qed.
Lemma entry13 : role_at 0 E 13 = plain -> ends_at 0 E A = at_total -> ends_read 0 E true A = true -> cell2_over 0 E 12 = true -> star_entry 0 E 13 A = true.
Proof. unfold star_entry, after. change (13 - 1) with 12. intros -> -> -> ->. cbn [Nat.leb andb]. now rewrite !orb_true_r. Qed.
Lemma entry14 : role_at 0 E 14 = plain -> ends_at 0 E A = at_base 0 -> ends_read 0 E true A = true -> cell2_over 0 E 12 = true -> star_entry 0 E 14 A = true.
Proof. unfold star_entry, after. change (14 - 2) with 12. intros -> -> -> ->. cbn [Nat.leb andb]. now rewrite !orb_true_r. Qed.
End Tests.
Definition passes E j := match lookup E j with Some A => star_entry 0 E j A | None => false end.
Lemma signature_15 E : len E = 15 -> forallb (passes E) (seq 0 12) && existsb (over_star 0 E) (seq 0 15) = true -> passes E 12 = true -> passes E 13 = true -> passes E 14 = true -> star_signature 0 E = true.
Proof.
  intros l e a b c. apply andb_true_iff in e as [e s]. unfold star_signature. rewrite l. change (15 - 0) with 15. rewrite s. cbn [Nat.leb andb].
  change (forallb (passes E) (seq 0 15) = true). change (seq 0 15) with (seq 0 12 ++ [12; 13; 14]). rewrite forallb_app, e. cbn [forallb andb]. now rewrite a, b, c.
Qed.
Lemma no_mention j t : @tm_in name j t = true -> mentions j t = false.
Proof.
  intros h. unfold mentions. destruct (existsb (Nat.eqb j) (tm_vars t)) eqn:e; [|reflexivity]. exfalso. apply existsb_exists in e as [x [i q]]. apply Nat.eqb_eq in q. subst x.
  apply (proj1 (ContractSteps.in_scope _ _) h) in i. lia.
Qed.
Lemma more_in n m t : n <= m -> @tm_in name n t = true -> @tm_in name m t = true.
Proof. intros l h. apply ContractSteps.in_scope. intros x i. apply (proj1 (ContractSteps.in_scope _ _) h) in i. lia. Qed.
(* κ and its equation over X, with the actual terms *)
Definition kg := pf (gkap (v 9) (v 10) (v 11) (v 12) (v 14) (v 15) (v 17) (v 18) (v 19) (v 20)).
Definition lg := gla (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21).
Lemma scopes : tm_in 22 kg && tm_in 22 lg = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma kap_is (H a b g gX d o o' W h r k k' : Tm name) : let s := subs (map v (seq 0 9) ++ [H; a; b; g; gX; d; o; o'; W; h; r; k; k']) in pf (gkap H a b g d o W h r k) = subst_tm kg s.
Proof. intros s. vm_cast_no_check (eq_refl (subst_tm kg s)). Qed.
Lemma la_is (H a b g gX d o o' W h r k k' : Tm name) : let s := subs (map v (seq 0 9) ++ [H; a; b; g; gX; d; o; o'; W; h; r; k; k']) in gla H a b g gX d o o' W h r k k' = subst_tm lg s.
Proof. intros s. vm_cast_no_check (eq_refl (subst_tm lg s)). Qed.

Section Whole.
Context (H a b g gX d o o' W h r k k' : Tm name).
Let l := map v (seq 0 9) ++ [H; a; b; g; gX; d; o; o'; W; h; r; k; k'].
Let ty i := ty_ H a b g gX d o o' W h r k k' i.
Let F := F3 (ty 0) (ty 1) (ty 2).
Lemma whole_is : instantiate Dfull 22 (subs l) Gall = F. Proof. exact (full_pair_is H a b g gX d o o' W h r k k'). Qed.
Lemma len_sub_22 : sub_len (subs l) = 22. Proof. reflexivity. Qed.
Lemma long_ A B C : len (F3 A B C) = 15. Proof. vm_cast_no_check (eq_refl 15). Qed.
Lemma found_ A B C : (lookup (F3 A B C) 12, lookup (F3 A B C) 13, lookup (F3 A B C) 14) = (Some A, Some B, Some C). Proof. vm_cast_no_check (eq_refl (Some A, Some B, Some C)). Qed.
Lemma whole_accepted : sub_in 12 (subs l) = true -> classify 0 F W = Some p_open -> classify 0 F (gPw H a W h) = Some p_open -> star_signature 0 F = true.
Proof.
  intros sc cW cP.
  pose proof scopes as sco. apply andb_true_iff in sco as [sk sl].
  assert (ik : tm_in 12 (subst_tm kg (subs l)) = true) by (apply (proj1 (proj2 (subst_in 12))); [rewrite len_sub_22; exact sk|exact sc]).
  assert (il : tm_in 12 (subst_tm lg (subs l)) = true) by (apply (proj1 (proj2 (subst_in 12))); [rewrite len_sub_22; exact sl|exact sc]).
  pose proof (kap_is H a b g gX d o o' W h r k k') as ek. pose proof (la_is H a b g gX d o o' W h r k k') as el. cbv zeta in ek, el. fold l in ek, el.
  rewrite <- ek in ik. rewrite <- el in il.
  pose proof (found_ (ty 0) (ty 1) (ty 2)) as f. fold F in f. pose proof (f_equal (fun p => fst (fst p)) f) as f0. pose proof (f_equal (fun p => snd (fst p)) f) as f1. pose proof (f_equal snd f) as f2. cbn [fst snd] in f0, f1, f2.
  pose proof (star0 (ty 0) (ty 1) (ty 2)) as s0. pose proof (star1 (ty 0) (ty 1) (ty 2)) as s1'. fold F in s0, s1'.
  pose proof (e_over_ H a b g gX d o o' W h r k k' (no_mention 12 _ ik) (no_mention 12 _ il) (no_mention 13 _ (more_in 12 13 _ (le_S _ _ (le_n _)) il)) F f0 f1 f2 s0) as eo.
  pose proof (sorts_ (ty 0) (ty 1) (ty 2)) as so. fold F in so. pose proof (f_equal fst so) as c0. pose proof (f_equal snd so) as c1. cbn [fst snd] in c0, c1.
  pose proof (twos H a b g gX d o o' W h r k k') as t. pose proof (f_equal (fun p => fst (fst p)) t) as t0. pose proof (f_equal (fun p => snd (fst p)) t) as t1. pose proof (f_equal snd t) as t2. cbn [fst snd] in t0, t1, t2.
  pose proof (roles_ (ty 0) (ty 1) (ty 2)) as ro. fold (F3 (ty 0) (ty 1) (ty 2)) in ro. fold F in ro. cbn [map] in ro. pose proof (f_equal (fun q => nth 0 q plain) ro) as r0. pose proof (f_equal (fun q => nth 1 q plain) ro) as r1. pose proof (f_equal (fun q => nth 2 q plain) ro) as r2. cbn [nth] in r0, r1, r2.
  apply signature_15; [exact (long_ _ _ _)|exact (early (ty 0) (ty 1) (ty 2))|unfold passes; rewrite f0|unfold passes; rewrite f1|unfold passes; rewrite f2].
  - apply entry12; [exact r0|exact (ends_base F _ _ t0 c0 s0)|exact (read_ F _ _ _ t0 cW c0)|exact eo].
  - apply entry13; [exact r1|exact (ends_total F _ _ t1 c1 s1' s0)|exact (read_ F _ _ _ t1 cP c1)|exact eo].
  - apply entry14; [exact r2|exact (ends_base F _ _ t2 c0 s0)|exact (read_ F _ _ _ t2 cP c0)|exact eo].
Qed.
End Whole.
Lemma len_full : len Dfull = 12. Proof. vm_cast_no_check (eq_refl 12). Qed.
Lemma pair_scope : sub_in 12 sE = true.
Proof. pose proof (proj1 (sub_scope name star_table _ _ _ pair_sub)) as h. now rewrite len_full in h. Qed.
Theorem full_pair_accepted : star_signature 0 FullPair = true.
Proof.
  pose proof (whole_is (Hx 0) (gx 0 10) (gx 0 11) (gx 0 12) (gx 0 13) (v 9) (v 10) (v 11) (gE 9) (gE 10) (gE 11) (gE 12) (gE 13)) as e.
  change (FullPair = F3 (ty_ (Hx 0) (gx 0 10) (gx 0 11) (gx 0 12) (gx 0 13) (v 9) (v 10) (v 11) (gE 9) (gE 10) (gE 11) (gE 12) (gE 13) 0) (ty_ (Hx 0) (gx 0 10) (gx 0 11) (gx 0 12) (gx 0 13) (v 9) (v 10) (v 11) (gE 9) (gE 10) (gE 11) (gE 12) (gE 13) 1) (ty_ (Hx 0) (gx 0 10) (gx 0 11) (gx 0 12) (gx 0 13) (v 9) (v 10) (v 11) (gE 9) (gE 10) (gE 11) (gE 12) (gE 13) 2)) in e.
  rewrite e. apply whole_accepted; [exact pair_scope|exact (cls _ _ _)|exact (cls_pull _ _ _)].
Qed.
Print Assumptions full_pair_accepted.

(* Refused: e without o_e; and κ, its equation, that mention e or o_e *)
Lemma none_without_over q E j : lookup E (2 + j) = None -> cell2_over q E j = false.
Proof. intros h. unfold cell2_over. rewrite h. repeat first [reflexivity|match goal with |- context [match ?x with _ => _ end] => lazymatch x with context [match _ with _ => _ end] => fail | _ => destruct x end end|rewrite andb_false_r]. Qed.
Lemma none_around q E j A t k B l la : lookup E (1 + j) = Some (eqv A t k) -> lookup E (2 + j) = Some (eqv B l la) -> mentions j k || mentions j la || mentions (1 + j) la = true -> cell2_over q E j = false.
Proof.
  intros h1 h2 m. unfold cell2_over. rewrite h1, h2. destruct (lookup E j) as [[|a b|A0 r r']|]; try reflexivity. destruct A0 as [|A1 u w|]; try reflexivity. destruct A1 as [|A2 S_ X|]; try reflexivity. destruct A2; try reflexivity. destruct X; try reflexivity.
  cbv zeta. rewrite <- orb_assoc in m. apply orb_true_iff in m as [m|m]; rewrite m; cbn [negb]; repeat match goal with |- context [match ?n with 0 => _ | S _ => _ end] => is_var n; destruct n end; repeat (rewrite ?andb_false_r; cbn [andb]); reflexivity.
Qed.
Definition real_ty i := ty_ (Hx 0) (gx 0 10) (gx 0 11) (gx 0 12) (gx 0 13) (v 9) (v 10) (v 11) (gE 9) (gE 10) (gE 11) (gE 12) (gE 13) i.
Example without_over : star_signature 0 (extend Dfull (real_ty 0)) = false.
Proof. vm_cast_no_check (eq_refl false). Qed.
