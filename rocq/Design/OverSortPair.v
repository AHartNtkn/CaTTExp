(* "Full over ⋆" by the sheet's two entries, d : a → b over g and e : h ◃ d ≡ r over κ, for Design/OverSort.v
   (notes/structures-over-a-base.md §2).

   d, with source H := X ↓ X, and the source E := ∀(W; h : W → H; r : h ; a → h ; b; κ : h ◃ g ≡ r ▹ El) of e are in
   Design/OverSortFull.v. Here is e with its o_e, which are three entries. The cell h ◃ d lies over h ◃ g by o_d and by the lemma that
   transport commutes with base change (Core/TransportBaseChange.v), so nothing is assumed to declare e.

   Written out, E has 30 million symbols and the entries of e billions. So they are checked over H and E as variables ([Gall]),
   and [full_pair_context] puts the last structures H and E in, with the generators of Design/OverSortGenerators.v.
   That the signature passes the test of Design/OverSort.v is in Design/OverSortPairTest.v. (lift), (unit) and (nat) are not checked for it. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Core.EquationCells Core.Equations Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortGenerators Design.OverSortFull.
From CaTTExp Require Core.TransportBaseChange Core.TransportOverBase Core.TransportCells.
Import ListNotations.
Local Notation v := (@var name).
(* 1. The entries, over X and El at 0 to 8 *)
Section Entry.
(* H, a, b : H → X, g : a ; El → b ; El as g and its cell gX over X; d with o_d as o, o'; W, h : W → H, r, κ as k and its cell k'; e, o_e *)
Context (H a b g gX d o o' W h r k k' e_ oe : Tm name).
Let E := v 1. Let p := v 2. Let X := v 0.
Let at_ (t : Tm name) := subst_tm t (subs (map v (seq 0 9) ++ [H; a; b; d; W; h])).
Let ate (t : eq_ (K := name)) := eqn (at_ (from t)) (at_ (to t)) (at_ (lhs t)) (at_ (rhs t)) (at_ (pf t)).
Definition ga := comp W H h X a. Definition gb := comp W H h X b. Definition ghd := lwhisker W H h X a b d.
Definition gP := pull n_st E X p H a. Definition gPw := pull n_st E X p W ga.
Definition gdn := comp gP H (p_down n_st E X p H a) X b. Definition gdw := comp gPw W (p_down n_st E X p W ga) X gb.
Definition gT1 := transport 0 true W ga gb ghd. Definition gT2 := transport 0 true W ga gb r. Definition gTd := transport 0 true H a b d.
Definition ghb := mp gPw gP (at_ TransportBaseChange.hb). Definition ggm := mp gP E g.
Definition gkw := mp gPw X (comp gPw H (comp gPw W (p_down n_st E X p W ga) H h) X b).
Definition gk0 := eqn gPw E gT2 (tm (cmp ghb ggm)) k.
Definition gkap := path n_cell (ate TransportBaseChange.base_change) [pre_ n_cell ghb (eqn gP E gTd g o); turn n_cell gk0].
Definition gov c := transport_over 0 true W ga gb c.
Definition gla := TransportCells.over_kappa [gPw; gP; E; X; tm ghb; p; g; gdn; gX; gTd; o; transport_over 0 true H a b d; o';
  gT1; at_ (pf TransportBaseChange.base_change); tm gkw; at_ (pf TransportBaseChange.ux1); gdw; at_ (pf TransportBaseChange.ux2); gov ghd; at_ TransportOverBase.over_base_change; gT2; k; gov r; k'].
(* the types of g, gX; d, o, o'; h, r, k, k'; e, o_e *)
Definition below_ (o ov : eq_ (K := name)) : eq_ := path n_cell (post_ n_cell o (mp E X p)) [assoc n_cell ghb ggm (mp E X p); pre_ n_cell ghb ov; turn n_cell (ate TransportBaseChange.ux1);
    turn n_cell (one_l n_cell gkw); turn n_cell (ate TransportBaseChange.ux2)].
Definition types : list (Ty name) :=
 [star; arr star H X; arr star H X; arr star gP E; eqv (arr star gP X) (comp gP E g X p) gdn;
  arr (arr star H X) a b; eqv (arr star gP E) gTd g; eqv (eqv (arr star gP X) (comp gP E gTd X p) gdn) (transport_over 0 true H a b d) (over_by 0 gP gTd g o gdn gX);
  star; arr star W H; arr (arr star W X) ga gb; eq_ty gk0; let c := below_ gk0 (eqn gP X (comp gP E g X p) gdn gX) in eqv (eq_ty c) (gov r) (pf c);
  eqv (arr (arr star W X) ga gb) ghd r; eqv (eqv (arr star gPw E) gT1 gT2) (cell_transport 0 W ga gb ghd r e_) (pf gkap);
  eqv (eqv (eqv (arr star gPw X) (comp gPw E gT1 X p) gdw) (gov ghd) (over_by 0 gPw gT1 gT2 (pf gkap) gdw (gov r))) (cell_over_X 0 W ga gb ghd r e_ (pf gkap) oe) gla].
End Entry.
Definition gen_types := types (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) (v 21) (v 22) (v 23).
Definition Gall : Ctx name := fold_left extend gen_types (over_star_ (ctx [])).
Theorem Gall_ok : ok_ctx name star_table Gall.
Proof. assert (h : remembers star_table [is_ctx Gall] = true) by vm_cast_no_check (eq_refl true). apply remembers_sound in h. inversion h as [|? ? p _]; subst. now inversion p. Qed.

(* 2. With the last structures H and E in the place of the variables *)
Definition s1 : list (Tm name) := map v (seq 0 9) ++ [Hx 0; gx 0 10; gx 0 11; gx 0 12; gx 0 13; v 9; v 10; v 11].
Definition gE i := gen_term n_st false 9 (sig_ix arrows_sig) arrows_sig i.
Definition sE : Sub name := subs (s1 ++ map gE [9; 10; 11; 12; 13]).
Definition FullPair : Ctx name := instantiate Dfull 22 sE Gall.
Lemma E_entries (t9 t10 t11 t12 t13 : Tm name) : let t := [t9; t10; t11; t12; t13] in
  map (fun i => subst_ty (nth (8 + i) gen_types star) (subs (s1 ++ firstn i t))) (seq 0 5) = map (fun i => match lookup arrows_sig (9 + i) with Some A => subst_ty A (subs (map v (seq 0 9) ++ t)) | None => star end) (seq 0 5).
Proof. intros t. vm_cast_no_check (eq_refl (map (fun i => match lookup arrows_sig (9 + i) with Some A => subst_ty A (subs (map v (seq 0 9) ++ t)) | None => star end) (seq 0 5))). Qed.
Lemma arrows_params : Brep.take 9 arrows_sig = over_star_ (ctx []). Proof. vm_cast_no_check (eq_refl (over_star_ (ctx []))). Qed.
Lemma context_of T G : remembers T [is_ctx G] = true -> ok_ctx name T G.
Proof. intros h. apply remembers_sound in h. inversion h as [|? ? p _]; subst. now inversion p. Qed.
Lemma context_star G : ok_ctx_ G = true -> ok_ctx name star_table G. Proof. exact (context_of star_table G). Qed.
Lemma last_direction q E : last_signature q E = true -> any_direction false q E = true. Proof. exact (fun h => h). Qed.
Lemma both a b : a && b = true -> a = true /\ b = true. Proof. apply andb_true_iff. Qed.
Lemma arrows_both : ok_ctx_ arrows_sig = true /\ last_signature 9 arrows_sig = true. Proof. exact (both (ok_ctx_ arrows_sig) (last_signature 9 arrows_sig) arrows_signature). Qed.
Lemma arrows_ok : ok_ctx name star_table arrows_sig. Proof. exact (context_star arrows_sig (proj1 arrows_both)). Qed.
Lemma arrows_last : any_direction false 9 arrows_sig = true. Proof. exact (last_direction 9 arrows_sig (proj2 arrows_both)). Qed.
Lemma arrows_apart k i : k = s_form \/ k = s_gen -> term_rows name Kernel.bare_kernel (n_st (mk_st k false 9 i)) (sig_ix arrows_sig) = None.
Proof. intros [->| ->]; vm_cast_no_check (eq_refl (@None (row name))). Qed.
Lemma arrows_generators : ok_sub name star_table (over_star_ (ctx [])) (gens false 9 arrows_sig) arrows_sig.
Proof. rewrite <- arrows_params. exact (generators_ok false 9 arrows_sig arrows_ok arrows_last arrows_apart). Qed.
Lemma first_part : ok_ctx name star_table Dfull * ok_sub name star_table Dfull (subs s1) (Brep.take 17 Gall).
Proof.
  assert (h : remembers star_table [is_sub Dfull (subs s1) (Brep.take 17 Gall)] = true) by vm_cast_no_check (eq_refl true).
  apply remembers_sound in h. inversion h as [|? ? p _]; subst. now inversion p.
Qed.
Lemma gens_14 ix E : len E = 14 -> gen_sub n_st false 9 ix E = subs (map v (seq 0 9) ++ map (gen_term n_st false 9 ix E) [9; 10; 11; 12; 13]).
Proof. intros l. unfold gen_sub. rewrite l. cbn [seq fold_left Nat.sub map app]. reflexivity. Qed.
Lemma arrows_len : len arrows_sig = 14. Proof. vm_cast_no_check (eq_refl 14). Qed.
Lemma gens_are : gens false 9 arrows_sig = subs (map v (seq 0 9) ++ map gE [9; 10; 11; 12; 13]).
Proof. exact (gens_14 (sig_ix arrows_sig) arrows_sig arrows_len). Qed.
Lemma take_22 : Brep.take 22 Gall = fold_left extend (map (fun i => nth (8 + i) gen_types star) (seq 0 5)) (Brep.take 17 Gall).
Proof. vm_cast_no_check (eq_refl (fold_left extend (map (fun i => nth (8 + i) gen_types star) (seq 0 5)) (Brep.take 17 Gall))). Qed.
Lemma weaken_ (G : Ctx name) A s D : ok_ctx name star_table D -> ok_sub name star_table G s D -> ok_ctx name star_table (extend G A) -> ok_sub name star_table (extend G A) s D.
Proof.
  intros wD d w. assert (wG : ok_ctx name star_table G) by now inversion w. assert (i : ok_sub name star_table (extend G A) (ids (len G)) G).
  { apply ids_into; [|now inversion w]. intros j B found. cbn [lookup]. pose proof (lookup_below G j B found). destruct (Nat.eqb_spec j (len G)); [lia|exact found]. }
  pose proof (sub_subst name star_table G _ _ i (ctx_scope _ _ _ wG) _ _ d (ctx_scope _ _ _ wD)) as h.
  now rewrite (proj2 (proj2 (subst_ids (len G)))) in h.
Qed.
Lemma snoc_ (G : Ctx name) l t A D : ok_sub name star_table G (subs l) D -> ok_tm name star_table G t (subst_ty A (subs l)) -> ok_sub name star_table G (subs (l ++ [t])) (extend D A).
Proof. intros d e. unfold subs. rewrite fold_left_app. constructor; assumption. Qed.
Lemma nth_map_ {B : Type} (f : nat -> B) n (x : B) i : i < n -> nth i (map f (seq 0 n)) x = f i.
Proof. intros l. rewrite (nth_indep _ x (f 0)) by (rewrite length_map, length_seq; lia). rewrite map_nth, seq_nth by lia. reflexivity. Qed.
Lemma weaken_all D s l : forall G, ok_ctx name star_table D -> ok_sub name star_table G s D -> ok_ctx name star_table (fold_left extend l G) -> ok_sub name star_table (fold_left extend l G) s D.
Proof.
  induction l as [|A l IH]; intros G wD d w; [exact d|]. cbn [fold_left] in *. apply IH; [exact wD| |exact w]. apply weaken_; [exact wD|exact d|].
  clear -w. revert w. generalize (extend G A). induction l as [|B l IH]; intros F w; [exact w|]. cbn [fold_left] in w. specialize (IH _ w). now inversion IH.
Qed.
Lemma Dfull_is : { l | Dfull = fold_left extend l (over_star_ (ctx [])) }.
Proof. eexists. unfold Dfull, full_d. reflexivity. Qed.
Definition tE := map gE [9; 10; 11; 12; 13].
Lemma arrows_found i : i < 5 -> exists A, lookup arrows_sig (9 + i) = Some A.
Proof.
  intros l. assert (h : forallb (fun i => match lookup arrows_sig (9 + i) with Some _ => true | None => false end) (seq 0 5) = true) by vm_cast_no_check (eq_refl true).
  rewrite forallb_forall in h. specialize (h i ltac:(apply in_seq; lia)). destruct (lookup arrows_sig (9 + i)) as [A|]; [now exists A|discriminate].
Qed.
Lemma gE_at i : i < 5 -> sub_lookup (subs (map v (seq 0 9) ++ tE)) (9 + i) = gE (9 + i).
Proof. intros l. unfold tE. cbn [map]. do 5 (destruct i as [|i]; [reflexivity|]). lia. Qed.
Lemma gE_ok i : i < 5 -> ok_tm name star_table Dfull (gE (9 + i)) (subst_ty (nth (8 + i) gen_types star) (subs (s1 ++ firstn i tE))).
Proof.
  intros l. destruct first_part as [w _]. destruct Dfull_is as [r shape]. pose proof arrows_generators as g. rewrite gens_are in g. rewrite shape in w |- *.
  apply (weaken_all _ _ r _ arrows_ok) in g; [|exact w]. destruct (lookup arrows_sig (9 + i)) as [A|] eqn:e; [|exfalso; destruct (arrows_found i l) as [B f]; congruence].
  pose proof (var_subst name star_table _ _ _ g (ctx_scope _ _ _ arrows_ok) _ _ e) as t. fold tE in t. rewrite (gE_at i l) in t.
  pose proof (f_equal (fun l => nth i l star) (E_entries (gE 9) (gE 10) (gE 11) (gE 12) (gE 13))) as q. cbv beta zeta in q. rewrite !nth_map_ in q by exact l. rewrite e in q.
  change [gE 9; gE 10; gE 11; gE 12; gE 13] with tE in q. rewrite q. exact t.
Qed.
Lemma pair_sub : ok_sub name star_table Dfull sE (Brep.take 22 Gall).
Proof.
  destruct first_part as [_ d]. rewrite take_22. cbn [map seq fold_left].
  pose proof (gE_ok 0 ltac:(lia)) as t0. pose proof (gE_ok 1 ltac:(lia)) as t1. pose proof (gE_ok 2 ltac:(lia)) as t2. pose proof (gE_ok 3 ltac:(lia)) as t3. pose proof (gE_ok 4 ltac:(lia)) as t4.
  unfold tE in t0, t1, t2, t3, t4. cbn [map firstn] in t0, t1, t2, t3, t4. rewrite app_nil_r in t0.
  assert (e : sE = subs (((((s1 ++ [gE 9]) ++ [gE 10]) ++ [gE 11]) ++ [gE 12]) ++ [gE 13])) by (rewrite <- !app_assoc; reflexivity). rewrite e.
  repeat apply snoc_; [exact d|exact t0|rewrite <- ?app_assoc..]; [exact t1|exact t2|exact t3|exact t4].
Qed.
Lemma Gall_long : 22 <= len Gall. Proof. apply Nat.leb_le. vm_cast_no_check (eq_refl true). Qed.
(* the signature with d and e is a well-typed context *)
Theorem full_pair_context : ok_ctx name star_table FullPair.
Proof. exact (fst (instantiate_ok name star_table Dfull 22 sE Gall (fst first_part) Gall_ok Gall_long pair_sub)). Qed.
Lemma full_pair_is (H a b g gX d o o' W h r k k' : Tm name) : instantiate Dfull 22 (subs (map v (seq 0 9) ++ [H; a; b; g; gX; d; o; o'; W; h; r; k; k'])) Gall =
  fold_left extend (map (fun i => nth (13 + i) (types H a b g gX d o o' W h r k k' (v 12) (v 13)) star) (seq 0 3)) Dfull.
Proof. vm_cast_no_check (eq_refl (fold_left extend (map (fun i => nth (13 + i) (types H a b g gX d o o' W h r k k' (v 12) (v 13)) star) (seq 0 3)) Dfull)). Qed.
Print Assumptions full_pair_context.
