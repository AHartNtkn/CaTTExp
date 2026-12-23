(* (unit) with a frame is derived from (unit) without one, for one carrier.

   Core/Structures.v lets the displayed type C of (unit) be over a frame g : G → Γ (`framed`).
   Here the signature is any context Γ and one carrier, first or last. Every typed term of the
   rule with a frame has a term of the same type, `unframed`, whose only (unit) outside C has no
   frame (`unit_frame_derived`): (unit) at C := ([τ] ≡ h) gives the cell [τ] ≡ h, and induction on it
   carries p : C[[τ]] to C. C is any type, and G and g are any.

   Not here: (unit-β) for this term, more carriers, and operations or cells
   (notes/frames-are-derived.md §2). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.CellsTyped Core.Contract Core.Brep Core.Telescope Core.StructureNames Core.Structures Core.CarrierData Core.StructuresGrpd Core.StructuresNatural Core.Kernel Core.InductionEvery Core.ContractInduction Core.Cells Core.ArrowLaws Core.Definitions.
From CaTTExp Require Core.KernelCells.
From CaTTExp Require Import Core.ContractDeep.
Import ListNotations.
Section Frames.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b).
Local Abbreviation H := (head N).
Local Abbreviation T := (kernel eq_name eq_sound).
Local Abbreviation rows := (kernel_rows eq_name).
Local Abbreviation nat_ := (fun q => @structure N (mk_st s_nat true q 0)).
Local Abbreviation natb := (fun q => @structure N (mk_st s_nat_beta true q 0)).


Local Abbreviation ok_tm := (ok_tm H T). Local Abbreviation ok_sub := (ok_sub H T). Local Abbreviation ok_ctx := (ok_ctx H T). Local Abbreviation ok_ty := (ok_ty H T).
(* An index that s does not reach stays what it is *)
Lemma beyond (s : Sub H) i : sub_len s <= i -> sub_lookup s i = var i.
Proof. induction s as [|s IH t]; [reflexivity|]. cbn [sub_len sub_lookup]. intros le. destruct (Nat.eqb_spec i (sub_len s)); [lia|]. apply IH. lia. Qed.
Lemma reflects (s : Sub H) : let m := sub_len s in
  (forall A, ty_in m (subst_ty A s) = true -> ty_in m A = true) /\ (forall t, tm_in m (subst_tm t s) = true -> tm_in m t = true) /\
  (forall r, sub_in m (compose r s) = true -> sub_in m r = true).
Proof.
  intros m. apply syntax_ind; intros; cbn [subst_ty subst_tm compose ty_in tm_in sub_in] in *; parts; rewrite ?andb_true_iff; auto.
  destruct (Nat.lt_ge_cases i m) as [lt|ge]; [now apply Nat.ltb_lt|]. rewrite beyond in * by exact ge. assumption.
Qed.
(* A last entry that is not mentioned can be left out of a context *)
Fixpoint ty_without G B A (d : ok_ty (extend G B) A) (i : ty_in (len G) A = true) {struct d} : ok_ty G A
with tm_without G B t A (d : ok_tm (extend G B) t A) (i : tm_in (len G) t = true) {struct d} : ok_tm G t A
with sub_without G B s D (d : ok_sub (extend G B) s D) (i : sub_in (len G) s = true) {struct d} : ok_sub G s D.
Proof.
  - inversion d; subst; cbn [ty_in] in i; parts; constructor; eauto.
  - inversion d as [? ? ? l|? D ? ? ? s|? ? ? r s]; subst; cbn [tm_in] in i.
    + constructor. cbn [lookup] in l. apply Nat.ltb_lt in i. destruct (Nat.eqb_spec i0 (len G)); [lia|exact l].
    + constructor; eauto.
    + econstructor; eauto.
  - inversion d; subst; cbn [sub_in] in i; parts; constructor; eauto.
Qed.
Section Unit.
Context (first : bool) (Γ : Ctx H).
Let q := len Γ. Let E := extend Γ star. Let sx : Data H := d_ctx E [] d_nil.
Definition U s := at_head (@structure N) s_form first q q sx s.
Definition L s := at_head (@structure N) s_lift first q q sx s.
Definition AU s (X : Tm H) : Ty H := if first then arr star (U s) X else arr star X (U s).
Definition frame_ix G g C : Data H := d_ctx E [] (d_ctx G [] (d_sub g (d_ty C d_nil))).
Definition plain_ix C : Data H := d_ctx E [] (d_ty C d_nil).
Definition unit_ : H := structure (mk_st s_unit first q 0). Definition unitb : H := structure (mk_st s_unit_beta first q 0).
Lemma sig_E : signature first q E = true.
Proof. unfold signature, E, q. cbn [len]. replace (S (len Γ) - len Γ) with 1 by lia. cbn [seq forallb lookup]. rewrite Nat.eqb_refl. cbn. rewrite andb_true_r. apply Nat.leb_le. lia. Qed.
Lemma len_diff : S (len Γ) - len Γ = 1. Proof. lia. Qed.
Lemma ucx_E : ucx structure rule first q sx E = extend E (AU (ids q) (var q)).
Proof. unfold ucx, E, q. cbn [len]. rewrite len_diff. cbn [seq fold_left lookup]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma lift_E : lift_sub structure first q sx E = sub_extend (ids (S q)) (L (ids (S q))).
Proof. unfold lift_sub, E, q. cbn [len]. rewrite len_diff. cbn [seq fold_left lookup]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma AU_subst s X r : subst_ty (AU s X) r = AU (compose s r) (subst_tm X r).
Proof. unfold AU. now destruct first. Qed.
Section Over.
Context (G : Ctx H) (g : Sub H) (lg : sub_len g = q).
Local Abbreviation n := (len G).
Definition P := extend G star.
Definition up := sub_extend g (var n).
Definition AUg := AU g (var n).
Lemma low_g : compose (ids q) up = g.
Proof. unfold up. rewrite ids_past by lia. rewrite <- lg. apply compose_ids. Qed.
Lemma ucx_over : instantiate G q g (ucx structure rule first q sx E) = extend P AUg.
Proof.
  rewrite ucx_E, instantiate_snoc by (unfold E; cbn [len]; fold q; lia). unfold E at 1. rewrite instantiate_snoc by (unfold q; lia). rewrite instantiate_nothing by (unfold q; lia).
  cbn [subst_ty]. fold P. f_equal. rewrite AU_subst. unfold model, E, q. cbn [len]. rewrite len_diff. cbn [extend_sub subst_tm]. rewrite Nat.add_0_r. fold up. fold q. rewrite low_g.
  unfold AUg. f_equal. unfold up. cbn [sub_lookup]. now rewrite lg, Nat.eqb_refl.
Qed.
Lemma lift_over : place q E G g (lift_sub structure first q sx E) = sub_extend (ids (S n)) (L up).
Proof.
  rewrite lift_E. unfold place, E, q. cbn [len sub_len]. rewrite ids_len, len_diff. replace (S (S (len Γ)) - S (len Γ)) with 1 by lia. cbn [seq fold_left extend_sub]. rewrite Nat.add_0_r, Nat.add_1_r. fold up q.
  f_equal. rewrite sub_last by now rewrite ids_len. unfold L, at_head. cbn [subst_tm]. f_equal. replace (S q) with (sub_len up) by (unfold up; cbn; now rewrite lg).
  apply compose_ids.
Qed.
Definition C1 C : Ty H := subst_ty C (sub_extend (ids (S n)) (L up)).
Lemma frame_row C : rows unit_ (frame_ix G g C) = Some (mk_row [is_ctx E; is_sub G g (Brep.take q E)] (extend (extend P AUg) (C1 C)) C).
Proof. unfold unit_, frame_ix. cbn [kernel_rows grpd_rows]. unfold st_rows. cbn [s_kind s_first s_q s_i framed unit_parts structure_sig]. rewrite sig_E. cbn [framed Nat.eqb]. fold sx. now rewrite ucx_over, lift_over. Qed.
End Over.
Lemma take_E : Brep.take q E = Γ.
Proof. unfold E. rewrite take_snoc by (unfold q; lia). now apply StructuresNatural.take_all. Qed.
Lemma plain_row C : rows unit_ (plain_ix C) = Some (mk_row [is_ctx E] (extend (extend E (AU (ids q) (var q))) (subst_ty C (sub_extend (ids (S q)) (L (ids (S q)))))) C).
Proof.
  unfold unit_, plain_ix. cbn [kernel_rows grpd_rows]. unfold st_rows. cbn [s_kind s_first s_q s_i framed unit_parts structure_sig]. rewrite sig_E. cbn [framed Nat.eqb]. fold sx. rewrite take_E.
  pose proof (ucx_over Γ (ids q) (ids_len q)) as a. pose proof (lift_over Γ (ids q) (ids_len q)) as b. fold q in a, b. now rewrite a, b.
Qed.
Lemma U_ok D s : ok_ctx Γ -> ok_sub D s Γ -> ok_tm D (U s) star.
Proof.
  intros w d. unfold U, at_head. apply (by_row T D _ _ (mk_row [is_ctx E] Γ star) s star).
  - cbn [term_rows kernel kernel_rows]. unfold sx. cbn [grpd_rows]. unfold st_rows. cbn [s_kind s_first s_q s_i structure_sig]. rewrite sig_E.
    unfold sort_entry, E, q at 1 2. cbn [lookup]. rewrite Nat.eqb_refl, Nat.leb_refl. cbn [andb]. fold E. now rewrite take_E.
  - constructor.
  - exact w.
  - repeat constructor. exact w.
  - exact d.
  - reflexivity.
Qed.
Lemma AU_ok D s X : ok_ctx Γ -> ok_sub D s Γ -> ok_tm D X star -> ok_ty D (AU s X).
Proof. intros w d x. unfold AU. destruct first; repeat constructor; auto using U_ok. Qed.
Lemma E_ok : ok_ctx Γ -> ok_ctx E. Proof. intros w. repeat constructor. exact w. Qed.
Lemma L_ok D s X : ok_ctx Γ -> ok_sub D s Γ -> ok_tm D X star -> ok_tm D (L (sub_extend s X)) (AU s X).
Proof.
  intros w d x. unfold L, at_head. pose proof (sub_length _ _ _ _ d) as l. apply (by_row T D _ _ (mk_row [is_ctx E] E (AU (ids q) (var q))) _ _).
  - cbn [term_rows kernel kernel_rows]. unfold sx. cbn [grpd_rows]. unfold st_rows. cbn [s_kind s_first s_q s_i structure_sig]. rewrite sig_E.
    unfold sort_entry, E, q at 1 2. cbn [lookup]. rewrite Nat.eqb_refl, Nat.leb_refl. reflexivity.
  - cbn [arity result]. apply AU_ok; [exact w|now apply wk_sub|]. constructor. unfold E, q. cbn. now rewrite Nat.eqb_refl.
  - now apply E_ok.
  - repeat constructor. exact w.
  - cbn [arity]. unfold E. now constructor.
  - change (subst_ty (AU (ids q) (var q)) (sub_extend s X) = AU s X). rewrite AU_subst. rewrite ids_past by lia. rewrite ids_through by exact l. f_equal. cbn [subst_tm]. now apply sub_last.
Qed.

Hypothesis eq_refl_ : forall a, eq_name a a = true.
Local Abbreviation cell := (@Kernel.rule N).
Lemma globular c ix r : coh_rows cell (same_name H T) c ix = Some r -> deep_index cell (same_name H T) c ix = true -> term_rows H T (cell c) ix = Some r.
Proof. exact (kernel_globular eq_name eq_sound c ix r). Qed.
Lemma name_refl k : same_name H T k k = true. Proof. exact (same_head_refl eq_name eq_refl_ k). Qed.
(* [τ] ≡ h, by (unit) without a frame *)
Definition C0 : Ty H := eqv (AU (ids q) (var q)) (L (ids (S q))) (var (S q)).
Definition same_lift s X h := former unit_ (plain_ix C0) (sub_extend (sub_extend (sub_extend s X) h) (refl_ cell (AU s X) (L (sub_extend s X)))).
Lemma C0_at s X h : sub_len s = q -> subst_ty C0 (sub_extend (sub_extend s X) h) = eqv (AU s X) (L (sub_extend s X)) h.
Proof.
  intros l. unfold C0. cbn [subst_ty subst_tm]. assert (l' : sub_len (sub_extend s X) = S q) by (cbn; lia). f_equal.
  - rewrite AU_subst. rewrite !ids_past by (cbn; lia). rewrite ids_through by exact l. f_equal. cbn [subst_tm]. rewrite sub_before by lia. now apply sub_last.
  - unfold L, at_head. cbn [subst_tm]. rewrite ids_past by lia. now rewrite ids_through.
  - now apply sub_last.
Qed.
Lemma same_lift_ok D s h X : ok_ctx Γ -> ok_ctx D -> ok_sub D s Γ -> ok_tm D X star -> ok_tm D h (AU s X) ->
  ok_tm D (same_lift s X h) (eqv (AU s X) (L (sub_extend s X)) h).
Proof.
  intros w wD d x dh. pose proof (sub_length _ _ _ _ d) as l. unfold same_lift.
  assert (l' : sub_len (sub_extend s X) = S q) by (cbn; lia).
  assert (sX : sub_lookup (sub_extend s X) q = X) by now apply sub_last. 
  assert (d' : ok_sub D (sub_extend s X) E) by (now constructor).
  assert (wA : ok_ctx (extend E (AU (ids q) (var q)))).
  { constructor; [now apply E_ok|]. apply AU_ok; [exact w|now apply wk_sub|]. constructor. unfold E, q. cbn. now rewrite Nat.eqb_refl. }
  assert (idE : ok_sub E (ids (S q)) E) by exact (ids_into H T E E (fun _ _ x => x) (E_ok w)).
  assert (idA : ok_sub (extend E (AU (ids q) (var q))) (ids (S q)) E) by exact (wk_sub T E _ (E_ok w)).
  assert (LE : forall F, ok_sub F (ids (S q)) E -> ok_tm F (L (ids (S q))) (AU (ids q) (var q))).
  { intros F i. cbn [ids] in *. inversion i; subst. apply L_ok; auto. }
  assert (dC : ok_ty (extend E (AU (ids q) (var q))) C0).
  { unfold C0. constructor; [|now apply LE|]. - apply wk_ty; [now apply E_ok|]. inversion wA; assumption. - constructor. cbn [lookup]. unfold E at 1. cbn [len]. fold q. rewrite Nat.eqb_refl. reflexivity. }
  assert (AUs : forall r, sub_len r = S q -> subst_ty (AU (ids q) (var q)) r = AU (compose (ids q) r) (sub_lookup r q)) by (intros; now rewrite AU_subst).
  assert (Ls : forall r, subst_tm (L (ids (S q))) r = L (compose (ids (S q)) r)) by reflexivity.
  assert (cl : compose (ids q) (sub_extend s X) = s) by (rewrite ids_past by lia; now apply ids_through).
  assert (cl' : compose (ids (S q)) (sub_extend s X) = (sub_extend s X)) by now apply ids_through.
  assert (tA : subst_ty (AU (ids q) (var q)) (sub_extend s X) = AU s X) by (rewrite AU_subst, cl; cbn [subst_tm]; now rewrite sX).
  assert (dL : ok_tm D (L (sub_extend s X)) (AU s X)) by now apply L_ok.
  apply (by_row T D _ _ _ _ _ (plain_row C0)); cbn [mk_row arity result premises].
  - apply wk_ty; [exact wA|exact dC].
  - constructor; [exact wA|]. apply (ty_subst H T (extend E (AU (ids q) (var q)))); [|now apply (ctx_scope H T)|exact dC].
    constructor; [exact idA|]. rewrite (proj1 (subst_ids (S q))). now apply LE.
  - repeat constructor. exact w.
  - constructor; [constructor; [exact d'|now rewrite tA]|].
    assert (e : subst_ty (subst_ty C0 (sub_extend (ids (S q)) (L (ids (S q))))) (sub_extend (sub_extend s X) h) = eqv (AU s X) (L (sub_extend s X)) (L (sub_extend s X))).
    { rewrite (proj1 assoc) by (cbn [sub_len]; rewrite ids_len; exact (ty_scope H T _ _ dC)). cbn [compose].
      rewrite Ls, ids_past by lia. rewrite cl', C0_at by exact l. reflexivity. }
    rewrite e. apply (refl_ok cell T globular name_refl); auto. apply AU_ok; auto.
  - rewrite (proj1 unused) by (cbn [sub_len]; rewrite l; exact (ty_scope H T _ _ dC)). apply C0_at. exact l.
Qed.
(* The term without a frame: its only (unit) outside C is the one of `same_lift`. If C is ⋆ it is p. *)
Definition unframed G g C s X h p : Tm H :=
  if is_star C then p else J cell (P G) (AUg G g) (L (up G g)) C (sub_extend s X) p h (same_lift (compose g s) X h).
(* The arguments of (unit) with a frame are s : G, a carrier X, the map h and p *)
Theorem unit_frame_derived G g C D s A : ok_tm D (former unit_ (frame_ix G g C) s) A -> ok_ctx D ->
  { s0 & { X & { h & { p & ((s = sub_extend (sub_extend (sub_extend s0 X) h) p) * ok_tm D (unframed G g C s0 X h p) A)%type }}}}.
Proof.
  intros d wD. inversion d as [| |? ? ? r ? found all args]; subst. change (rows unit_ (frame_ix G g C) = Some r) in found.
  assert (lg : sub_len g = q).
  { pose proof found as f. unfold unit_, frame_ix in f. cbn [kernel_rows grpd_rows] in f. unfold st_rows in f. cbn [s_kind s_first s_q s_i framed unit_parts structure_sig] in f.
    rewrite sig_E in f. cbn [framed Nat.eqb] in f. injection f as <-. cbn [mk_row given premises] in all.
    inversion all as [|? ? _ all1]; subst. inversion all1 as [|? ? _ all2]; subst. inversion all2 as [|? ? h3 _]; subst. inversion h3 as [| | |? ? ? _ x]; subst.
    pose proof (sub_length _ _ _ _ x) as l. change (sub_len g = len (Brep.take q E)) in l. now rewrite take_E in l. }
  rewrite (frame_row G g lg C) in found. injection found as <-. cbn [mk_row given premises arity result] in *.
  inversion all as [|? ? h1 all1]; subst. inversion h1 as [|? ? wR dC| |]; subst. inversion all1 as [|? ? h2 all2]; subst. inversion h2 as [? wE| | |]; subst.
  inversion all2 as [|? ? h3 all3]; subst. inversion h3 as [| | |? ? ? wG dg]; subst. change (ok_sub G g (Brep.take q E)) in dg. rewrite take_E in dg.
  assert (wΓ : ok_ctx Γ) by (inversion wE; assumption). inversion wR as [|? ? wA dC1]; subst. inversion wA as [|? ? wP dA]; subst.
  set (n := len G) in *. fold (P G) in *. fold (AUg G g) in *. 
  assert (inC : ty_in (S (S n)) C = true).
  { pose proof (ty_scope H T _ _ dC1) as i. cbn [len P] in i. fold n in i. pose proof (proj1 (reflects (sub_extend (ids (S n)) (L (up G g)))) C) as back. cbn [sub_len] in back. rewrite ids_len in back. exact (back i). }
  assert (dC' : ok_ty (extend (P G) (AUg G g)) C).
  { apply (ty_without _ _ _ dC). unfold P. cbn [len]. exact inC. }
  inversion args as [|? s1 ? p ? args1 dp]; subst. inversion args1 as [|? s2 ? h ? args2 dh]; subst. inversion args2 as [|? s3 ? X ? args3 dx]; subst.
  exists s3, X, h, p. split; [reflexivity|]. unfold unframed.
  destruct (is_star C) eqn:star_.
  { destruct C; try discriminate star_. exact dp. }
  assert (dU : ok_sub (P G) g Γ) by (apply wk_sub_any; auto).
  assert (dX : ok_tm (P G) (var n) star) by (constructor; unfold P; cbn; fold n; now rewrite Nat.eqb_refl).
  assert (dL : ok_tm (P G) (L (up G g)) (AUg G g)) by now apply L_ok.
  assert (motive : ok_ty (motive_ctx (P G) (AUg G g) (L (up G g))) C) by (unfold motive_ctx; apply wk_ty; [exact wA|exact dC']).
  pose proof (sub_length _ _ _ _ args3) as l3. fold n in l3.
  assert (gs : ok_sub D (compose g s3) Γ) by (apply (sub_subst H T G); auto; now apply (ctx_scope H T)).
  assert (tA : subst_ty (AUg G g) (sub_extend s3 X) = AU (compose g s3) X).
  { unfold AUg. rewrite AU_subst. fold n. cbn [subst_tm]. rewrite sub_last by exact l3. f_equal. apply (proj2 (proj2 unused)). rewrite l3. exact (proj1 (sub_scope H T _ _ _ dg)). }
  assert (tL : subst_tm (L (up G g)) (sub_extend s3 X) = L (sub_extend (compose g s3) X)).
  { unfold L, at_head, up. cbn [subst_tm compose]. fold n. rewrite sub_last by exact l3. do 2 f_equal. apply (proj2 (proj2 unused)). rewrite l3. exact (proj1 (sub_scope H T _ _ _ dg)). }
  assert (e : subst_ty C (sub_extend (sub_extend (sub_extend s3 X) h) (same_lift (compose g s3) X h)) = subst_ty C (sub_extend (sub_extend (sub_extend s3 X) h) p)).
  { transitivity (subst_ty C (sub_extend (sub_extend s3 X) h)); [|symmetry]; apply (proj1 unused); cbn [sub_len]; rewrite l3; exact inC. }
  rewrite <- e. apply (J_ok cell T globular name_refl); auto.
  - replace (at_refl cell (P G) (AUg G g) (L (up G g)) C) with (C1 G g C).
    { rewrite (proj1 unused) in dp; [exact dp|]. cbn [sub_len]. rewrite l3. unfold C1. fold n. apply (proj1 (subst_in (S n))); cbn [sub_len sub_in]; [now rewrite ids_len|].
      rewrite ids_in by lia. pose proof (tm_scope H T _ _ _ dL) as i. unfold P in i. cbn [len] in i. exact i. }
    unfold C1, at_refl. fold n. cbn [len P]. fold n. symmetry. apply (proj1 unused). cbn [sub_len]. rewrite ids_len. exact inC.
  - rewrite tA, tL. apply same_lift_ok; auto. now rewrite <- tA.
Qed.
End Unit.
End Frames.
Print Assumptions unit_frame_derived.
