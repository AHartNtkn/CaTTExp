(* Typing the cell component of the reverse composite of the self-pull map. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ConeProjectionFormation ContractionReflexivityTyping
  EqualityCongruenceTyping EqualityTelescopeFormation GlueTyping PasteSubstitution Presupposition ProductProjectionTyping
  PullbackFormation ResidualFormation RunSound SelfPullCellCoherences SelfPullDataSubstitution SelfPullEndomorphismFormation SelfPullFormation SelfPullLiftComparisons
  SelfPullMorphismFormation SelfPullNatPasteTyping SelfPullNestedComparisons
  SelfPullPasteFormation SelfPullProjectionCoherences SelfPullSupportingCoherences
  SelfPullWhiskComparisons SourceSubstitution TermFormation RenamingSound TypedRenaming.
Import ListNotations.

Local Lemma unary_equality_formed Σ Γ W X f g :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W X)) -> derivable Σ (j_tm Γ g (mapT W X)) ->
  derivable Σ (j_ty Γ (eqm W X f g)).
Proof.
  intros W_typed X_typed f_typed g_typed.
  apply equality_type_formation_at_last_gap; try assumption.
  apply maps_formation_iff. split; [exact (term_context _ _ _ _ W_typed)|].
  split; [exact X_typed|now constructor].
Qed.

Local Lemma coherence_endpoints Σ Γ t k gap A a b :
  definitions_ok Σ -> (match t with coh _ _ _ => True | _ => False end) ->
  derivable Σ (j_tm Γ t (cell k gap A a b)) ->
  derivable Σ (j_tm Γ a A) /\ derivable Σ (j_tm Γ b A).
Proof.
  intros registry shape typed. destruct t; try contradiction.
  apply term_derivation_iff in typed as (ps & row & premises).
  eapply typed_cell_endpoints. exact (coherence_rule_formation _ _ _ _ _ _ _ registry row premises).
Qed.

Local Lemma instantiate_weakened_three W X x0 x1 x2 x3 a j b t :
  (three (mH (wk 1 W) (wk 1 X)) (wk 1 x0) (wk 1 x1) (wk 1 x2) (wk 1 x3) a j b)[! [t]] =
  three (mH W X) x0 x1 x2 x3 (a[! [t]]) (j[! [t]]) (b[! [t]]).
Proof.
  rewrite subst_three, subst_mH.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Local Lemma instantiate_weakened_Fw W E X u x y z s z' s' t :
  (Fw (wk 1 W) (wk 1 E) (wk 1 X) (wk 1 u) (wk 1 x) (wk 1 y) (var 0)
    (wk 1 z) (wk 1 s) (wk 1 z') (wk 1 s'))[! [t]] =
  Fw W E X u x y t z s z' s'.
Proof.
  rewrite subst_Fw. now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Section Cell.
Context (Σ : list opaque) (Γ : list ty) (E X p : tm).
Context (registry : definitions_ok Σ) (total : derivable Σ (j_tm Γ E star))
  (base : derivable Σ (j_tm Γ X star)) (projection : derivable Σ (j_tm Γ p (mapT E X))).
Let one := id_ob X. Let P := pull_sg E X X p one.
Let B := gen P 0. Let u := gen P 1. Let q := gen P 2. Let i := gen P 3.
Let i0 := swap_one E X p. Let σ := [i0; p; id_ob E; E]. Let υ := [i; q; u; B].
Let m := self_m E X p. Let k := thenm B E B u m.
Let f := thenm B E X u p. Let g := thenm B X X q one.
Let mf := thenm E B X m f. Let mg := thenm E B X m g.
Let kf := thenm B B X k f. Let kg := thenm B B X k g.
Let g1 := thenm E E X (id_ob E) p. Let g2 := thenm E X X p one.
Let lft1 := lft P σ 1. Let lft2 := lft P σ 2.
Let c1' := carried_ (part_at P σ 1) [m; B]. Let d1' := drop_ (part_at P σ 1) [m; B].
Let c2' := carried_ (part_at P σ 2) [lft1; m; u; B]. Let d2' := drop_ (part_at P σ 2) [lft1; m; u; B].
Let l1 := Lc E B E X m u p c1' (id_ob E) lft1 d1'.
Let l2 := Lc E B X X m q one c2' p lft2 d2'.
Let h1 := self_e E X p. Let h2 := self_x E X p.
Let c1 := carried_ (part_at P υ 1) [k; B]. Let d1 := drop_ (part_at P υ 1) [k; B].
Let c2 := carried_ (part_at P υ 2) [h1; k; u; B]. Let d2 := drop_ (part_at P υ 2) [h1; k; u; B].
Let y1 := unit_r B E u. Let y2 := strip B X f q i.
Let s := assoc3 B E B X u m f. Let s' := assoc3 B E B X u m g.
Let M1 := Lc B B E X k u p c1 u h1 d1. Let M2 := Lc B B X X k q one c2 q h2 d2.
Let v1 := w1 B E X u p. Let v2 := w2 B E X u p q y2.
Let N1 := Psi B E X u mf g1 l1 kf s f v1. Let N2 := Psi B E X u mg g2 l2 kg s' g v2.
Let J := around B E X u p q y2.
Let T a j b := three (mH B X) kf f g kg a j b.
Let mid := three (mH E X) mf g1 g2 mg l1 i0 l2.
Let em := [h2; h1; k; q; u; B].
Let H := Hm B X kf kg.

Local Lemma one_typed : derivable Σ (j_tm Γ one (mapT X X)).
Proof. now apply object_identity_typed. Qed.
Local Lemma total_identity_typed : derivable Σ (j_tm Γ (id_ob E) (mapT E E)).
Proof. now apply object_identity_typed. Qed.
Local Lemma B_typed : derivable Σ (j_tm Γ B star).
Proof. apply pull_typed; try assumption. exact one_typed. Qed.
Local Lemma u_typed : derivable Σ (j_tm Γ u (mapT B E)).
Proof. apply pull_first_projection_typed; try assumption. exact one_typed. Qed.
Local Lemma q_i_typed : derivable Σ (j_tm Γ q (mapT B X)) /\ derivable Σ (j_tm Γ i (eqm B X f g)).
Proof. apply pull_second_projection_and_cell_typed; try assumption. exact one_typed. Qed.
Local Lemma q_typed : derivable Σ (j_tm Γ q (mapT B X)).
Proof. exact (Logic.proj1 q_i_typed). Qed.
Local Lemma i_typed : derivable Σ (j_tm Γ i (eqm B X f g)).
Proof. exact (Logic.proj2 q_i_typed). Qed.
Local Lemma m_typed : derivable Σ (j_tm Γ m (mapT E B)).
Proof. now apply self_m_typed. Qed.
Local Lemma k_typed : derivable Σ (j_tm Γ k (mapT B B)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed total B_typed u_typed m_typed). Qed.
Local Lemma f_typed : derivable Σ (j_tm Γ f (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed total base u_typed projection). Qed.
Local Lemma g_typed : derivable Σ (j_tm Γ g (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed base base q_typed one_typed). Qed.
Local Lemma mf_typed : derivable Σ (j_tm Γ mf (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total B_typed base m_typed f_typed). Qed.
Local Lemma mg_typed : derivable Σ (j_tm Γ mg (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total B_typed base m_typed g_typed). Qed.
Local Lemma kf_typed : derivable Σ (j_tm Γ kf (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed B_typed base k_typed f_typed). Qed.
Local Lemma kg_typed : derivable Σ (j_tm Γ kg (mapT B X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ B_typed B_typed base k_typed g_typed). Qed.
Local Lemma g1_typed : derivable Σ (j_tm Γ g1 (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total total base total_identity_typed projection). Qed.
Local Lemma g2_typed : derivable Σ (j_tm Γ g2 (mapT E X)).
Proof. exact (thenm_typed _ _ _ _ _ _ _ total base base projection one_typed). Qed.
Local Lemma i0_typed : derivable Σ (j_tm Γ i0 (eqm E X g1 g2)).
Proof. now apply swap_one_typed. Qed.
Local Lemma h1_typed : derivable Σ (j_tm Γ h1 (eqm B E c1 (thenm B B E k u))).
Proof. exact (self_e_typed Σ Γ E X p registry total base projection). Qed.
Local Lemma h2_typed : derivable Σ (j_tm Γ h2 (eqm B X c2 (thenm B B X k q))).
Proof. exact (self_x_typed Σ Γ E X p registry total base projection). Qed.
Local Lemma lft1_typed : derivable Σ (j_tm Γ lft1 (eqm E E c1' (thenm E B E m u))).
Proof. exact (Logic.proj1 (self_lift_comparisons_typed Σ Γ E X p m_typed)). Qed.
Local Lemma lft2_typed : derivable Σ (j_tm Γ lft2 (eqm E X c2' (thenm E B X m q))).
Proof. exact (Logic.proj1 (Logic.proj2 (self_lift_comparisons_typed Σ Γ E X p m_typed))). Qed.

Local Definition source_first_parts := pull_first_part_drop_typed Σ Γ E X p E (id_ob E) p i0 B m
  registry total total total_identity_typed B_typed m_typed.

Local Definition source_second_parts := pull_second_part_drop_typed Σ Γ E X p E (id_ob E) p i0 B u m lft1
  registry total base total total_identity_typed projection B_typed u_typed m_typed lft1_typed.

Local Definition target_first_parts := pull_first_part_drop_typed Σ Γ E X p B u q i B k
  registry total B_typed u_typed B_typed k_typed.

Local Definition target_second_parts := pull_second_part_drop_typed Σ Γ E X p B u q i B u k h1
  registry total base B_typed u_typed q_typed B_typed u_typed k_typed h1_typed.

Local Definition l1_typed := Lc_typed Σ Γ E B E X m u p c1' (id_ob E) lft1 d1'
  total B_typed total base m_typed u_typed projection (Logic.proj1 source_first_parts)
  total_identity_typed lft1_typed (Logic.proj2 source_first_parts).

Local Definition l2_typed := Lc_typed Σ Γ E B X X m q one c2' p lft2 d2'
  total B_typed base base m_typed q_typed one_typed (Logic.proj1 source_second_parts)
  projection lft2_typed (Logic.proj2 source_second_parts).

Local Lemma y1_typed : derivable Σ (j_tm Γ y1 (eqm B E (thenm B E E u (id_ob E)) u)).
Proof. exact (unit_r_typed _ _ _ _ _ B_typed total u_typed). Qed.
Local Lemma y2_typed : derivable Σ (j_tm Γ y2 (eqm B X f q)).
Proof. exact (strip_typed _ _ _ _ _ _ _ B_typed base f_typed q_typed i_typed). Qed.
Local Lemma v1_typed : derivable Σ (j_tm Γ v1 (eqm B X (thenm B E X u g1) f)).
Proof. exact (Wc_typed _ _ B E E X u (id_ob E) p u y1 B_typed total total base u_typed total_identity_typed projection u_typed y1_typed). Qed.
Local Lemma v2_typed : derivable Σ (j_tm Γ v2 (eqm B X (thenm B E X u g2) g)).
Proof. exact (Wc_typed _ _ B E X X u p one q y2 B_typed total base base u_typed projection one_typed q_typed y2_typed). Qed.
Local Lemma s_typed : derivable Σ (j_tm Γ s (eqm B X kf (thenm B E X u mf))).
Proof. exact (assoc3_typed _ _ B E B X u m f B_typed total B_typed base u_typed m_typed f_typed). Qed.
Local Lemma s'_typed : derivable Σ (j_tm Γ s' (eqm B X kg (thenm B E X u mg))).
Proof. exact (assoc3_typed _ _ B E B X u m g B_typed total B_typed base u_typed m_typed g_typed). Qed.

Let A1 := eqm B X kf f. Let A2 := eqm B X kg g. Let A3 := eqm B X f g.
Let Btype := eqm B X kf kg.
Let left_comparison := L_comp B E B E X u m u p (id_ob E) c1' lft1 d1' u y1 c1 d1.
Let right_comparison := L_comp B E B X X u m q one p c2' lft2 d2' q y2 c2 d2.

Local Definition left_comparison_typed := L_comp_typed Σ Γ B E B E X u m u p (id_ob E) c1' lft1 d1' u y1 c1 d1
  registry B_typed total B_typed total base u_typed m_typed u_typed projection total_identity_typed
  (Logic.proj1 source_first_parts) lft1_typed (Logic.proj2 source_first_parts)
  u_typed y1_typed (Logic.proj1 target_first_parts) (Logic.proj2 target_first_parts).

Local Definition right_comparison_typed := L_comp_typed Σ Γ B E B X X u m q one p c2' lft2 d2' q y2 c2 d2
  registry B_typed total B_typed base base u_typed m_typed q_typed one_typed projection
  (Logic.proj1 source_second_parts) lft2_typed (Logic.proj2 source_second_parts)
  q_typed y2_typed (Logic.proj1 target_second_parts) (Logic.proj2 target_second_parts).

Local Lemma M1_N1_typed : derivable Σ (j_tm Γ M1 A1) /\ derivable Σ (j_tm Γ N1 A1).
Proof. exact (coherence_endpoints Σ Γ left_comparison Eq 1 A1 M1 N1 registry I left_comparison_typed). Qed.
Local Lemma M2_N2_typed : derivable Σ (j_tm Γ M2 A2) /\ derivable Σ (j_tm Γ N2 A2).
Proof. exact (coherence_endpoints Σ Γ right_comparison Eq 1 A2 M2 N2 registry I right_comparison_typed). Qed.
Local Lemma M1_typed : derivable Σ (j_tm Γ M1 A1).
Proof. exact (Logic.proj1 M1_N1_typed). Qed.
Local Lemma N1_typed : derivable Σ (j_tm Γ N1 A1).
Proof. exact (Logic.proj2 M1_N1_typed). Qed.
Local Lemma M2_typed : derivable Σ (j_tm Γ M2 A2).
Proof. exact (Logic.proj1 M2_N2_typed). Qed.
Local Lemma N2_typed : derivable Σ (j_tm Γ N2 A2).
Proof. exact (Logic.proj2 M2_N2_typed). Qed.

Local Lemma around_comparison_typed : derivable Σ (j_tm Γ (around_eq B E X u p q i) (eqT A3 i J)).
Proof. exact (around_eq_typed _ _ B E X u p q i registry B_typed total base u_typed projection q_typed i_typed). Qed.
Local Lemma J_typed : derivable Σ (j_tm Γ J A3).
Proof. exact (Logic.proj2 (coherence_endpoints Σ Γ (around_eq B E X u p q i) Eq 1 A3 i J registry I around_comparison_typed)). Qed.

Local Lemma A1_formed : derivable Σ (j_ty Γ A1).
Proof. exact (unary_equality_formed _ _ B X kf f B_typed base kf_typed f_typed). Qed.
Local Lemma A2_formed : derivable Σ (j_ty Γ A2).
Proof. exact (unary_equality_formed _ _ B X kg g B_typed base kg_typed g_typed). Qed.
Local Lemma A3_formed : derivable Σ (j_ty Γ A3).
Proof. exact (unary_equality_formed _ _ B X f g B_typed base f_typed g_typed). Qed.
Local Lemma B_formed : derivable Σ (j_ty Γ Btype).
Proof. exact (unary_equality_formed _ _ B X kf kg B_typed base kf_typed kg_typed). Qed.

Local Lemma weakened_term A t C : derivable Σ (j_ty Γ A) -> derivable Σ (j_tm Γ t C) ->
  derivable Σ (j_tm (A :: Γ) (wk 1 t) (wk_ty 1 C)).
Proof.
  intros A_formed t_typed. apply (weaken_typed_term_aligned Σ Γ [A] t C registry); [|exact t_typed].
  now apply reflexivity_context_extend.
Qed.

Local Lemma three_body A a b c :
  derivable Σ (j_ty Γ A) ->
  derivable Σ (j_tm (A :: Γ) a (wk_ty 1 A1)) ->
  derivable Σ (j_tm (A :: Γ) b (wk_ty 1 A3)) ->
  derivable Σ (j_tm (A :: Γ) c (wk_ty 1 A2)) ->
  derivable Σ (j_tm (A :: Γ) (three (mH (wk 1 B) (wk 1 X)) (wk 1 kf) (wk 1 f) (wk 1 g) (wk 1 kg) a b c)
    (wk_ty 1 Btype)).
Proof.
  intros A_formed a_typed b_typed c_typed.
  exact (three_typed Σ (A :: Γ) (wk 1 B) (wk 1 X) (wk 1 kf) (wk 1 f) (wk 1 g) (wk 1 kg) a b c
    (weakened_term _ _ _ A_formed B_typed) (weakened_term _ _ _ A_formed base)
    (weakened_term _ _ _ A_formed kf_typed) (weakened_term _ _ _ A_formed f_typed)
    (weakened_term _ _ _ A_formed g_typed) (weakened_term _ _ _ A_formed kg_typed) a_typed b_typed c_typed).
Qed.

Let T' a j b := three (mH (wk 1 B) (wk 1 X)) (wk 1 kf) (wk 1 f) (wk 1 g) (wk 1 kg) a j b.
Local Lemma T'_instance a j b t :
  (T' a j b)[! [t]] = T (a[! [t]]) (j[! [t]]) (b[! [t]]).
Proof. apply instantiate_weakened_three. Qed.

Local Lemma T'_first_instance a j b : (T' (var 0) (wk 1 j) (wk 1 b))[! [a]] = T a j b.
Proof. rewrite T'_instance. now rewrite !(SourceSubstitution.subst_args_cancel_wk [a]). Qed.
Local Lemma T'_second_instance a j b : (T' (wk 1 a) (var 0) (wk 1 b))[! [j]] = T a j b.
Proof. rewrite T'_instance. now rewrite !(SourceSubstitution.subst_args_cancel_wk [j]). Qed.
Local Lemma T'_third_instance a j b : (T' (wk 1 a) (wk 1 j) (var 0))[! [b]] = T a j b.
Proof. rewrite T'_instance. now rewrite !(SourceSubstitution.subst_args_cancel_wk [b]). Qed.

Local Lemma bound_variable A : derivable Σ (j_ty Γ A) -> derivable Σ (j_tm (A :: Γ) (var 0) (wk_ty 1 A)).
Proof. intro formed. apply variable_derivable; [now apply reflexivity_context_extend|reflexivity]. Qed.

Let F1 := T' (var 0) (wk 1 i) (wk 1 M2).
Let F2 := T' (wk 1 N1) (wk 1 i) (var 0).
Let F3 := T' (wk 1 N1) (var 0) (wk 1 N2).
Let e12 := cong H F1 false A1 M1 N1 left_comparison.
Let e23 := cong H F2 false A2 M2 N2 right_comparison.
Let e34 := cong H F3 false A3 i J (around_eq B E X u p q i).

Local Lemma e12_typed : derivable Σ (j_tm Γ e12 (eqT Btype (T M1 i M2) (T N1 i M2))).
Proof.
  assert (body : derivable Σ (j_tm (A1 :: Γ) F1 (wk_ty 1 Btype))).
  { exact (three_body A1 _ _ _ A1_formed (bound_variable _ A1_formed)
      (weakened_term _ _ _ A1_formed i_typed) (weakened_term _ _ _ A1_formed M2_typed)). }
  pose proof (equality_cong_typed Σ Γ B X kf f B X kf kg F1 false M1 N1 left_comparison registry
    A1_formed B_formed body M1_typed N1_typed left_comparison_typed) as edge.
  unfold F1 in edge. repeat rewrite T'_first_instance in edge.
  exact edge.
Qed.

Local Lemma e23_typed : derivable Σ (j_tm Γ e23 (eqT Btype (T N1 i M2) (T N1 i N2))).
Proof.
  assert (body : derivable Σ (j_tm (A2 :: Γ) F2 (wk_ty 1 Btype))).
  { exact (three_body A2 _ _ _ A2_formed (weakened_term _ _ _ A2_formed N1_typed)
      (weakened_term _ _ _ A2_formed i_typed) (bound_variable _ A2_formed)). }
  pose proof (equality_cong_typed Σ Γ B X kg g B X kf kg F2 false M2 N2 right_comparison registry
    A2_formed B_formed body M2_typed N2_typed right_comparison_typed) as edge.
  unfold F2 in edge. repeat rewrite T'_third_instance in edge.
  exact edge.
Qed.

Local Lemma e34_typed : derivable Σ (j_tm Γ e34 (eqT Btype (T N1 i N2) (T N1 J N2))).
Proof.
  assert (body : derivable Σ (j_tm (A3 :: Γ) F3 (wk_ty 1 Btype))).
  { exact (three_body A3 _ _ _ A3_formed (weakened_term _ _ _ A3_formed N1_typed)
      (bound_variable _ A3_formed) (weakened_term _ _ _ A3_formed N2_typed)). }
  pose proof (equality_cong_typed Σ Γ B X f g B X kf kg F3 false i J (around_eq B E X u p q i) registry
    A3_formed B_formed body i_typed J_typed around_comparison_typed) as edge.
  unfold F3 in edge. repeat rewrite T'_second_instance in edge.
  exact edge.
Qed.

Let F l := Fw B E X u mf mg l kf s kg s'.
Let F' := Fw (wk 1 B) (wk 1 E) (wk 1 X) (wk 1 u) (wk 1 mf) (wk 1 mg) (var 0)
  (wk 1 kf) (wk 1 s) (wk 1 kg) (wk 1 s').
Let wh_m := wh E B X m f g i.
Let wh_k := wh B B X k f g i.
Let A4 := eqm E X mf mg.
Let J0 := carried_ (part_at P υ 3) em.
Let e01 := nat_paste E X p υ em.
Let e45 := push B E X u mf g1 l1 g2 i0 mg l2 kf s kg s' f v1 g v2.
Let e65 := cong H F' false A4 wh_m mid (self_a E X p).
Let e67 := whisk2 B E B X u m f g i.

Local Definition e01_typed := nat_paste_typed Σ Γ E X p B u q i B u q k h1 h2
  registry total base projection B_typed u_typed q_typed i_typed B_typed u_typed q_typed
  k_typed h1_typed h2_typed.

Local Lemma e45_typed : derivable Σ (j_tm Γ e45 (eqT Btype (T N1 J N2) (F mid))).
Proof.
  exact (push_typed Σ Γ B E X u mf g1 l1 g2 i0 mg l2 kf s kg s' f v1 g v2 registry
    B_typed total base u_typed mf_typed g1_typed l1_typed g2_typed i0_typed mg_typed l2_typed
    kf_typed s_typed kg_typed s'_typed f_typed v1_typed g_typed v2_typed).
Qed.

Local Lemma wh_m_typed : derivable Σ (j_tm Γ wh_m A4).
Proof. exact (wh_typed _ _ E B X m f g i registry total B_typed base m_typed f_typed g_typed i_typed). Qed.
Local Lemma wh_k_typed : derivable Σ (j_tm Γ wh_k Btype).
Proof. exact (wh_typed _ _ B B X k f g i registry B_typed B_typed base k_typed f_typed g_typed i_typed). Qed.
Local Lemma mid_typed : derivable Σ (j_tm Γ mid A4).
Proof. exact (three_typed _ _ E X mf g1 g2 mg l1 i0 l2 total base mf_typed g1_typed g2_typed mg_typed l1_typed i0_typed l2_typed). Qed.
Local Lemma A4_formed : derivable Σ (j_ty Γ A4).
Proof. exact (unary_equality_formed _ _ E X mf mg total base mf_typed mg_typed). Qed.

Local Lemma e65_typed : derivable Σ (j_tm Γ e65 (eqT Btype (F wh_m) (F mid))).
Proof.
  assert (body : derivable Σ (j_tm (A4 :: Γ) F' (wk_ty 1 Btype))).
  { exact (Fw_typed Σ (A4 :: Γ) (wk 1 B) (wk 1 E) (wk 1 X) (wk 1 u) (wk 1 mf) (wk 1 mg)
      (var 0) (wk 1 kf) (wk 1 s) (wk 1 kg) (wk 1 s')
      (weakened_term _ _ _ A4_formed B_typed) (weakened_term _ _ _ A4_formed total)
      (weakened_term _ _ _ A4_formed base) (weakened_term _ _ _ A4_formed u_typed)
      (weakened_term _ _ _ A4_formed mf_typed) (weakened_term _ _ _ A4_formed mg_typed)
      (bound_variable _ A4_formed) (weakened_term _ _ _ A4_formed kf_typed)
      (weakened_term _ _ _ A4_formed s_typed) (weakened_term _ _ _ A4_formed kg_typed)
      (weakened_term _ _ _ A4_formed s'_typed)). }
  pose proof (self_a_typed Σ Γ E X p registry total base projection) as coherence.
  pose proof (equality_cong_typed Σ Γ E X mf mg B X kf kg F' false wh_m mid (self_a E X p)
    registry A4_formed B_formed body wh_m_typed mid_typed coherence) as edge.
  assert (instantiate : forall t, F'[! [t]] = F t) by (intro t; apply instantiate_weakened_Fw).
  rewrite (instantiate wh_m), (instantiate mid) in edge. exact edge.
Qed.

Local Lemma e67_typed : derivable Σ (j_tm Γ e67 (eqT Btype (F wh_m) wh_k)).
Proof.
  exact (whisk2_typed _ _ B E B X u m f g i registry B_typed total B_typed base u_typed m_typed f_typed g_typed i_typed).
Qed.

Local Lemma F_typed l : derivable Σ (j_tm Γ l A4) -> derivable Σ (j_tm Γ (F l) Btype).
Proof.
  intro typed. exact (Fw_typed _ _ B E X u mf mg l kf s kg s' B_typed total base u_typed mf_typed mg_typed
    typed kf_typed s_typed kg_typed s'_typed).
Qed.

Local Lemma T_typed a j b : derivable Σ (j_tm Γ a A1) -> derivable Σ (j_tm Γ j A3) ->
  derivable Σ (j_tm Γ b A2) -> derivable Σ (j_tm Γ (T a j b) Btype).
Proof.
  intros left middle right. exact (three_typed _ _ B X kf f g kg a j b B_typed base kf_typed f_typed g_typed kg_typed left middle right).
Qed.

Let points := [J0; T M1 i M2; T N1 i M2; T N1 i N2; T N1 J N2; F mid; F wh_m; wh_k].
Let edges := [(0, 1, e01); (1, 2, e12); (2, 3, e23); (3, 4, e34); (4, 5, e45); (6, 5, e65); (6, 7, e67)].

Local Lemma vertex_types : Forall (fun t => derivable Σ (j_tm Γ t Btype)) points.
Proof.
  constructor; [exact (Logic.proj1
    (nat_paste_endpoints_typed Σ Γ E X p B u q i B u q k h1 h2 registry e01_typed))|].
  constructor; [now apply T_typed; [apply M1_typed|apply i_typed|apply M2_typed]|].
  constructor; [now apply T_typed; [apply N1_typed|apply i_typed|apply M2_typed]|].
  constructor; [now apply T_typed; [apply N1_typed|apply i_typed|apply N2_typed]|].
  constructor; [now apply T_typed; [apply N1_typed|apply J_typed|apply N2_typed]|].
  constructor; [now apply F_typed, mid_typed|].
  constructor; [now apply F_typed, wh_m_typed|].
  now constructor; [apply wh_k_typed|constructor].
Qed.

Local Lemma edge_types : Forall (typed_glue_edge Σ Γ H points) edges.
Proof.
  constructor; [exists J0, (T M1 i M2); now repeat split; try apply e01_typed|].
  constructor; [exists (T M1 i M2), (T N1 i M2); now repeat split; try apply e12_typed|].
  constructor; [exists (T N1 i M2), (T N1 i N2); now repeat split; try apply e23_typed|].
  constructor; [exists (T N1 i N2), (T N1 J N2); now repeat split; try apply e34_typed|].
  constructor; [exists (T N1 J N2), (F mid); now repeat split; try apply e45_typed|].
  constructor; [exists (F wh_m), (F mid); now repeat split; try apply e65_typed|].
  constructor; [exists (F wh_m), wh_k; now repeat split; try apply e67_typed|].
  constructor.
Qed.

Local Definition template_hom := Hm (var 0) (var 1) (var 2) (var 3).
Local Definition template_points := vs 4 8.
Local Definition template_edges := [(0, 1, var 12); (1, 2, var 13); (2, 3, var 14); (3, 4, var 15);
  (4, 5, var 16); (6, 5, var 17); (6, 7, var 18)].

Local Lemma path_type_formed : derivable Σ (j_ty (glue_domain H points edges) (glue_codomain H points edges 0 7)).
Proof.
  change (derivable ([] ++ Σ) (j_ty (glue_domain template_hom template_points template_edges)
    (glue_codomain template_hom template_points template_edges 0 7))).
  apply derivable_registry_extension. apply (run_sound [] 30 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma path_coherent : coherent (glue_domain H points edges) (glue_codomain H points edges 0 7).
Proof.
  change (coherent (glue_domain template_hom template_points template_edges)
    (glue_codomain template_hom template_points template_edges 0 7)).
  apply (coherent_b_sound 25). vm_compute. reflexivity.
Qed.

Theorem self_i_typed : derivable Σ (j_tm Γ (self_i E X p) (eqq B X kf kg J0 wh_k)).
Proof.
  exact (glue_typed_from_coherent_template Σ Γ H points edges 0 7 J0 wh_k B_formed vertex_types edge_types
    eq_refl eq_refl path_type_formed path_coherent).
Qed.
End Cell.

Theorem self_pull_right_unit_typed Σ Γ E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  let P := pull_sg E X X p (id_ob X) in let B := gen P 0 in
  derivable Σ (j_tm Γ (self_pull_right_unit E X p)
    (eqm B B (thenm B E B (gen P 1) (self_m E X p)) (id_ob B))).
Proof.
  intros registry total base projection P B.
  exact (self_pull_right_unit_typed_from_cell E X p Σ Γ registry total base projection
    (self_i_typed Σ Γ E X p registry total base projection)).
Qed.

Theorem self_pull_typed Σ Γ E X p :
  definitions_ok Σ -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  let B := pull E X X p (id_ob X) in
  derivable Σ (j_tm Γ (fst (self_pull E X p)) (Inv1 E B)) /\
  derivable Σ (j_tm Γ (snd (self_pull E X p)) (Inv2 E B (self_m E X p) (fst (self_pull E X p)))).
Proof.
  intros registry total base projection B.
  apply self_pull_typed_from_right_unit; try assumption.
  exact (self_pull_right_unit_typed Σ Γ E X p registry total base projection).
Qed.
