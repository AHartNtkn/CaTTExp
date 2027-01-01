(* Removing an identity restriction from an ordinary projected square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping
  Presupposition PullbackConeSquareEndpointRebase PullbackSquarePastingLaws RunSound
  SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.
Local Definition chain := PullbackSquarePastingLaws.chain.
Local Definition post W X B a b p h := term (postc (Cel (Hm W X a b) h) B p).

Local Definition unit_whisk_type W B a b u :=
  let a' := thenm W W B (id_ob W) a in let b' := thenm W W B (id_ob W) b in
  eqq W B a' b' (wh W W B (id_ob W) a b u)
    (three (mH W B) a' a b b' (unit_l W B a) u (unit_l W B b)).
Local Definition unit_whisk_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition unit_whisk W B a b u :=
  gencoh unit_whisk_context (unit_whisk_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;B;a;b;u].

Local Definition unit_assoc_type W X B a p :=
  let a' := thenm W W X (id_ob W) a in
  let ap := thenm W X B a p in
  let A := thenm W X B a' p in let B' := thenm W W B (id_ob W) ap in
  eqq W B A ap (chain W B A B' ap (assoc3 W W X B (id_ob W) a p) (unit_l W B ap))
    (post W X B a' a p (unit_l W X a)).
Local Definition unit_assoc_context :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2)].
Local Definition unit_assoc W X B a p :=
  gencoh unit_assoc_context (unit_assoc_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;B;a;p].

Local Ltac solve_template Sigma Gamma D C args W_type :=
  let formed := fresh in
  assert (formed : derivable Sigma (j_ty D C)) by
    (change Sigma with ([] ++ Sigma); apply derivable_registry_extension;
      apply (run_sound [] 36 []); [eapply derive; [apply r_empty|constructor]|vm_compute; reflexivity]);
  let target := lazymatch goal with |- ?goal => goal end in
  replace target with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 28); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ W_type).

Local Lemma unit_whisk_typed Sigma Gamma W B a b u :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma u (eqm W B a b)) ->
  derivable Sigma (j_tm Gamma (unit_whisk W B a b u) (unit_whisk_type W B a b u)).
Proof.
  intros W_type B_type a_type b_type u_type.
  set (D := tel_ctx unit_whisk_context).
  set (C := unit_whisk_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [u;b;a;B;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

Local Lemma unit_assoc_typed Sigma Gamma W X B a p :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma (unit_assoc W X B a p) (unit_assoc_type W X B a p)).
Proof.
  intros W_type X_type B_type a_type p_type.
  set (D := tel_ctx unit_assoc_context).
  set (C := unit_assoc_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [p;a;B;X;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

Local Definition normalized_square_type W B a b A B' c d l r z h alpha beta :=
  eqq W B a d
    (chain W B a b d (three (mH W B) a A B' b alpha h beta) r)
    (chain W B a c d l z).
Local Definition normalize_context :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 6);eqm (v 0) (v 1) (v 3) (v 7);
   eqm (v 0) (v 1) (v 6) (v 7);eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 2) (v 4);eqm (v 0) (v 1) (v 3) (v 5);
   eqm (v 0) (v 1) (v 4) (v 6);eqm (v 0) (v 1) (v 5) (v 7);
   eqq (v 0) (v 1) (v 4) (v 5) (v 11)
     (three (mH (v 0) (v 1)) (v 4) (v 6) (v 7) (v 5) (v 14) (v 10) (v 15));
   eqq (v 0) (v 1) (v 2) (v 6) (chain (v 0) (v 1) (v 2) (v 4) (v 6) (v 12) (v 14)) (v 8);
   eqq (v 0) (v 1) (v 3) (v 7) (chain (v 0) (v 1) (v 3) (v 5) (v 7) (v 13) (v 15)) (v 9)].

Local Definition normalize_square W B a b A B' c d l r z h alpha beta L R h_eq L_eq R_eq :=
  gencoh normalize_context
    (normalized_square_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12) (v 13))
    [W;B;a;b;A;B';c;d;l;r;z;h;alpha;beta;L;R;h_eq;L_eq;R_eq].

Local Lemma normalize_square_typed Sigma Gamma W B a b A B' c d l r z h alpha beta L R h_eq L_eq R_eq :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (mapT W B)) -> derivable Sigma (j_tm Gamma b (mapT W B)) ->
  derivable Sigma (j_tm Gamma A (mapT W B)) -> derivable Sigma (j_tm Gamma B' (mapT W B)) ->
  derivable Sigma (j_tm Gamma c (mapT W B)) -> derivable Sigma (j_tm Gamma d (mapT W B)) ->
  derivable Sigma (j_tm Gamma l (eqm W B a c)) -> derivable Sigma (j_tm Gamma r (eqm W B b d)) ->
  derivable Sigma (j_tm Gamma z (eqm W B c d)) -> derivable Sigma (j_tm Gamma h (eqm W B A B')) ->
  derivable Sigma (j_tm Gamma alpha (eqm W B a A)) -> derivable Sigma (j_tm Gamma beta (eqm W B b B')) ->
  derivable Sigma (j_tm Gamma L (eqm W B A c)) -> derivable Sigma (j_tm Gamma R (eqm W B B' d)) ->
  derivable Sigma (j_tm Gamma h_eq (eqq W B A B' h (three (mH W B) A c d B' L z R))) ->
  derivable Sigma (j_tm Gamma L_eq (eqq W B a c (chain W B a A c alpha L) l)) ->
  derivable Sigma (j_tm Gamma R_eq (eqq W B b d (chain W B b B' d beta R) r)) ->
  derivable Sigma (j_tm Gamma (normalize_square W B a b A B' c d l r z h alpha beta L R h_eq L_eq R_eq)
    (normalized_square_type W B a b A B' c d l r z h alpha beta)).
Proof.
  intros W_type B_type a_type b_type A_type B'_type c_type d_type l_type r_type z_type h_type alpha_type beta_type
    L_type R_type h_eq_type L_eq_type R_eq_type.
  set (D := tel_ctx normalize_context).
  set (C := normalized_square_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11)
    (v 10) (v 9) (v 8) (v 7) (v 6) (v 5)).
  set (args := [R_eq;L_eq;h_eq;R;L;beta;alpha;h;z;r;l;d;c;B';A;b;a;B;W]).
  solve_template Sigma Gamma D C args W_type.
Qed.

From CaTTExp.Facts Require Import ProductProjectionTyping ConeProjectionFormation PullbackSquareNaturality SelfPullCellCoherences
  SelfPullSupportingCoherences SphereBridgeTyping.

From CaTTExp.Facts Require Import CompleteSubstitution.

Local Definition left_unit_context := tel_ctx [star;star;mapT (v 0) (v 1)].
Local Lemma left_unit_template Sigma :
  derivable Sigma (j_tm left_unit_context (unit_l (v 2) (v 1) (v 0))
    (eqm (v 2) (v 1) (thenm (v 2) (v 2) (v 1) (id_ob (v 2)) (v 0)) (v 0))).
Proof.
  change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
  apply (run_sound [] 32 []).
  - eapply derive; [apply r_empty|constructor].
  - vm_compute. reflexivity.
Qed.

Local Lemma unit_l_typed Sigma Gamma W X a :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma (unit_l W X a) (eqm W X (thenm W W X (id_ob W) a) a)).
Proof.
  intros checked W_type X_type a_type.
  assert (args : derivable Sigma (j_sub Gamma [a;X;W] left_unit_context)).
  { apply substitution_iff. split.
    - exact (term_context _ _ _ _ (left_unit_template Sigma)).
    - unfold left_unit_context. repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  exact (substitute_complete_term Sigma checked _ _ _ _ _ args (left_unit_template Sigma)).
Qed.

Section IdentitySquare.
Context (W X B a b p z : tm).
Local Definition I := id_ob W.
Local Definition ia := thenm W W X I a.
Local Definition ib := thenm W W X I b.
Local Definition c := thenm W X B a p.
Local Definition d := thenm W X B b p.
Local Definition ca := thenm W X B ia p.
Local Definition db := thenm W X B ib p.
Local Definition C := thenm W W B I c.
Local Definition D := thenm W W B I d.
Local Definition L := unit_l W B c.
Local Definition R := unit_l W B d.
Local Definition lc := post W X B ia a p (unit_l W X a).
Local Definition rd := post W X B ib b p (unit_l W X b).
Local Definition alpha := assoc3 W W X B I a p.
Local Definition beta := assoc3 W W X B I b p.
Local Definition h := wh W W B I c d z.

Definition identity_restriction_type :=
  eqq W B ca d (chain W B ca db d (cone_square_path W W X X B I a b p p z) rd)
    (chain W B ca c d lc z).
Definition identity_restriction :=
  normalize_square W B ca db C D c d lc rd z h alpha beta L R
    (unit_whisk W B c d z) (unit_assoc W X B a p) (unit_assoc W X B b p).

Local Opaque thenm postc assoc3 wh glue.
Theorem identity_restriction_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) -> derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) -> derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma z (eqm W B c d)) ->
  derivable Sigma (j_tm Gamma identity_restriction identity_restriction_type).
Proof.
  intros checked W_type X_type B_type a_type b_type p_type z_type.
  pose proof (object_identity_typed _ _ _ W_type) as I_type. fold I in I_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type I_type a_type) as ia_type. fold ia in ia_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type X_type I_type b_type) as ib_type. fold ib in ib_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type a_type p_type) as c_type. fold c in c_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type b_type p_type) as d_type. fold d in d_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type ia_type p_type) as ca_type. fold ca in ca_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type X_type B_type ib_type p_type) as db_type. fold db in db_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type B_type I_type c_type) as C_type. fold C in C_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ W_type W_type B_type I_type d_type) as D_type. fold D in D_type.
  pose proof (unit_l_typed _ _ _ _ _ checked W_type X_type a_type) as ua_type.
  pose proof (unit_l_typed _ _ _ _ _ checked W_type X_type b_type) as ub_type.
  pose proof (unit_l_typed _ _ _ _ _ checked W_type B_type c_type) as L_type.
  pose proof (unit_l_typed _ _ _ _ _ checked W_type B_type d_type) as R_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type ia_type a_type ua_type p_type) as lc_type.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked
    W_type X_type B_type ib_type b_type ub_type p_type) as rd_type.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ W_type W_type X_type B_type I_type a_type p_type) as alpha_type.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ W_type W_type X_type B_type I_type b_type p_type) as beta_type.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked W_type W_type B_type I_type c_type d_type z_type) as h_type.
  exact (normalize_square_typed Sigma Gamma W B ca db C D c d lc rd z h alpha beta L R _ _ _
    W_type B_type ca_type db_type C_type D_type c_type d_type lc_type rd_type z_type h_type alpha_type beta_type
    L_type R_type (unit_whisk_typed Sigma Gamma W B c d z W_type B_type c_type d_type z_type)
    (unit_assoc_typed Sigma Gamma W X B a p W_type X_type B_type a_type p_type)
    (unit_assoc_typed Sigma Gamma W X B b p W_type X_type B_type b_type p_type)).
Qed.
End IdentitySquare.
