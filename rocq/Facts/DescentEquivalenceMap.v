From Stdlib Require Import Lia.
(* The canonical comparison from the pseudo pushout of the restricted total objects. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition FibrationPremiseTyping ProductProjectionTyping
  PullbackFormation PushoutRecursor SelfPullCellCoherences SelfPullSupportingCoherences
  SphereBridgeTyping UnaryArrowTransport.
Import ListNotations.

Section EquivalenceDescent.
Context (A B C S E j k iB iC p c : tm).
Local Definition PB := pull_sg E B S p iB.
Local Definition PC := pull_sg E C S p iC.
Local Definition EB := gen PB 0.
Local Definition EC := gen PC 0.
Local Definition eB := gen PB 1.
Local Definition eC := gen PC 1.
Local Definition pB := gen PB 2.
Local Definition P := pull_sg EB A B pB j.
Local Definition D := gen P 0.
Local Definition u := gen P 1.
Local Definition x := gen P 2.
Local Definition v := thenm D A C x k.
Local Definition ea := thenm D EB E u eB.
Local Definition start := thenm D E S ea p.
Local Definition first := thenm D EB S u (thenm EB E S eB p).
Local Definition second := thenm D EB S u (thenm EB B S pB iB).
Local Definition third := thenm D B S (thenm D EB B u pB) iB.
Local Definition fourth := thenm D B S (thenm D A B x j) iB.
Local Definition fifth := thenm D A S x (thenm A B S j iB).
Local Definition sixth := thenm D A S x (thenm A C S k iC).
Local Definition finish := thenm D C S v iC.
Local Definition join := cylinder_endpoint_chain D S.
Local Definition r01 := assoc3 D EB E S u eB p.
Local Definition r12 := wh D EB S u (thenm EB E S eB p) (thenm EB B S pB iB) (gen PB 3).
Local Definition r23 := reverse_map_equality D S third second (assoc3 D EB B S u pB iB).
Local Definition r34 := term (postc (Cel (Hm D B (thenm D EB B u pB) (thenm D A B x j)) (gen P 3)) S iB).
Local Definition r45 := assoc3 D A B S x j iB.
Local Definition r56 := wh D A S x (thenm A B S j iB) (thenm A C S k iC) c.
Local Definition r67 := reverse_map_equality D S finish sixth (assoc3 D A C S x k iC).
Local Definition comparison := join start fifth finish
  (join start third fifth (join start first third r01 (join first second third r12 r23))
    (join third fourth fifth r34 r45))
  (join fifth sixth finish r56 r67).
Definition descent_equivalence_overlap := into_pull E C S p iC D ea v comparison.
Local Definition beta := cone_beta PC [comparison; v; ea; D] 1.
Local Definition glue := reverse_map_equality D E (thenm D EC E descent_equivalence_overlap eC) ea beta.

Local Definition descent_equivalence_overlap_over_C :=
  cone_beta PC [comparison;v;ea;D] 2.

Local Definition pC := gen PC 2.
Local Definition PC_A := pull_sg EC A C pC k.
Local Definition DC := gen PC_A 0.

Definition descent_equivalence_transport :=
  into_pull EC A C pC k D descent_equivalence_overlap x descent_equivalence_overlap_over_C.

Definition descent_equivalence_transport_over_A :=
  cone_beta PC_A [descent_equivalence_overlap_over_C; x; descent_equivalence_overlap; D] 2.

Definition descent_equivalence_map := pushout_rec D EB EC u descent_equivalence_overlap E eB eC glue.

Theorem descent_equivalence_transport_and_map_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ j (mapT A B)) -> derivable Σ (j_tm Γ k (mapT A C)) ->
  derivable Σ (j_tm Γ iB (mapT B S)) -> derivable Σ (j_tm Γ iC (mapT C S)) ->
  derivable Σ (j_tm Γ p (mapT E S)) ->
  derivable Σ (j_tm Γ c (eqm A S (thenm A B S j iB) (thenm A C S k iC))) ->
  derivable Σ (j_tm Γ descent_equivalence_map (mapT (gen (pushout_sg D EB EC u descent_equivalence_overlap) 0) E)) /\
  derivable Σ (j_tm Γ descent_equivalence_transport (mapT D DC)) /\
  derivable Σ (j_tm Γ descent_equivalence_transport_over_A
    (eqm D A (thenm D DC A descent_equivalence_transport (gen PC_A 2)) x)).
Proof.
  intros checked At Bt Ct St Et jt kt iBt iCt pt ct.
  pose proof (pull_typed Σ Γ E B S p iB checked Et Bt St pt iBt) as EBt.
  pose proof (pull_typed Σ Γ E C S p iC checked Et Ct St pt iCt) as ECt.
  pose proof (pull_first_projection_typed Σ Γ E B S p iB checked Et Bt St pt iBt) as eBt.
  pose proof (pull_first_projection_typed Σ Γ E C S p iC checked Et Ct St pt iCt) as eCt.
  destruct (pull_second_projection_and_cell_typed Σ Γ E B S p iB checked Et Bt St pt iBt) as [pBt iBt'].
  pose proof (pull_typed Σ Γ EB A B pB j checked EBt At Bt pBt jt) as Dt.
  pose proof (pull_first_projection_typed Σ Γ EB A B pB j checked EBt At Bt pBt jt) as ut.
  destruct (pull_second_projection_and_cell_typed Σ Γ EB A B pB j checked EBt At Bt pBt jt) as [xt it].
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt EBt Et ut eBt) as eat.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt EBt Bt ut pBt) as uBt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt At Bt xt jt) as xBt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt At Ct xt kt) as vt.
  pose proof (thenm_typed _ _ _ _ _ _ _ EBt Et St eBt pt) as ep_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ EBt Bt St pBt iBt) as pBi_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt St jt iBt) as left_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct St kt iCt) as right_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt Et St eat pt) as startt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt EBt St ut ep_type) as firstt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt EBt St ut pBi_type) as secondt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt Bt St uBt iBt) as thirdt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt Bt St xBt iBt) as fourtht.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt At St xt left_type) as fiftht.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt At St xt right_type) as sixtht.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt Ct St vt iCt) as finisht.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Dt EBt Et St ut eBt pt) as r01t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked Dt EBt St ut ep_type pBi_type iBt') as r12t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Dt EBt Bt St ut pBt iBt) as f23.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Dt St thirdt secondt f23) as r23t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ checked Dt Bt St uBt xBt it iBt) as r34t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Dt At Bt St xt jt iBt) as r45t.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ checked Dt At St xt left_type right_type ct) as r56t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Dt At Ct St xt kt iCt) as f67.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Dt St finisht sixtht f67) as r67t.
  unfold comparison.
  assert (comparison_type : derivable Σ (j_tm Γ comparison (eqm D S start finish))).
  { unfold comparison, join. repeat (apply cylinder_endpoint_chain_typed; try assumption). }
  pose proof (into_pull_typed Σ Γ E C S p iC D ea v comparison checked Et Ct St pt iCt Dt eat vt comparison_type)
    as overlap_type.
  pose proof (pull_first_beta_typed Σ Γ E C S p iC D ea v comparison checked Et Ct St pt iCt Dt eat vt comparison_type)
    as beta_type.
  pose proof (thenm_typed _ _ _ _ _ _ _ Dt ECt Et overlap_type eCt) as through.
  pose proof (reverse_map_equality_typed _ _ _ _ _ _ _ Dt Et through eat beta_type) as glue_type.
  split.
  { exact (pushout_rec_typed Σ Γ D EB EC u descent_equivalence_overlap E eB eC glue
      checked Dt EBt ECt ut overlap_type Et eBt eCt glue_type). }
  destruct (pull_second_projection_and_cell_typed Σ Γ E C S p iC checked Et Ct St pt iCt)
    as [pCt _].
  pose proof (pull_projection_beta_typed Σ Γ E C S p iC D ea v comparison false
    checked Et Ct St pt iCt Dt eat vt comparison_type) as over_C.
  split.
  - exact (into_pull_typed Σ Γ EC A C pC k D descent_equivalence_overlap x descent_equivalence_overlap_over_C
      checked ECt At Ct pCt kt Dt overlap_type xt over_C).
  - exact (pull_projection_beta_typed Σ Γ EC A C pC k D descent_equivalence_overlap x
      descent_equivalence_overlap_over_C false checked ECt At Ct pCt kt Dt overlap_type xt over_C).
Qed.
End EquivalenceDescent.


Theorem canonical_descent_equivalence_map_typed Σ Γ A B C j k variance side G :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ j (mapT A B)) -> derivable Σ (j_tm Γ k (mapT A C)) ->
  let Q := gen (pushout_sg A B C j k) in
  let S := Q 0 in let iB := Q 1 in let iC := Q 2 in let c := Q 3 in
  Forall (derivable Σ) (families_ok Γ [Fibration S variance side G]) ->
  let E := part_of G 0 in let p := part_of G 1 in
  let PB := pull_sg E B S p iB in let PC := pull_sg E C S p iC in
  let overlap_signature := pull_sg (gen PB 0) A B (gen PB 2) j in
  let D := gen overlap_signature 0 in
  let target := gen (pushout_sg D (gen PB 0) (gen PC 0) (gen overlap_signature 1)
    (descent_equivalence_overlap A B C S E j k iB iC p c)) 0 in
  derivable Σ (j_tm Γ (descent_equivalence_map A B C S E j k iB iC p c) (mapT target E)).
Proof.
  intros checked At Bt Ct jt kt Q S iB iC c family E p PB PC D0 D target.
  destruct (pushout_generators_typed Σ Γ A B C j k checked At Bt Ct jt kt)
    as (St & iBt & iCt & ct).
  pose proof (fibration_part_typed Σ Γ S variance side G 0 family ltac:(cbv; lia)) as Et.
  pose proof (fibration_part_typed Σ Γ S variance side G 1 family ltac:(cbv; lia)) as pt.
  exact (Logic.proj1 (descent_equivalence_transport_and_map_typed A B C S E j k iB iC p c Σ Γ
    checked At Bt Ct St Et jt kt iBt iCt pt ct)).
Qed.
