(* Read a round trip along a map respected by both legs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition
  ProductProjectionTyping SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences
  SphereBridgeTyping UnaryArrowTransport.

Section Readback.
Context (A B C f g p q h k : tm).
Local Definition start := thenm A A C (thenm A B A f g) p.
Local Definition middle := thenm A B C f (thenm B A C g p).
Local Definition finish := thenm A B C f q.
Definition roundtrip_readback :=
  cylinder_endpoint_chain A C start finish p
    (cylinder_endpoint_chain A C start middle finish
      (assoc3 A B A C f g p) (wh A B C f (thenm B A C g p) q k)) h.

Theorem roundtrip_readback_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ q (mapT B C)) ->
  derivable Σ (j_tm Γ h (eqm A C finish p)) ->
  derivable Σ (j_tm Γ k (eqm B C (thenm B A C g p) q)) ->
  derivable Σ (j_tm Γ roundtrip_readback (eqm A C start p)).
Proof.
  intros registry At Bt Ct ft gt pt qt ht kt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt At Ct gt pt) as gp.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt At ft gt) as fg.
  pose proof (thenm_typed _ _ _ _ _ _ _ At At Ct fg pt) as st.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft gp) as mt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft qt) as et.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ At Bt At Ct ft gt pt) as assoc.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ registry At Bt Ct ft gp qt kt) as aligned.
  pose proof (cylinder_endpoint_chain_typed _ _ A C start middle finish _ _ At Ct st mt et assoc aligned) as first.
  exact (cylinder_endpoint_chain_typed _ _ A C start finish p _ _ At Ct st et pt first ht).
Qed.
End Readback.
Section Roundtrip.
Context (A B C D f g p q F G first second triangle : tm).
Local Definition qG := thenm B D C q G.
Local Definition f_q := thenm A B D f q.
Local Definition p_F := thenm A C D p F.
Local Definition F_G := thenm C D C F G.
Local Definition i := id_ob C.
Local Definition x0 := thenm A B C f qG.
Local Definition x1 := thenm A D C f_q G.
Local Definition x2 := thenm A D C p_F G.
Local Definition x3 := thenm A C C p F_G.
Local Definition x4 := thenm A C C p i.
Local Definition step01 := reverse_map_equality A C x1 x0 (assoc3 A B D C f q G).
Local Definition step12 := term (postc (Cel (Hm A D f_q p_F) first) C G).
Local Definition step23 := assoc3 A C D C p F G.
Local Definition step34 := wh A C C p F_G i triangle.
Local Definition step4p := SelfPull.unit_r A C p.
Local Definition paste := cylinder_endpoint_chain A C.
Local Definition return_projection :=
  paste x0 x3 p
    (paste x0 x2 x3 (paste x0 x1 x2 step01 step12) step23)
    (paste x3 x4 p step34 step4p).

Definition projection_roundtrip := roundtrip_readback A B C f g p qG return_projection second.
Definition projection_roundtrip_type := eqm A C (thenm A A C (thenm A B A f g) p) p.

Theorem projection_roundtrip_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ C star) -> derivable Σ (j_tm Γ D star) ->
  derivable Σ (j_tm Γ f (mapT A B)) -> derivable Σ (j_tm Γ g (mapT B A)) ->
  derivable Σ (j_tm Γ p (mapT A C)) -> derivable Σ (j_tm Γ q (mapT B D)) ->
  derivable Σ (j_tm Γ F (mapT C D)) -> derivable Σ (j_tm Γ G (mapT D C)) ->
  derivable Σ (j_tm Γ first (eqm A D f_q p_F)) ->
  derivable Σ (j_tm Γ second (eqm B C (thenm B A C g p) qG)) ->
  derivable Σ (j_tm Γ triangle (eqm C C F_G i)) ->
  derivable Σ (j_tm Γ projection_roundtrip projection_roundtrip_type).
Proof.
  intros registry At Bt Ct Dt ft gt pt qt Ft Gt first_t second_t triangle_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Bt Dt Ct qt Gt) as qGt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Dt ft qt) as fqt.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Dt pt Ft) as pFt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Ct Dt Ct Ft Gt) as FGt.
  pose proof (object_identity_typed _ _ _ Ct) as it.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Bt Ct ft qGt) as x0t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct fqt Gt) as x1t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Dt Ct pFt Gt) as x2t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Ct pt FGt) as x3t.
  pose proof (thenm_typed _ _ _ _ _ _ _ At Ct Ct pt it) as x4t.
  pose proof (assoc3_typed Σ Γ A B D C f q G At Bt Dt Ct ft qt Gt) as assoc.
  pose proof (reverse_map_equality_typed Σ Γ A C x1 x0 _ At Ct x1t x0t assoc) as step01t.
  pose proof (sphere_post_equation_typed Σ Γ A D C f_q p_F first G registry At Dt Ct fqt pFt first_t Gt) as step12t.
  pose proof (assoc3_typed Σ Γ A C D C p F G At Ct Dt Ct pt Ft Gt) as step23t.
  pose proof (wh_typed Σ Γ A C C p F_G i triangle registry At Ct Ct pt FGt it triangle_t) as step34t.
  pose proof (SelfPullProjectionCoherences.unit_r_typed Σ Γ A C p At Ct pt) as step4pt.
  pose proof (cylinder_endpoint_chain_typed Σ Γ A C x0 x1 x2 _ _ At Ct x0t x1t x2t step01t step12t) as step02t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ A C x0 x2 x3 _ _ At Ct x0t x2t x3t step02t step23t) as step03t.
  pose proof (cylinder_endpoint_chain_typed Σ Γ A C x3 x4 p _ _ At Ct x3t x4t pt step34t step4pt) as step3pt.
  pose proof (cylinder_endpoint_chain_typed Σ Γ A C x0 x3 p _ _ At Ct x0t x3t pt step03t step3pt) as return_t.
  exact (roundtrip_readback_typed A B C f g p qG return_projection second Σ Γ
    registry At Bt Ct ft gt pt qGt return_t second_t).
Qed.
End Roundtrip.
