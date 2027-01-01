(* Structural substitution through the identity boundary pastings. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution CylinderEvaluationPostcomposition DirectedArrowEquality
  FibrationUnaryWhiskering LiftArrowTransformEquations NamedTermSubstitution PasteSubstitution
  PullbackConeBaseNaturality PullbackEndpointProjectionPasting PullbackLiftTotalArrow SelfPullDataSubstitution
  SelfPullSubstitution UnaryArrowTransport UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import ChiRestrictionTermSubstitution.

Local Abbreviation move := PullbackLiftTotalArrow.move_lift_leg.
Local Abbreviation post_path := PullbackEndpointProjectionPasting.post_path.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation inv := reverse_map_equality.

Local Lemma boundary_post_substitution rho W E X p a b h :
  sub rho (post_path W E X p a b h) =
  post_path (sub rho W) (sub rho E) (sub rho X) (sub rho p) (sub rho a) (sub rho b) (sub rho h).
Proof. apply PullbackConeBaseNaturality.unary_post_path_substitution. Qed.

Local Lemma boundary_chain_substitution rho W X a b c h k :
  sub rho (chain W X a b c h k) =
  chain (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c) (sub rho h) (sub rho k).
Proof. unfold cylinder_endpoint_chain. rewrite subst_glue, subst_mH. reflexivity. Qed.

Local Lemma boundary_interchange_substitution rho variance side W U E X h a b z p :
  sub rho (lift_arrow_whiskering_interchange variance side W U E X h a b z p) =
  lift_arrow_whiskering_interchange variance side (sub rho W) (sub rho U) (sub rho E) (sub rho X)
    (sub rho h) (sub rho a) (sub rho b) (sub rho z) (sub rho p).
Proof. destruct variance; reflexivity. Qed.

Lemma boundary_coh_substitution rho D A args :
  sub rho (coh D A args) = coh D A (sub_args rho args).
Proof. reflexivity. Qed.

(* Follow the syntax of each boundary expression with substitution and
   congruence lemmas. This keeps the expanded pasting out of kernel conversion. *)
Ltac boundary_substitute step :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
    tryif constr_eq lhs rhs then reflexivity else
    lazymatch lhs with
      | sub _ (thenm _ _ _ _ _) => etransitivity; [apply subst_thenm|boundary_substitute step]
      | sub _ (id_ob _) => etransitivity; [apply subst_identity|boundary_substitute step]
      | sub _ (assoc3 _ _ _ _ _ _ _) => etransitivity; [apply SelfPullDataSubstitution.subst_assoc3|boundary_substitute step]
      | sub _ (unit_l _ _ _) => etransitivity; [apply subst_unit_l|boundary_substitute step]
      | sub _ (reflT _ _) => etransitivity; [apply subst_reflT|boundary_substitute step]
      | sub _ (post_path _ _ _ _ _ _ _) => etransitivity; [apply boundary_post_substitution|boundary_substitute step]
      | sub _ (chain _ _ _ _ _ _ _) => etransitivity; [apply boundary_chain_substitution|boundary_substitute step]
      | sub _ (inv _ _ _ _ _) => etransitivity; [apply reverse_map_equality_substitution|boundary_substitute step]
      | sub _ (move _ _ _ _ _ _ _ _ _ _ _) => etransitivity; [apply move_arrow_substitution|boundary_substitute step]
      | sub _ (post_lift_cell _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply UnaryWhiskeringEquations.post_lift_cell_substitution|boundary_substitute step]
      | sub _ (pre_lift_cell _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply UnaryWhiskeringEquations.pre_lift_cell_substitution|boundary_substitute step]
      | sub _ (lift_arrow_whiskering_interchange _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply boundary_interchange_substitution|boundary_substitute step]
      | sub _ (lift_transport_arrow_equation _ _ _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply equation_transport_substitution|boundary_substitute step]
      | sub _ (directed_arrow_equality_reverse _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply arrow_reverse_substitution|boundary_substitute step]
      | sub _ (directed_arrow_equality_chain _ _ _ _ _ _ _ _ _ _ _) =>
        etransitivity; [apply arrow_chain_substitution|boundary_substitute step]
      | sub_ty _ (eqT _ _ _) => etransitivity; [apply subst_eqT|boundary_substitute step]
      | sub_ty _ (arrv _ _ _ _ _ _) =>
        etransitivity; [apply FibrationUnaryWhiskering.whisker_type_substitution|boundary_substitute step]
      | sub_ty _ (mapT _ _) => etransitivity; [apply SelfPullSubstitution.subst_mapT|boundary_substitute step]
      | sub _ (gencoh _ _ _) => etransitivity; [apply subst_gencoh|cbn [sub_args map]; boundary_substitute step]
      | sub _ (coh _ _ _) => etransitivity; [apply boundary_coh_substitution|cbn [sub_args map]; boundary_substitute step]
      | _ =>
        tryif let rule := step lhs in idtac then
          let rule := step lhs in etransitivity; [apply rule|boundary_substitute step]
        else lazymatch lhs with
        | sub _ _ => fail 1 "Missing term substitution for" lhs
        | sub_ty _ _ => fail 1 "Missing type substitution for" lhs
        | ?fn ?arg =>
          lazymatch rhs with
          | ?gn ?arg' =>
            let F := type of fn in
            let A := type of arg in
            let B := type of lhs in
            refine (@f_equal2 F A B (fun f x => f x) fn gn arg arg' _ _);
            boundary_substitute step
          end
        end
      end
  end.
