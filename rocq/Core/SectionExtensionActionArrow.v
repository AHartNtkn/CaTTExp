(* The determined section action preserves the directed comma entry
   with its two specified endpoint comparisons. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.Structures Core.StructureNames Core.ExtensionSections Core.SectionExtensionAction
  Core.SectionExtensionActionTest.
From CaTTExp Require Import Core.SectionExtensionActionLabel Core.SectionExtensionActionLabelIdentity Core.SectionExtensionActionTransport.
Import ListNotations.
Module Action := SectionExtensionAction.
Module Test := SectionExtensionActionTest.
Module Center := SectionExtensionActionTransport.AtIdentity.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := section_extension_prefix.
Local Definition S0 := v 0.
Local Definition R := v 1.
Local Definition W := v 5.
Local Definition W' := v 7.
Local Definition u := mp R S0 (v 2).
Local Definition w := mp W S0 (v 6).
Local Definition w' := mp W' S0 (v 8).
Local Definition g := mp W W' (v 9).
Local Definition C := Action.source.
Local Definition C' := Action.target.
Local Definition h := mp C C' section_extension_action.
Local Definition l := mp C R Action.first.
Local Definition l' := mp C' R Action.second.
Local Definition r := Test.p.
Local Definition r' := Test.p'.
Local Definition delta :=
  at_head st s_gen false 5 8 (sig_ix (ext_sig true)) (subs [R; S0; tm u; W; tm w]).
Local Definition delta' := subst_tm delta (tsub 5 7).
Local Definition left := eqn C R (tm l) (tm (cmp h l')) section_extension_action_projection.
Local Definition right := eqn C W' (tm (cmp r g)) (tm (cmp h r')) section_extension_action_test.
Local Definition label := eqn W S0 (tm w) (tm (cmp g w')) section_extension_action_label.
Local Definition a := tm (cmp l u).
Local Definition b := tm (cmp r w).
Definition section_extension_action_arrow_type :=
  eqv (arr (hom C S0) a b) delta (extension_action_transport u w w' l r l' r' h g left label right delta').

Local Definition identity_args := one_sub st cell bare_same (@multimap Empty_set) 5 E 7.
Local Definition left_beta :=
  former (st (mk_st s_nat_beta true 5 0))
    (d_ctx E [] (d_ty section_extension_action_projection_type d_nil))
    (sub_extend (ids 7) Action.base).
Local Definition right_beta :=
  former (st (mk_st s_nat_beta true 5 0))
    (d_ctx E [] (d_ty section_extension_action_test_type d_nil))
    (sub_extend (ids 7) Test.base).
Local Definition center :=
  subst_tm Center.proof
    (subs [C; R; W; S0; tm u; tm w; tm l; tm r; delta;
      Action.at_identity; Action.beta;
      subst_tm section_extension_action_projection identity_args; left_beta;
      subst_tm section_extension_action_label identity_args; section_extension_label_identity;
      subst_tm section_extension_action_test identity_args; right_beta]).
Local Lemma center_ok :
  ok_tm K bare_kernel E center (subst_ty section_extension_action_arrow_type identity_args).
Proof. refine (snd (checks_sound K bare_kernel 90 _ _ _ _)); vm_compute; reflexivity. Qed.

Definition section_extension_action_arrow :=
  former (st (mk_st s_nat true 5 0))
    (d_ctx E [] (d_ty section_extension_action_arrow_type d_nil))
    (sub_extend (ids 11) center).
Theorem section_extension_action_arrow_ok :
  ok_tm K bare_kernel section_extension_action_context section_extension_action_arrow
    section_extension_action_arrow_type.
Proof. refine (snd (checks_sound K bare_kernel 95 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions section_extension_action_arrow_ok.
