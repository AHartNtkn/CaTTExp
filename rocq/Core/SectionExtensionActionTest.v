(* The determined extension action preserves the test leg of the comma. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations
  Core.Structures Core.StructureNames Core.ExtensionSections Core.SectionExtensionAction.
Import ListNotations.
Module Action := SectionExtensionAction.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation E := section_extension_prefix.
Local Definition source := Action.source.
Local Definition target := Action.target.
Local Definition src_projection :=
  at_head st s_gen false 5 7 (sig_ix (ext_sig true)) (subs [v 1; v 0; v 2; v 5; v 6]).
Local Definition tgt_projection := subst_tm src_projection (tsub 5 7).
Local Definition p := mp source (v 5) src_projection.
Local Definition p' := mp target (v 7) tgt_projection.
Local Definition test := mp (v 5) (v 7) (v 9).
Local Definition f := mp source target section_extension_action.

Definition section_extension_action_test_type :=
  eqv (hom source (v 7)) (tm (cmp p test)) (tm (cmp f p')).
Local Definition base :=
  pf (thn cell (one_r cell p)
    (turn cell (thn cell (post_ cell Action.unity p) (one_l cell p)))).
Definition section_extension_action_test :=
  former (st (mk_st s_nat true 5 0)) (d_ctx E [] (d_ty section_extension_action_test_type d_nil))
    (sub_extend (ids 11) base).
Theorem section_extension_action_test_ok :
  ok_tm K bare_kernel section_extension_action_context section_extension_action_test section_extension_action_test_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_extension_action_test_ok.
