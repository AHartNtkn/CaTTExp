(* The ordinary action of a prefix morphism on the evaluation domain
   preserves its projection to the fixed family. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Structures
  Core.StructureNames Core.ExtensionSections.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).

Definition section_extension_prefix := Brep.take 7 extension_sections_signature.
Local Abbreviation E := section_extension_prefix.
Local Abbreviation q := 5.
Local Abbreviation n := 7.
Local Definition source := ext_head st true (v 1) (v 0) (v 2) (v 5) (v 6).
Local Definition target := subst_tm source (tsub q n).
Local Definition first := at_head st s_gen false 5 6 (sig_ix (ext_sig true))
  (subs [v 1; v 0; v 2; v 5; v 6]).
Local Definition second := subst_tm first (tsub q n).
Local Definition action_index := d_ctx E [] (d_ty (hom source target) d_nil).
Local Definition at_identity :=
  former (st (mk_st s_nat true q 0)) action_index
    (prefix_args q E n (ids n) (ids n) (fun k => unit_ star (v k))
      (one_at st cell bare_same (@multimap Empty_set) q E) (unit_ star source)).
Local Definition beta :=
  former (st (mk_st s_nat_beta true q 0)) action_index (sub_extend (ids n) (unit_ star source)).
Local Definition unity := eqn source source at_identity (unit_ star source) beta.
Local Definition base := pf (turn cell (thn cell (post_ cell unity (mp source (v 1) first))
  (one_l cell (mp source (v 1) first)))).

Definition section_extension_action_context :=
  ncx st cell bare_same (@multimap Empty_set) q E n.
Definition section_extension_action :=
  former (st (mk_st s_nat true q 0)) action_index (sub_extend (ids 11) (unit_ star source)).
Definition section_extension_action_projection_type :=
  eqv (hom source (v 1)) first (comp source target section_extension_action (v 1) second).
Definition section_extension_action_projection :=
  former (st (mk_st s_nat true q 0)) (d_ctx E [] (d_ty section_extension_action_projection_type d_nil))
    (sub_extend (ids 11) base).
Theorem section_extension_action_ok :
  ok_tm K bare_kernel section_extension_action_context section_extension_action (hom source target).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem section_extension_action_projection_ok :
  ok_tm K bare_kernel section_extension_action_context
    section_extension_action_projection section_extension_action_projection_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions section_extension_action_ok.
Print Assumptions section_extension_action_projection_ok.
