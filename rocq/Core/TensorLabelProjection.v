(* The two label maps from an ordinary binary tensor. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Desc Core.StructureNames Core.Structures
  Core.Products Core.Equations Core.Subst.
From CaTTExp Require Core.ConeLists Core.TopGroupoid.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation cl := (@cone_list Empty_set).
Local Abbreviation list_object := (ConeLists.lst mm).
Local Definition tensor_signature : Ctx K :=
  ctx_of [star; star; star; arr star (list_object [v 0; v 1]) (v 2)].

Definition binary_tensor A B :=
  at_head st s_form true 2 2 (sig_ix tensor_signature) (subs [A; B]).

Local Definition residual_signature (keep_first : bool) : Ctx K :=
  ctx_of [star; star; arr star (list_object (if keep_first then [v 0; v 1] else [v 1; v 0])) (v 0)].

Local Definition residual keep_first A :=
  ConeLists.at_ cl (ConeLists.cl_form 1) (residual_signature keep_first) (subs [A]).
Local Definition evaluation keep_first A :=
  ConeLists.at_ cl (ConeLists.cl_gen 1 0) (residual_signature keep_first) (subs [A]).
Local Definition residual_point keep_first A :=
  ConeLists.at_ cl (ConeLists.cl_lift 1 0) (residual_signature keep_first) (subs [A; unit_ star A]).

Local Definition unit_object := unit_obj st mm.
(* The unit equivalence is at object level. Reverse it with ordinary
   coherence before taking its map. *)
Local Definition top_to_unit :=
  let e := former (@product Empty_set (pr_eqv 0)) d_nil sub_empty in
  let reverse := coh_ cell (ctx_of [star; star; eqv star (v 0) (v 1)])
    (eqv star (v 1) (v 0)) (subs [unit_object; TopGroupoid.top_; e]) in
  arrow_of cell star TopGroupoid.top_ unit_object reverse.

Local Definition constant_residual keep_first from A :=
  let to := residual keep_first A in
  let point := at_head st s_lift true 0 0 (sig_ix (unit_sig mm))
    (subs [to; residual_point keep_first A]) in
  comp from TopGroupoid.top_ (TopGroupoid.bang_ from) to
    (comp TopGroupoid.top_ unit_object top_to_unit to point).

Local Definition deletion (keep_first : bool) A B :=
  let active := if keep_first then A else B in
  let ignored := if keep_first then B else A in
  let l := if keep_first then [A] else [] in
  let r := if keep_first then [] else [B] in
  let U := residual keep_first active in
  ConeLists.after mm cell 1 [ignored] l r U active
    (constant_residual keep_first ignored active) (evaluation keep_first active).

Definition binary_tensor_projection (keep_first : bool) A B :=
  at_head st s_lift true 2 2 (sig_ix tensor_signature)
    (subs [A; B; if keep_first then A else B; deletion keep_first A B]).

Definition binary_tensor_arguments : Ctx K := ctx_of [star; star].
Theorem binary_tensor_ok :
  ok_tm K bare_kernel binary_tensor_arguments (binary_tensor (v 0) (v 1)) star.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem binary_tensor_projection_ok (keep_first : bool) :
  ok_tm K bare_kernel binary_tensor_arguments (binary_tensor_projection keep_first (v 0) (v 1))
    (hom (binary_tensor (v 0) (v 1)) (if keep_first then v 0 else v 1)).
Proof. destruct keep_first; refine (snd (checks_sound K bare_kernel 60 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions binary_tensor_ok.
Print Assumptions binary_tensor_projection_ok.

Theorem binary_tensor_at D A B :
  ok_tm K bare_kernel D A star -> ok_tm K bare_kernel D B star ->
  (ok_tm K bare_kernel D (binary_tensor A B) star *
   ok_tm K bare_kernel D (binary_tensor_projection true A B) (hom (binary_tensor A B) A) *
   ok_tm K bare_kernel D (binary_tensor_projection false A B) (hom (binary_tensor A B) B))%type.
Proof.
  intros a b.
  assert (args : ok_sub K bare_kernel D (subs [A; B]) binary_tensor_arguments).
  { apply ok_snoc; [|exact b]. apply ok_snoc; [constructor|exact a]. }
  repeat split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ binary_tensor_ok).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (binary_tensor_projection_ok true)).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ (binary_tensor_projection_ok false)).
Qed.
Print Assumptions binary_tensor_at.
