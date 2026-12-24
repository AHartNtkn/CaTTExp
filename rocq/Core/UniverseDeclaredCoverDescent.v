(* Apply the cover-descent derivation to the actual representation
   projection in a formed declaration prefix. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Desc Core.RelativeImage
  Core.ImageCoverDescentTriangle Core.UniverseDeclarations Core.UniverseClosureChecking
  Core.UniverseDeclaredRepresentations Core.OrdinaryHeadRelabel
  Core.OrdinaryDeclaredTyping.
Import ListNotations.

Local Abbreviation K := (head declaration_name).
Local Abbreviation st := (@structure declaration_name).
Local Abbreviation cell := (@rule declaration_name).
Local Abbreviation v := (@var K).
Local Abbreviation name := (@ordinary_head_in declaration_name).
Definition declaration_cover_descent_context :=
  relabel_ctx name image_cover_descent_triangle_context.
Local Definition generic_inverse := relabel_tm name image_cover_descent_triangle.
Local Definition generic_comparison := relabel_tm name image_cover_descent_triangle_arrow.
Local Definition generic_result := subs [v 0; v 1; v 2].
Local Lemma generic_inverse_ok es :
  ok_tm K (declaration_table es) declaration_cover_descent_context generic_inverse (member_type 0 generic_result).
Proof.
  exact (ordinary_tm_in_declarations es _ _ _ (fst image_cover_descent_triangle_ok)).
Qed.
Local Lemma generic_comparison_ok es :
  ok_tm K (declaration_table es) declaration_cover_descent_context generic_comparison
    (member_type 1 (sub_extend generic_result generic_inverse)).
Proof.
  exact (ordinary_tm_in_declarations es _ _ _ (snd image_cover_descent_triangle_ok)).
Qed.

Definition declaration_cover_descent_at es G args :
  ok_sub K (declaration_table es) G args declaration_cover_descent_context ->
  let result := subs [sub_lookup args 0; sub_lookup args 1; sub_lookup args 2] in
  let i := subst_tm generic_inverse args in
  let c := subst_tm generic_comparison args in
  (ok_tm K (declaration_table es) G i (member_type 0 result) *
   ok_tm K (declaration_table es) G c (member_type 1 (sub_extend result i)))%type.
Proof.
  intros typed. cbv zeta.
  assert (scope : ctx_in declaration_cover_descent_context = true) by reflexivity.
  split.
  - exact (tm_subst K _ _ _ _ typed scope _ _
      (generic_inverse_ok es)).
  - exact (tm_subst K _ _ _ _ typed scope _ _
      (generic_comparison_ok es)).
Qed.

Local Definition img := relative_image st cell.
Local Definition pr := relative_image_projection st cell.
Local Definition law X Y p c :=
  eqv (hom (img X Y p) Y) (arrow_of cell star (img X Y p) Y c) (pr X Y p).

Definition declared_membership_descent_args
    (family : nat) (A B f R u D d comparison triangle over_B over_B_law over_R over_R_law : Tm K) :=
  subs (representation_data family A B f ++
    [R; u; D; d; comparison; triangle; over_B; over_B_law; over_R; over_R_law]).

Theorem declared_membership_descent state family G A B f R u D d comparison triangle
    over_B over_B_law over_R over_R_law :
  declarations_formed state ->
  In family (universe_families state) ->
  let T := declaration_table (declaration_fields state) in
  ok_tm K T G A star -> ok_tm K T G B star -> ok_tm K T G f (hom A B) ->
  let carrier := declared_representation_carrier family A B f in
  let projection := declared_representation_projection family A B f in
  let pullback := pull st carrier B projection R u in
  let test := p_down st carrier B projection R u in
  ok_tm K T G R star -> ok_tm K T G u (hom R B) ->
  ok_tm K T G D star -> ok_tm K T G d (hom D R) ->
  ok_tm K T G comparison (hom D pullback) ->
  ok_tm K T G triangle (eqv (hom D R) (comp D pullback comparison R test) d) ->
  ok_tm K T G over_B (eqv star (img R B u) B) ->
  ok_tm K T G over_B_law (law R B u over_B) ->
  ok_tm K T G over_R (eqv star (img D R d) R) ->
  ok_tm K T G over_R_law (law D R d over_R) ->
  let args := declared_membership_descent_args family A B f R u D d comparison triangle
    over_B over_B_law over_R over_R_law in
  let result := subs (representation_data family A B f) in
  let i := subst_tm generic_inverse args in
  let c := subst_tm generic_comparison args in
  (ok_tm K T G i (member_type 0 result) *
   ok_tm K T G c (member_type 1 (sub_extend result i)))%type.
Proof.
  intros formed registered. cbv zeta.
  intros a b f_ok r u_ok d_ok map_ok comparison_ok triangle_ok
    cover_B cover_B_law cover_R cover_R_law.
  destruct (declared_representation_typed _ _ _ _ _ _ formed registered a b f_ok)
    as [carrier_ok projection_ok].
  apply declaration_cover_descent_at.
  apply ok_snoc; [|exact cover_R_law].
  apply ok_snoc; [|exact cover_R].
  apply ok_snoc; [|exact cover_B_law].
  apply ok_snoc; [|exact cover_B].
  apply ok_snoc; [|exact triangle_ok].
  apply ok_snoc; [|exact comparison_ok].
  apply ok_snoc; [|exact map_ok].
  apply ok_snoc; [|exact d_ok].
  apply ok_snoc; [|exact u_ok].
  apply ok_snoc; [|exact r].
  apply ok_snoc; [|exact projection_ok].
  apply ok_snoc; [|exact b].
  apply ok_snoc; [constructor|exact carrier_ok].
Qed.
Print Assumptions declared_membership_descent.
