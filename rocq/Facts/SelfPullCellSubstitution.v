(* Substitution in the two comparisons of the pullback cell. *)
From CaTTExp.Kernel Require Import SelfPull.
From CaTTExp.Facts Require Import ConeSubstitution PasteSubstitution SelfPullDataSubstitution
  SourceSubstitution.

Local Opaque part_at nat_paste self_a self_e self_x self_m pull_sg glue
  thenm id_ob swap_one Hm mH eqm wh three assoc3 L_comp Psi Fw push whisk2
  w1 w2 strip around around_eq cong Lc unit_r wk sub sub_ty sub_hom.

Local Ltac substitution_rule f t projection lift carried drop :=
  lazymatch t with
  | carried_ (part_at _ ?s ?j) ?args =>
      constr:(carried s j args eq_refl ltac:(repeat constructor))
  | drop_ (part_at _ ?s ?j) ?args =>
      constr:(drop s j args eq_refl ltac:(repeat constructor))
  | nat_paste ?E ?X ?p ?s ?e =>
      constr:(nat_paste_substitution f E X p s e eq_refl)
  | cong ?H ?F ?flip ?T ?u ?y ?c => constr:(subst_cong f H F flip T u y c)
  | three ?H ?x0 ?x1 ?x2 ?x3 ?l1 ?i ?l2 => constr:(subst_three f H x0 x1 x2 x3 l1 i l2)
  | Fw ?W ?E ?Z ?u ?x ?y ?c ?z ?s ?z' ?s' => constr:(subst_Fw f W E Z u x y c z s z' s')
  | around_eq ?W ?E ?X ?u ?p ?q ?i => constr:(subst_around_eq f W E X u p q i)
  | around ?W ?E ?X ?u ?p ?q ?y => constr:(subst_around f W E X u p q y)
  | L_comp ?W ?E ?U ?Y ?Z ?u ?m ?t ?o ?g ?c' ?h' ?d' ?a ?y ?c ?d =>
      constr:(subst_L_comp f W E U Y Z u m t o g c' h' d' a y c d)
  | push ?W ?E ?Z ?u ?x0 ?g1 ?l1 ?g2 ?i0 ?x3 ?l2 ?z0 ?s0 ?z3 ?s3 ?a1 ?w1' ?a2 ?w2' =>
      constr:(subst_push f W E Z u x0 g1 l1 g2 i0 x3 l2 z0 s0 z3 s3 a1 w1' a2 w2')
  | whisk2 ?W ?E ?U ?Z ?u ?m ?g ?g' ?z => constr:(subst_whisk2 f W E U Z u m g g' z)
  | self_a ?E ?X ?p => constr:(self_a_substitution f E X p)
  | Psi ?W ?E ?Z ?u ?x ?g ?l ?z ?s ?a ?w => constr:(subst_Psi f W E Z u x g l z s a w)
  | Lc ?W ?U ?Y ?Z ?k ?t ?o ?c ?a ?h ?d => constr:(subst_Lc f W U Y Z k t o c a h d)
  | assoc3 ?W ?E ?U ?Z ?u ?m ?g => constr:(subst_assoc3 f W E U Z u m g)
  | w1 ?W ?E ?X ?u ?p => constr:(subst_w1 f W E X u p)
  | w2 ?W ?E ?X ?u ?p ?q ?y => constr:(subst_w2 f W E X u p q y)
  | strip ?W ?X ?g ?q ?i => constr:(subst_strip f W X g q i)
  | wh ?W ?E ?Z ?u ?g ?q ?z => constr:(subst_wh f W E Z u g q z)
  | self_x ?E ?X ?p => constr:(self_x_substitution f E X p)
  | self_e ?E ?X ?p => constr:(self_e_substitution f E X p)
  | unit_r ?W ?X ?p => constr:(SelfPullDataSubstitution.subst_unit_r f W X p)
  | thenm ?W ?E ?Z ?u ?g => constr:(PasteSubstitution.subst_thenm f W E Z u g)
  | lft _ ?s ?j => constr:(lift s j)
  | self_m ?E ?X ?p => constr:(self_m_substitution f E X p)
  | gen _ ?j => constr:(projection j)
  | id_ob ?X => constr:(PasteSubstitution.subst_identity f X)
  | swap_one ?E ?X ?p => constr:(subst_swap_one f E X p)
  end.

(* Compare head symbols directly and transport their arguments individually. *)
Local Ltac compare_substitution lhs rhs projection lift carried drop :=
  let continue rule :=
    lazymatch type of rule with
    | @eq ?A ?start ?mid =>
        let proof := compare_substitution mid rhs projection lift carried drop in
        uconstr:(@eq_trans A start mid rhs rule proof)
    end in
  lazymatch lhs with
  | rhs => uconstr:(eq_refl lhs)
  | sub (up_sub ?k ?f) (wk ?k ?x) =>
      continue constr:(sub_wk_ambient k f x)
  | sub (up_sub 1 ?f) (var 0) =>
      lazymatch rhs with
      | var 0 => uconstr:(eq_refl (var 0))
      end
  | sub ?f ?x =>
      let rule := substitution_rule f x projection lift carried drop in continue rule
  | sub_hom ?f (Hm ?W ?X ?p ?q) => continue constr:(subst_hm f W X p q)
  | sub_hom ?f (mH ?W ?X) => continue constr:(subst_mH f W X)
  | sub_ty ?f (eqm ?W ?X ?p ?q) => continue constr:(subst_eqm f W X p q)
  | sub_args ?f (?x :: ?xs) =>
      let lhs := eval cbn [sub_args map] in (sub_args f (x :: xs)) in
      compare_substitution lhs rhs projection lift carried drop
  | sub_args ?f [] =>
      lazymatch rhs with
      | [] => uconstr:(eq_refl [])
      end
  | ?g ?x =>
      lazymatch rhs with
      | ?h ?y =>
          let result_type := type of lhs in
          lazymatch h with
          | g =>
              let argument := compare_substitution x y projection lift carried drop in
              let argument_type := type of x in
              uconstr:(@f_equal argument_type result_type g x y argument)
          | _ =>
              let prefix := compare_substitution g h projection lift carried drop in
              let function_type := type of g in
              lazymatch y with
              | x =>
                  uconstr:(@f_equal function_type result_type (fun fn => fn x) g h prefix)
              | _ =>
                  let argument := compare_substitution x y projection lift carried drop in
                  let argument_type := type of x in
                  uconstr:(@f_equal2 function_type argument_type result_type
                    (fun fn term => fn term) g h x y prefix argument)
              end
          end
      end
  end.

Local Ltac compare_outer_cell projection lift carried drop :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
      let p := compare_substitution lhs rhs projection lift carried drop in exact p
  end.

Local Ltac split_cell_arguments :=
  repeat lazymatch goal with
  | |- (_ :: _) = (_ :: _) => apply (f_equal2 (@cons _))
  | |- ?x = ?x => reflexivity
  end.

Lemma self_i_substitution f E X p :
  sub f (self_i E X p) = self_i (sub f E) (sub f X) (sub f p).
Proof.
  unfold self_i. cbn beta iota zeta.
  set (P := pull_sg E X X p (id_ob X)).
  set (P' := pull_sg (sub f E) (sub f X) (sub f X) (sub f p) (id_ob (sub f X))).
  assert (projection : forall j, sub f (gen P j) = gen P' j).
  { intros j. unfold P, P'. now rewrite subst_pull_part, PasteSubstitution.subst_identity. }
  assert (lift : forall s j, sub f (lft P s j) = lft P' (sub_args f s) j).
  { unfold P, P'. apply subst_self_lift. }
  assert (carried : forall s j args, length s = 4 -> 0 < j < 4 ->
    sub f (carried_ (part_at P s j) args) = carried_ (part_at P' (sub_args f s) j) (sub_args f args)).
  { unfold P, P'. apply subst_self_carried. }
  assert (drop : forall s j args, length s = 4 -> 0 < j < 4 ->
    sub f (drop_ (part_at P s j) args) = drop_ (part_at P' (sub_args f s) j) (sub_args f args)).
  { unfold P, P'. apply subst_self_drop. }
  clearbody P P'.
  rewrite subst_glue, subst_hm.
  cbn [sub_args map].
  apply (f_equal3 (fun H xs cs => glue H xs cs 0 7)).
  - compare_outer_cell projection lift carried drop.
  - split_cell_arguments.
    1-2: compare_outer_cell projection lift carried drop.
    1-2: compare_outer_cell projection lift carried drop.
    1-2: compare_outer_cell projection lift carried drop.
    1-2: compare_outer_cell projection lift carried drop.
  - split_cell_arguments.
    1-2: compare_outer_cell projection lift carried drop.
    1: compare_outer_cell projection lift carried drop.
    1: compare_outer_cell projection lift carried drop.
    1-2: compare_outer_cell projection lift carried drop.
    all: compare_outer_cell projection lift carried drop.
Qed.
