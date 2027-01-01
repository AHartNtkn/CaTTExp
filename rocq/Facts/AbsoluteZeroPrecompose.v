(* Test a comparison compatible with native iterated precomposition. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AbsoluteZeroAssociativity CompleteSubstitution CoherenceSound Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Definition native_arr g P X a b z :=
  Cel (Hom (Some ([P],X)) g [(To,a,b)]) z.
Definition wh_cmp g W P X h a b z z' :=
  let l := pre W h (native_arr g P X a b z) in
  let r := pre W h (native_arr g P X a b z') in
  eqT (ty_of (hom_of l)) (term l) (term r).
Local Definition args g :=
  [star;star;star;star;maps [v 0] (v 1);maps [v 1] (v 2);maps [v 2] (v 3);maps [v 2] (v 3);
    cell To g (maps [v 2] (v 3)) (v 6) (v 7);
    cell To g (maps [v 2] (v 3)) (v 6) (v 7);
    wh_cmp g (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 8) (v 9)].
Local Definition out g :=
  wh_cmp g (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6) (v 7) (v 8) (v 9).
Definition precompose_comparison g W U P X s d a b z t q :=
  let h := thenm W U P s d in
  let zU := pre U d (native_arr g P X a b z) in
  let tU := pre U d (native_arr g P X a b t) in
  let zW := pre W s zU in let tW := pre W s tU in
  let zH := pre W h (native_arr g P X a b z) in
  let tH := pre W h (native_arr g P X a b t) in
  let l := thenm W U X s (thenm U P X d a) in
  let r := thenm W U X s (thenm U P X d b) in
  let L := thenm W P X h a in let R := thenm W P X h b in
  let pa := reverse_map_equality W X l L (assoc W U P X s d a) in
  let pb := reverse_map_equality W X r R (assoc W U P X s d b) in
  let move := move_unary_arrow g W X l r L R pa pb in
  let qq := pre W s (Cel (view (eqT (ty_of (hom_of zU)) (term zU) (term tU))) q) in
  glue (hom_of zH) [term zH; move (term zW); move (term tW); term tH]
    [(1,0,unary_pre_association g W U P X s d a b z);
     (1,2,move_comparison g W X l r L R pa pb (term zW) (term tW) (term qq));
     (2,3,unary_pre_association g W U P X s d a b t)] 0 3.

Local Definition template g :=
  precompose_comparison g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Definition template_judgment g :=
  j_tm (tel_ctx (args g)) (template g) ((out g)[^ map var (rev (seq 0 11))]).

Local Lemma precompose_comparison_before : derivable [] (template_judgment 0).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 50 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma precompose_comparison_after : derivable [] (template_judgment 1).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 50 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma precompose_comparison_template g :
  (g = 0 \/ g = 1) -> derivable [] (template_judgment g).
Proof.
  intros [-> | ->]; [apply precompose_comparison_before | apply precompose_comparison_after].
Qed.

Definition unary_precompose_comparison g W U P X s d a b z t q :=
  sub (at_ [q;t;z;b;a;d;s;X;P;U;W]) (template g).

Theorem unary_precompose_comparison_typed Sigma Gamma g W U P X s d a b z t q :
  definitions_ok Sigma -> (g = 0 \/ g = 1) ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma U star) ->
  derivable Sigma (j_tm Gamma P star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma s (maps [W] U)) -> derivable Sigma (j_tm Gamma d (maps [U] P)) ->
  derivable Sigma (j_tm Gamma a (maps [P] X)) -> derivable Sigma (j_tm Gamma b (maps [P] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g P X a b)) ->
  derivable Sigma (j_tm Gamma t (unary_arrow g P X a b)) ->
  derivable Sigma (j_tm Gamma q (wh_cmp g U P X d a b z t)) ->
  derivable Sigma (j_tm Gamma (unary_precompose_comparison g W U P X s d a b z t q)
    (wh_cmp g W P X (thenm W U P s d) a b z t)).
Proof.
  intros checked gap Wt Ut Pt Xt st dt atype bt zt tt qt.
  pose proof (derivable_registry_extension [] Sigma _ (precompose_comparison_template g gap)) as templ.
  unfold template_judgment in templ.
  assert (typed_args : derivable Sigma (j_sub Gamma [q;t;z;b;a;d;s;X;P;U;W] (tel_ctx (args g)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ templ)|].
    destruct gap as [-> | ->];
      repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ typed_args templ) as image.
  destruct gap as [-> | ->]; exact image.
Qed.
