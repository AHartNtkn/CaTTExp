(* Specializing the universal directed comparison at a concrete cone. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelSyntax AbsoluteZeroConeDirected
  AbsoluteZeroMoveReflection CompleteSubstitution Presupposition RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Definition absolute_zero_specialize_top (side : side) W X x y z t q :=
  let g := gap_at side in
  let P := parallel_sg g 2 X in let U := gen P 0 in let σ := [t;z;y;x;W] in
  let a := gen P 1 in let b := gen P 2 in let Z := gen P 3 in let T := gen P 4 in
  let h := lft P σ 0 in let ha := lft P σ 1 in let hb := lft P σ 2 in
  let pleft := directed_map_beta g W U X x y a b h ha hb true in
  let pright := directed_map_beta g W U X x y a b h ha hb false in
  let left := zero_cone_directed_beta side W X x y z t true in
  let right := zero_cone_directed_beta side W X x y z t false in
  unary_read_moved_cone_comparison g W U X h a b Z T x y z t pleft pright left right q.

Local Definition specialize_context g :=
  zero_cone_context g ++ [absolute_parallel_cmp g 2 (v 1) 1].

Local Definition specialize_judgment side :=
  let g := gap_at side in
  j_tm (tel_ctx (specialize_context g))
    (absolute_zero_specialize_top side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (unary_arrow_eq g (v 6) (v 5) (v 4) (v 3) (v 2) (v 1)).

Local Lemma cone_context_before :
  derivable [] (j_ctx (tel_ctx (specialize_context 0))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 35 [] _ empty); vm_compute; reflexivity.
Qed.

Local Lemma specialize_top_before : derivable [] (specialize_judgment Before).
Proof.
  apply (run_sound [] 95 _ _ cone_context_before); vm_compute; reflexivity.
Qed.

Local Lemma cone_context_after :
  derivable [] (j_ctx (tel_ctx (specialize_context 1))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 35 [] _ empty); vm_compute; reflexivity.
Qed.

Local Lemma specialize_top_after : derivable [] (specialize_judgment After).
Proof.
  apply (run_sound [] 95 _ _ cone_context_after); vm_compute; reflexivity.
Qed.

Definition absolute_zero_top_on_cone side W X a b z t q :=
  sub (at_ [q;t;z;b;a;X;W])
    (absolute_zero_specialize_top side (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).

Theorem absolute_zero_top_on_cone_typed Sigma Gamma side W X a b z t q :
  definitions_ok Sigma -> derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  let g := gap_at side in
  derivable Sigma (j_tm Gamma z (unary_arrow g W X a b)) ->
  derivable Sigma (j_tm Gamma t (unary_arrow g W X a b)) ->
  derivable Sigma (j_tm Gamma q (absolute_parallel_cmp g 2 X 1)) ->
  derivable Sigma (j_tm Gamma (absolute_zero_top_on_cone side W X a b z t q)
    (unary_arrow_eq g W X a b z t)).
Proof.
  intros checked Wt Xt atype bt g zt tt qt.
  assert (base : derivable [] (specialize_judgment side)) by
    (destruct side; [apply specialize_top_after|apply specialize_top_before]).
  pose proof (derivable_registry_extension [] Sigma _ base) as templ.
  unfold specialize_judgment in templ.
  fold g in templ.
  assert (args : derivable Sigma (j_sub Gamma [q;t;z;b;a;X;W] (tel_ctx (specialize_context g)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ templ)|].
    apply arguments_ext_iff. split.
    - destruct side; repeat (apply arguments_ext_iff; split; [|assumption]);
        apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
    - destruct side; exact qt. }
  pose proof (substitute_complete_term Sigma checked _ _ _ _ _ args templ) as image.
  destruct side; exact image.
Qed.
