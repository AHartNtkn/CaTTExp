(* The displayed arrow of a map equality commutes with native output posting. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition
  RunSound SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Local Definition posted_inverse_context g :=
  [maps [v 4] (v 3); cell Eq g (maps [v 4] (v 3)) (v 1) (v 0);
    maps [v 3] (v 2); maps [v 2] (v 1); star;star;star].

Definition unary_posted_inverse_arrow_type g W X B a b h p :=
  let H := Hom (Some ([W],X)) g [] in
  let J := Hom (Some ([W],B)) g [] in
  let A := thenm W X B a p in let B' := thenm W X B b p in
  let q := term (postc (Cel (with_face H Eq a b) h) B p) in
  let z := term (postc (Cel (with_face H To a b) (arrow_of H a b h)) B p) in
  cell Eq g (cell To g (maps [W] B) A B') z (arrow_of J A B' q).

Local Definition posted_inverse_type g :=
  unary_posted_inverse_arrow_type g (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Definition unary_posted_inverse_arrow g W X B a b h p :=
  coh (posted_inverse_context g) (posted_inverse_type g) [p;h;b;a;B;X;W].

Local Lemma posted_inv_empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma posted_inverse_type_formed g :
  g <= 1 -> derivable [] (j_ty (posted_inverse_context g) (posted_inverse_type g)).
Proof.
  intro gap. apply (run_sound [] 55 [] _ posted_inv_empty).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma posted_inverse_type_coherent g :
  g <= 1 -> coherent (posted_inverse_context g) (posted_inverse_type g).
Proof.
  intro gap. apply (coherent_b_sound 55).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem unary_posted_inverse_arrow_typed Sigma Gamma g W X B a b h p :
  g <= 1 ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) ->
  derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma h (cell Eq g (maps [W] X) a b)) ->
  derivable Sigma (j_tm Gamma p (maps [X] B)) ->
  derivable Sigma (j_tm Gamma (unary_posted_inverse_arrow g W X B a b h p)
    (unary_posted_inverse_arrow_type g W X B a b h p)).
Proof.
  intros gap Wt Xt Bt atype btype ht pt.
  set (s := [p;h;b;a;B;X;W]).
  assert (shape : (posted_inverse_type g)[^s] = unary_posted_inverse_arrow_type g W X B a b h p).
  { destruct g as [|[|g]]; [reflexivity|reflexivity|lia]. }
  rewrite <- shape. unfold unary_posted_inverse_arrow. fold s.
  pose proof (derivable_registry_extension [] Sigma _ (posted_inverse_type_formed g gap)) as Ty.
  apply reflexivity_apply_coherence; [exact Ty|now apply posted_inverse_type_coherent|].
  apply substitution_iff. split.
  - exact (SubstitutionJudgment.type_context _ _ _ Ty).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.
