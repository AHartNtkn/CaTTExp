(* The reverse prefix comparison is the inverse transport of the forward one. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RunSound.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightReturnFields ChiRightUnrestriction
  ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation v := var.

Section Prefix.
Context (variance : sign) (side : side) (W V T E t h u u' ell : tm).
Local Definition s := thenm W V T t h.
Local Definition source q := thenm W T E s q.
Local Definition target q := thenm W V E t (thenm V T E h q).
Local Definition assoc q := assoc3 W V T E t h q.
Local Definition back q := ChiRightReturnFields.back W T E s q (target q) (assoc q).
Local Abbreviation orig := (ChiRightUnrestriction.original_prefix variance side W T E u u' ell s).
Local Abbreviation rest := (ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell).
Local Abbreviation forward := (ChiRestrictionEquation.chi_precompose_comparison variance side W V T E t h u u' ell).
Local Abbreviation actual := (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s (reflT (mapT W T) s)).

Definition inverse_right_prefix :=
  reverse_transport_readout variance side W E (source u) (source u') (target u) (target u')
    (back u) (back u') (assoc u) (assoc u') rest orig forward
    (ChiRightReturnFields.source_loop W T E s u (target u) (assoc u))
    (ChiRightReturnFields.source_loop W T E s u' (target u') (assoc u')).

Definition right_prefix_return_type :=
  eqT (moved_prefix_equality variance side W E (source u) (source u') (target u) (target u')
    (back u) (back u') orig rest) actual inverse_right_prefix.
End Prefix.

Local Definition parameters := ChiRestrictionEquation.precompose_parameters.
Definition right_prefix_return variance side W V T E t h u u' ell :=
  coh (tel_ctx (parameters variance side))
    (right_prefix_return_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [ell; u'; u; h; t; E; T; V; W].

Local Definition frame variance side := tel_ctx (parameters variance side).
Local Definition result_type variance side :=
  right_prefix_return_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition result_formation variance side := j_ty (frame variance side) (result_type variance side).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma frame_formed variance side : derivable [] (j_ctx (frame variance side)).
Proof. destruct variance, side; apply (run_sound [] 108 [] _ empty_context); vm_compute; reflexivity. Qed.

Local Lemma formed_cocart_after : derivable [] (result_formation Cocart After).
Proof. apply (run_sound [] 108 _ _ (frame_formed Cocart After)). vm_compute. reflexivity. Qed.
Local Lemma formed_cocart_before : derivable [] (result_formation Cocart Before).
Proof. apply (run_sound [] 108 _ _ (frame_formed Cocart Before)). vm_compute. reflexivity. Qed.
Local Lemma formed_cart_after : derivable [] (result_formation Cart After).
Proof. apply (run_sound [] 108 _ _ (frame_formed Cart After)). vm_compute. reflexivity. Qed.
Local Lemma formed_cart_before : derivable [] (result_formation Cart Before).
Proof. apply (run_sound [] 108 _ _ (frame_formed Cart Before)). vm_compute. reflexivity. Qed.

Local Lemma prefix_result_formed variance side : derivable [] (result_formation variance side).
Proof.
  destruct variance, side;
    [exact formed_cocart_after | exact formed_cocart_before | exact formed_cart_after | exact formed_cart_before].
Qed.
