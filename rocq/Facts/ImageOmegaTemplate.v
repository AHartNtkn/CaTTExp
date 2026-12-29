(* A variable template for the comparison in the full image. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Equality Presupposition RunSound SubstitutionJudgment.
Import ListNotations.

(* Abstract the outer parameters of the displayed glue term. Its two source
   signatures are supplied as arguments, so reflection checks only the cell template. *)
Definition omega_body (W H X L h a b p d g r od k : tm) : tm :=
  let v := var in
  let ha := thenm W H X h a in let hb := thenm W H X h b in let ap := thenm H X L a p in let bp := thenm H X L b p in
  let out k := reassoc move_out (wk k W) (wk k H) (wk k X) (wk k L) (wk k h) (wk k a) (wk k b) (wk k p) in
  let hap := thenm W H L h ap in let hbp := thenm W H L h bp in
  let rp := postc (Hc W X ha hb r) L p in
  let y1 := out 0 (pre W h (postc (Hc H X a b d) L p)) in let y2 := out 0 (pre W h (Hc H L ap bp g)) in
  let y3 := out 0 (reassoc move_in W H X L h a b p rp) in let O := hom_of y1 in
  let first := gencoh [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 1] (v 2); maps [v 2] (v 3); cell To 1 (maps [v 1] (v 2)) (v 5) (v 6)]
      (let c := Hc (v 1) (v 2) (v 5) (v 6) (v 8) in
       eqc (postc (pre (v 0) (v 4) c) (v 3) (v 7)) (reassoc move_out (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (pre (v 0) (v 4) (postc c (v 3) (v 7)))))
      [W; H; X; L; h; a; b; p; d] in
  let second := con (ePt true 1 (cell To 1 (maps [H] L) ap bp) (term (postc (Hc H X a b d) L p)))
      (eq_ (view (wk_ty 2 (ty_of O))) (wk 2 (term y1)) (term (out 2 (pre (wk 2 W) (wk 2 h) (Hc (wk 2 H) (wk 2 L) (wk 2 ap) (wk 2 bp) (v 1)))))) (refl O (term y1)) [od; g] in
  let third := con (ePt true 1 (cell To 1 (maps [W] L) hap hbp) (term (pre W h (Hc H L ap bp g))))
      (eq_ (view (wk_ty 2 (ty_of O))) (wk 2 (term y2)) (term (out 2 (Hc (wk 2 W) (wk 2 L) (wk 2 hap) (wk 2 hbp) (v 1))))) (refl O (term y2)) [k; term (reassoc move_in W H X L h a b p rp)] in
  let fourth := gencoh [star; star; maps [v 0] (v 1); maps [v 0] (v 1); eqT (maps [v 0] (v 1)) (v 2) (v 3); maps [v 0] (v 1); maps [v 0] (v 1); eqT (maps [v 0] (v 1)) (v 5) (v 6);
       cell To 1 (maps [v 0] (v 1)) (v 3) (v 6)]
      (let z := Hc (v 0) (v 1) (v 3) (v 6) (v 8) in let mv m := m (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) in eqc (mv move_out (mv move_in z)) z)
      [W; L; hap; comp3 W H X L h a p; assoc W H X L h a p; hbp; comp3 W H X L h b p; assoc W H X L h b p; term rp] in
  glue O [term (postc (pre W h (Hc H X a b d)) L p); term y1; term y2; term y3; term rp] [(0, 1, first); (1, 2, second); (2, 3, third); (3, 4, fourth)] 0 4.

Definition omega_leg_left W H X L h a b p d :=
  postc (pre W h (Hc H X a b d)) L p.

Definition omega_leg_right W H X L h a b p r :=
  postc (Hc W X (thenm W H X h a) (thenm W H X h b) r) L p.

Definition omega_data_over H X L a b p d g :=
  eqc (postc (Hc H X a b d) L p)
    (Hc H L (thenm H X L a p) (thenm H X L b p) g).

Definition omega_data_comparison W H X L h a b p g r :=
  eqc (pre W h (Hc H L (thenm H X L a p) (thenm H X L b p) g))
    (reassoc move_in W H X L h a b p (omega_leg_right W H X L h a b p r)).

Definition omega_data_context : list ty :=
  let v := var in
  tel_ctx [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 1] (v 2);
    maps [v 2] (v 3); cell To 1 (maps [v 1] (v 2)) (v 5) (v 6);
    cell To 1 (maps [v 1] (v 3)) (thenm (v 1) (v 2) (v 3) (v 5) (v 7)) (thenm (v 1) (v 2) (v 3) (v 6) (v 7));
    cell To 1 (maps [v 0] (v 2)) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (thenm (v 0) (v 1) (v 2) (v 4) (v 6));
    omega_data_over (v 1) (v 2) (v 3) (v 5) (v 6) (v 7) (v 8) (v 9);
    omega_data_comparison (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 9) (v 10)].

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Lemma omega_data_context_formed : derivable [] (j_ctx omega_data_context).
Proof. apply (run_sound [] 40 [] _ empty_context). vm_compute. reflexivity. Qed.

Local Ltac omega_template_argument :=
  apply arguments_ext_iff; split;
    [|abstract (apply (run_sound [] 40 omega_data_context _ omega_data_context_formed); vm_compute; reflexivity)].

Lemma omega_data_typed :
  let v := var in
  derivable [] (j_tm omega_data_context
    (omega_body (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (eqc (omega_leg_left (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4))
      (omega_leg_right (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 2)))).
Proof.
  cbn zeta. unfold omega_body at 1. cbn zeta. unfold glue at 1. cbn zeta. unfold gencoh at 1.
  lazymatch goal with
  | |- derivable [] (j_tm _ (coh _ ?A ?s) ?T) => assert (result : A[^ s] = T)
  end.
  { abstract (apply eqty_eq; vm_compute; reflexivity). }
  rewrite <- result. eapply derive; [apply r_tm; reflexivity|].
  lazymatch goal with
  | |- Forall _ (j_ty ?D ?A :: _) => assert (formed : derivable [] (j_ty D A))
  end.
  { abstract (apply (run_sound [] 30 [] _ empty_context); vm_compute; reflexivity). }
  constructor; [exact formed|]. constructor.
  - abstract (apply (run_sound [] 10 [] _ empty_context); vm_compute; reflexivity).
  - constructor; [|constructor].
    apply substitution_iff. split; [exact (type_context [] _ _ formed)|].
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    omega_template_argument.
    apply arguments_empty_iff. exact omega_data_context_formed.
Qed.
