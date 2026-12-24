(* Read one coordinate of a pullback triangle. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Equations Core.FibData Core.Desc Core.Subst.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation T := (v 0).
Local Abbreviation Q := (v 1).
Local Abbreviation R := (v 3).
Local Abbreviation S := (v 5).
Local Definition f := mp T Q (v 2).
Local Definition u := mp R Q (v 4).
Local Definition r := mp Q S (v 6).
Local Definition a := mp T S (v 7).
Local Definition b := mp R S (v 8).
Local Definition left_coordinate := eqn T S (tm a) (tm (cmp f r)) (v 9).
Local Definition right_coordinate := eqn R S (tm (cmp u r)) (tm b) (v 10).

Definition pullback_label_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 1 5; ob 0 5; ob 3 5;
    eq_ty left_coordinate; eq_ty right_coordinate].
Local Definition P := pull st T Q (tm f) R (tm u).
Local Definition p := mp P T (p_up st T Q (tm f) R (tm u)).
Local Definition q := mp P R (p_down st T Q (tm f) R (tm u)).
Local Definition pullback_law :=
  eqn P Q (tm (cmp p f)) (tm (cmp q u)) (p_cell st T Q (tm f) R (tm u)).

Definition pullback_label_comparison :=
  pf (path cell (pre_ cell p left_coordinate)
    [turn cell (assoc cell p f r);
     post_ cell pullback_law r;
     assoc cell q u r;
     pre_ cell q right_coordinate]).

Theorem pullback_label_comparison_ok :
  ok_tm K bare_kernel pullback_label_context pullback_label_comparison
    (eqv (hom P S) (tm (cmp p a)) (tm (cmp q b))).
Proof. refine (snd (checks_sound K bare_kernel 40 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions pullback_label_comparison_ok.

Local Lemma pullback_label_up_ok :
  ok_tm K bare_kernel pullback_label_context (tm p) (hom P T).
Proof. refine (snd (checks_sound K bare_kernel 40 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem pullback_label_at G T Q R S f u r a b c d :
  ok_tm K bare_kernel G T star -> ok_tm K bare_kernel G Q star ->
  ok_tm K bare_kernel G R star -> ok_tm K bare_kernel G S star ->
  ok_tm K bare_kernel G f (hom T Q) -> ok_tm K bare_kernel G u (hom R Q) ->
  ok_tm K bare_kernel G r (hom Q S) -> ok_tm K bare_kernel G a (hom T S) ->
  ok_tm K bare_kernel G b (hom R S) ->
  ok_tm K bare_kernel G c (eqv (hom T S) a (comp T Q f S r)) ->
  ok_tm K bare_kernel G d (eqv (hom R S) (comp R Q u S r) b) ->
  let P := pull st T Q f R u in
  let p := p_up st T Q f R u in
  let q := p_down st T Q f R u in
  (ok_tm K bare_kernel G p (hom P T) *
   ok_tm K bare_kernel G (subst_tm pullback_label_comparison (subs [T; Q; f; R; u; S; r; a; b; c; d]))
     (eqv (hom P S) (comp P T p S a) (comp P R q S b)))%type.
Proof.
  intros tt tq tr ts tf tu tl ta tb tc td. cbv zeta.
  assert (typed : ok_sub K bare_kernel G (subs [T; Q; f; R; u; S; r; a; b; c; d]) pullback_label_context).
  { repeat (apply ok_snoc; [|assumption]). constructor. }
  split.
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ pullback_label_up_ok).
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ pullback_label_comparison_ok).
Qed.
Print Assumptions pullback_label_at.
