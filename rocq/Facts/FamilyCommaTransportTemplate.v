(* Def 21 (§6–7). Reflective typing of the fixed comma-transport templates. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import RunSound UnfoldingTransport.
Import ListNotations.

Definition oriented_map_cell k v s S X u w :=
  match v with
  | Cocart => cell k (gap_at s) (maps [S] X) u w
  | Cart => cell k (gap_at s) (maps [S] X) w u
  end.

Definition transport_parameters k v s := let x := var in
  let Q := comma_sg v s (x 0) (x 2) (x 3) in
  tel_ctx [star; star; star; maps [x 0] (x 2); maps [x 1] (x 2); maps [x 1] (x 2);
    oriented_map_cell k v s (x 1) (x 2) (x 4) (x 5);
    maps [gen Q 0] (x 0); eqT (maps [gen Q 0] (x 2))
      (thenm (gen Q 0) (x 0) (x 2) (x 7) (x 3)) (gen Q 2)].

Definition transport_template k v s :=
  comma_pair (UnfoldingTransport.comma_family v s (var 8) (var 5) (var 1) (var 0))
    (var 7) (var 6) k (var 4) (var 3) (var 2).

Lemma transport_parameters_formed k v s : derivable [] (j_ctx (transport_parameters k v s)).
Proof.
  apply (run_sound [] 55 []); [apply (derive [] _ [] (r_empty [])); constructor|].
  destruct k; destruct v; destruct s; vm_compute; reflexivity.
Qed.

Lemma map_template_typed k v s :
  let T := transport_template k v s in
  derivable [] (j_tm (transport_parameters k v s) (fst_ T) (pT T)).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters k v s)); [apply transport_parameters_formed|].
  destruct k; destruct v; destruct s; vm_compute; reflexivity.
Qed.

Lemma cocart_comparison_template_typed k :
  let T := transport_template k Cocart After in
  derivable [] (j_tm (transport_parameters k Cocart After) (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters k Cocart After)); [apply transport_parameters_formed|].
  destruct k; vm_compute; reflexivity.
Qed.

Lemma cart_comparison_template_typed k :
  let T := transport_template k Cart After in
  derivable [] (j_tm (transport_parameters k Cart After) (snd_ T) (ty_at (pS T) (fst_ T))).
Proof.
  intro T. apply (run_sound [] 55 (transport_parameters k Cart After)); [apply transport_parameters_formed|].
  destruct k; vm_compute; reflexivity.
Qed.
