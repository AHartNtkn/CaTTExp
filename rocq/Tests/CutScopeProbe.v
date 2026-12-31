(* First parts of morphism signatures carry only the data their telescope checks. *)
From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Kernel Require Import Scope.
From Stdlib Require Import Lia.

Local Definition prefix_ambient :=
  eqT (maps [v 8] (v 8)) (v 0) (v 0) :: maps [v 7] (v 7) :: FC Cocart After.
Local Definition prefix_family := itself (v 10) (fam Cocart After 2).
Local Definition prefix_term_with (left : tm) :=
  let P := Sg Last [star_cell_first prefix_family prefix_family None [(left, v 1)]] in
  conb (eMor P [v 0]) (maps [v 11] (v 11)) (id_ob (v 9)).
Local Definition prefix_term := prefix_term_with (v 1).
Local Definition value_entries := fld [el Cocart After; carrier] (maps [v 8] (v 8)).
Local Definition prefix_value := itself (v 9) (fam Cocart After 1).
Local Definition first_value := over_value_first prefix_value (Some 2).

Definition accepted_prefixes (_ : unit) :=
  [T prefix_ambient prefix_term;
   J (j_side (s_any (Sg First (first_value :: value_entries))));
   J (j_side (s_any (Sg First (carrier :: valued value_entries prefix_value))));
   signature_ok (Sg First (valued value_entries prefix_value));
   J (j_side (s_any (Sg First (match eq_points Cocart After with
     | e :: es => first_part e :: es | [] => [] end))))].

Definition refused_prefixes (_ : unit) :=
  [T prefix_ambient (prefix_term_with (v 11));
   J (j_side (s_any (Sg First (carrier :: first_value :: value_entries))));
   signature_ok (Sg First (first_value :: value_entries))].

Example first_star_part_forgets_proof_faces :
  first_part (star_cell Eq prefix_family prefix_family None [(v 1, v 11); (v 1, v 11)]) =
  star_cell_first prefix_family prefix_family None [(v 1, v 1)].
Proof. reflexivity. Qed.

Example first_star_morphism_is_scoped :
  scoped_tm (length prefix_ambient) prefix_term.
Proof. vm_compute. repeat split; lia. Qed.

Example first_star_morphism_preserves_finite_identity :
  prefix_term [! ids (length prefix_ambient)] = prefix_term.
Proof. vm_compute. reflexivity. Qed.

Example first_star_morphism_accepted :
  run [] 400 [] (j_ctx prefix_ambient) = fine /\
  match rule_tm [] prefix_ambient prefix_term with
  | Some (_, A) => run [] 400 prefix_ambient (j_tm prefix_ambient prefix_term A) = fine
  | None => False
  end.
Proof. vm_compute. now split. Qed.

Example first_star_morphism_rejects_unscoped_total_face :
  let t := prefix_term_with (v 11) in
  match rule_tm [] prefix_ambient t with
  | Some (_, A) => run [] 400 prefix_ambient (j_tm prefix_ambient t A) <> fine
  | None => True
  end.
Proof. vm_compute. first [discriminate | exact I]. Qed.
