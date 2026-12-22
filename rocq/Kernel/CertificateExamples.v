(* Examples for Kernel/Certificates.v: a 1-cell that is invertible by
   inv-intro evidence and by nothing else, and the (DES) inverse that this
   evidence makes available. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks DesArity DesHeads
  Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Names Kernel.Certificates.
Import ListNotations.

Local Abbreviation K := kernel_name.

(* (a b : ⋆) (x : a → b) (y : b → a) (l : y ; x ⇒ 1_b)^inv (r : x ; y ⇒ 1_a)^inv *)
Definition gamma : Ctx K :=
  extend (extend (extend (extend (extend (extend empty star) star)
    (arr star (var 0) (var 1))) (arr star (var 1) (var 0)))
    (left_type star (var 0) (var 1) (var 3) (var 2)))
    (right_type star (var 0) (var 1) (var 2) (var 3)).
Definition gamma_marks : marks := [(4, inv); (5, inv)].
Definition here := kernel_world gamma_marks gamma.

(* x is invertible: y is its left and right inverse, by l and r. The row
   displays the type of x (spec §1.1, displayed boundaries), which fixes the
   types of y, l and r. *)
Definition x_type : Ty K := arr star (var 0) (var 1).
Definition intro_row : row K :=
  {| subject := var 2; claim := inv; witness := g_intro x_type (var 3) (var 3) (var 4) (var 5); fuel := 1 |}.
Definition certified := cert_kit kernel_names primitive_kit [intro_row].
Definition plain_kit := cert_kit kernel_names primitive_kit [].

Example context_checks : check_ctx kernel_names plain_kit (premises_ok kernel_names plain_kit false 1) here gamma = true.
Proof. vm_compute. reflexivity. Qed.

Example row_accepted : check_row kernel_names plain_kit here gamma intro_row = true.
Proof. vm_compute. reflexivity. Qed.

Example invertible_by_evidence : jinv (kernel_judge kernel_names certified here gamma (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.

Example not_invertible_without : jinv (kernel_judge kernel_names plain_kit here gamma (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.

(* The (DES) left inverse of x needs x inv: it is accepted with the certificate only. *)
Definition inverse_of_x : Tm K :=
  apply_des primitive (Build_des_name left_inverse 0)
    (sub_extend (sub_extend (sub_extend sub_empty (var 0)) (var 1)) (var 2)).

Example inverse_with_certificate :
  infer_kernel kernel_names certified 1 here gamma inverse_of_x = Some (arr star (var 1) (var 0)).
Proof. vm_compute. reflexivity. Qed.

Example inverse_without_certificate :
  infer_kernel kernel_names plain_kit 1 here gamma inverse_of_x = None.
Proof. vm_compute. reflexivity. Qed.

(* Negative control: a row whose cancellation cell has the wrong type is rejected. *)
Definition bad_row : row K :=
  {| subject := var 2; claim := inv; witness := g_intro x_type (var 3) (var 3) (var 5) (var 4); fuel := 1 |}.
Example bad_row_rejected : check_row kernel_names plain_kit here gamma bad_row = false.
Proof. vm_compute. reflexivity. Qed.

(* Negative control: without the marks on l and r, the row is rejected. *)
Example intro_needs_inv :
  check_row kernel_names plain_kit (kernel_world [] gamma) gamma intro_row = false.
Proof. vm_compute. reflexivity. Qed.

(* Negative control: a displayed type that is not the type of x. *)
Example wrong_type_rejected :
  check_row kernel_names plain_kit here gamma {| subject := var 2; claim := inv;
    witness := g_intro (arr star (var 1) (var 0)) (var 3) (var 3) (var 4) (var 5); fuel := 1 |} = false.
Proof. vm_compute. reflexivity. Qed.

(* Negative control: the right claim for the wrong mark. *)
Example wrong_mark_rejected :
  check_row kernel_names plain_kit here gamma {| subject := var 2; claim := ps_mark;
    witness := g_intro x_type (var 3) (var 3) (var 4) (var 5); fuel := 1 |} = false.
Proof. vm_compute. reflexivity. Qed.

(* ps by conjugation: (a b : ⋆) (f g : a → b)^{g ps} (θ : f ⇒ g)^inv. f is ps by θ and g. *)
Definition delta : Ctx K :=
  extend (extend (extend (extend (extend empty star) star)
    (arr star (var 0) (var 1))) (arr star (var 0) (var 1))) (arr (arr star (var 0) (var 1)) (var 2) (var 3)).
Definition delta_marks : marks := [(3, ps_mark); (4, inv)].
Definition there := kernel_world delta_marks delta.
(* The displayed type of f and g in delta. *)
Definition f_type : Ty K := arr star (var 0) (var 1).
Definition conj_row : row K := {| subject := var 2; claim := ps_mark; witness := g_conj f_type true (var 4) (var 3); fuel := 1 |}.

Example conj_accepted : check_row kernel_names plain_kit there delta conj_row = true.
Proof. vm_compute. reflexivity. Qed.
Example pseudo_by_evidence :
  jps (kernel_judge kernel_names (cert_kit kernel_names primitive_kit [conj_row]) there delta (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example not_pseudo_without : jps (kernel_judge kernel_names plain_kit there delta (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.
(* Negative control: θ is not inv without its mark. *)
Example conj_needs_inv :
  check_row kernel_names plain_kit (kernel_world [(3, ps_mark)] delta) delta conj_row = false.
Proof. vm_compute. reflexivity. Qed.

(* Negative control: θ displayed in the wrong direction. *)
Example conj_wrong_direction :
  check_row kernel_names plain_kit there delta
    {| subject := var 2; claim := ps_mark; witness := g_conj f_type false (var 4) (var 3); fuel := 1 |} = false.
Proof. vm_compute. reflexivity. Qed.

(* Negative control: a displayed type of f and g that is not theirs. *)
Example conj_wrong_type :
  check_row kernel_names plain_kit there delta
    {| subject := var 2; claim := ps_mark; witness := g_conj (arr star (var 1) (var 0)) true (var 4) (var 3); fuel := 1 |} = false.
Proof. vm_compute. reflexivity. Qed.

(* ps by inv(e) (spec §3.7, (INV⇒PS) at evidence): a 2-cell that is inv by a
   certificate is ps, with no row of its own, because the kernel applies
   (INV⇒PS) to the joined verdict, evidence included.
   (a b : ⋆) (f g : a → b) (x : f ⇒ g) (y : g ⇒ f) (l : y ; x ⇒ 1)^inv (r : x ; y ⇒ 1)^inv *)
Definition cell_type : Ty K := arr (arr star (var 0) (var 1)) (var 2) (var 3).
Definition sigma : Ctx K :=
  extend (extend (extend (extend (extend (extend (extend (extend empty star) star)
    (arr star (var 0) (var 1))) (arr star (var 0) (var 1)))
    cell_type) (arr (arr star (var 0) (var 1)) (var 3) (var 2)))
    (left_type (arr star (var 0) (var 1)) (var 2) (var 3) (var 5) (var 4)))
    (right_type (arr star (var 0) (var 1)) (var 2) (var 3) (var 4) (var 5)).
Definition sigma_world := kernel_world [(6, inv); (7, inv)] sigma.
Definition cell_row : row K :=
  {| subject := var 4; claim := inv; witness := g_intro cell_type (var 5) (var 5) (var 6) (var 7); fuel := 1 |}.

Example sigma_checks : check_ctx kernel_names plain_kit (premises_ok kernel_names plain_kit false 1) sigma_world sigma = true.
Proof. vm_compute. reflexivity. Qed.
Example cell_row_accepted : check_row kernel_names plain_kit sigma_world sigma cell_row = true.
Proof. vm_compute. reflexivity. Qed.
Example ps_by_inv_evidence :
  jps (kernel_judge kernel_names (cert_kit kernel_names primitive_kit [cell_row]) sigma_world sigma (var 4)) = true.
Proof. vm_compute. reflexivity. Qed.
Example not_ps_without : jps (kernel_judge kernel_names plain_kit sigma_world sigma (var 4)) = false.
Proof. vm_compute. reflexivity. Qed.
(* hd(x) = 0 in gamma: inv by evidence, and not ps. *)
Example no_ps_at_hd0 : jps (kernel_judge kernel_names certified here gamma (var 2)) = false.
Proof. vm_compute. reflexivity. Qed.
