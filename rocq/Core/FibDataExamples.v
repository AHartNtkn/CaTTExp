(* The contexts of Core/FibData.v checked in the kernel's table (Core/Kernel.v, with no
   definitions). Three last structures occur: the lax comma, and the L and Q of a lift. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData.
Import ListNotations.
Abbreviation name := (Kernel.head Empty_set).
Abbreviation n_cell := (@Kernel.rule Empty_set).
Abbreviation n_st := (@Kernel.structure Empty_set).
Abbreviation T := Kernel.bare_kernel.
Lemma ctx_checked G : checks name T 60 (extend G star) (var (len G)) star = true -> ok_ctx name T G.
Proof. intros c. apply checks_sound in c as [w _]. now inversion w. Qed.
Example comma_covered : signature (K := name) false 3 comma_sig = true. Proof. reflexivity. Qed.
Example out_covered : signature (K := name) false 3 out_sig = true. Proof. reflexivity. Qed.

Example below_covered : signature (K := name) false 7 below_sig = true. Proof. reflexivity. Qed.
Definition F := fib n_st n_cell.
Definition M := fib_map n_st n_cell.
Theorem fib_ok : ok_ctx name T F. Proof. apply ctx_checked. vm_compute. reflexivity. Qed.
Theorem fib_map_ok : ok_ctx name T M. Proof. apply ctx_checked. vm_compute. reflexivity. Qed.
(* So over every object there is the context of a fibration, and over every two fibrations and a map of the bases that of a map. *)
Theorem fib_over P X : ok_ctx name T P -> ok_tm name T P X star -> ok_ctx name T (fib_ctx n_st n_cell P X).
Proof. intros w d. exact (fst (fib_ctx_ok n_st n_cell T P X fib_ok w d)). Qed.
Theorem fib_map_over P f : ok_ctx name T P -> ok_sub name T P f (fib_pair n_st n_cell) -> ok_ctx name T (fib_map_ctx n_st n_cell P f).
Proof. intros w d. exact (fst (fib_map_ctx_ok n_st n_cell T P f fib_map_ok w d)). Qed.
(* Unfolding definitions leaves both contexts as they are. *)
Theorem fib_unfold defs : separate T defs -> map_ctx (unfold T defs) F = F /\ map_ctx (unfold T defs) M = M.
Proof. intros apart. split; apply (rooted_fixed T defs apart); vm_compute; reflexivity. Qed.
Theorem fib_ctx_unfold defs P X : separate T defs -> map_ctx (unfold T defs) (fib_ctx n_st n_cell P X) = fib_ctx n_st n_cell (map_ctx (unfold T defs) P) (map_tm (unfold T defs) X).
Proof. intros apart. unfold fib_ctx. rewrite map_instantiate. fold F. now rewrite (proj1 (fib_unfold defs apart)). Qed.
Theorem fib_map_ctx_unfold defs P f : separate T defs -> map_ctx (unfold T defs) (fib_map_ctx n_st n_cell P f) = fib_map_ctx n_st n_cell (map_ctx (unfold T defs) P) (map_sub (unfold T defs) f).
Proof. intros apart. unfold fib_map_ctx. rewrite map_instantiate. fold M. now rewrite (proj2 (fib_unfold defs apart)). Qed.

(* Refused: ℓ the other way round, α → pr, in the type of c; and an inverse of P with
   c left out, that is, with o in its place *)
Definition with_l (B : Ty name) : Ctx name := extend (extend (Brep.take 5 F) B) (match lookup F 6 with Some A => A | None => star end).
Definition l_ty : Ty name := match lookup F 5 with Some A => A | None => star end.
Example forth_accepted : checks name T 60 (extend (with_l l_ty) star) (var 7) star = true. Proof. vm_compute. reflexivity. Qed.
Example back_refused : checks name T 60 (extend (with_l (match l_ty with arr B a b => arr B b a | _ => star end)) star) (var 7) star = false. Proof. vm_compute. reflexivity. Qed.
Definition wrong_c : Ctx name := let X := var 0 in let E := var 1 in let p := var 2 in let al := var 3 in
  extend (Brep.take 8 F) (lift_inv2 n_st n_cell E X p (comma n_st E X p) (pr n_st E X p) (cod n_st E X p) (uni n_st E X p) al (var 4) (var 5) (var 4) (var 7)).
Example wrong_c_refused : checks name T 60 (extend wrong_c star) (var 9) star = false. Proof. vm_compute. reflexivity. Qed.
Print Assumptions fib_over.
Print Assumptions fib_map_over.
Print Assumptions fib_map_ctx_unfold.
