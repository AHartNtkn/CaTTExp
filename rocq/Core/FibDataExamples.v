(* The contexts of Core/FibData.v checked, in a table with the coherence rule
   for ≡ and the rows of the first-or-last rule at one signature, the lax
   comma. Core/Structures.v does not have those rows yet, because entry 6 of
   the signature is a cell. [comma_rows] is written by the same functions as
   st_rows (gen_sub, mcell), and is a stand-in: once Structures.v accepts the
   signature, its rows replace it. It has no lift cell at entry 6. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData.
Import ListNotations.
Inductive name := n_cell (c : coh_name) | n_st (b : st_name).
Definition name_eqb a b := match a, b with n_cell c, n_cell d => coh_name_eqb c d | n_st p, n_st q => st_eqb p q | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal; [now apply coh_name_eqb_sound|now apply st_eqb_sound]. Qed.
Definition Sg := comma_sig (K := name).
Definition comma_rows (b : st_name) (ix : Data name) : option (row name) :=
  let U := at_head n_st s_form false 3 3 Sg (ids 3) in
  let ok A Ar := Some {| premises := [is_ctx Sg]; arity := Ar; result := A |} in
  if negb (s_first b) && (Nat.eqb (s_q b) 3 && eqb_data name name_eqb ix (sig_ix Sg)) then
    match s_kind b, s_i b with
    | s_form, 3 => ok star (Brep.take 3 Sg)
    | s_gen, S (S (S (S _))) => match lookup Sg (s_i b) with Some A => ok (subst_ty A (gen_sub n_st false 3 Sg)) (Brep.take 3 Sg) | None => None end
    | s_lift, 3 => ok (arr star (var 3) U) Sg
    | s_lift_cell, 4 | s_lift_cell, 5 => match lookup Sg (s_i b) with
        | Some (arr star Sr Tg) => ok (mcell 3 Sg Sr Tg (ids 7) (gen_sub n_st false 3 Sg) (fun k => at_head n_st s_lift false 3 k Sg (ids 7)) (var (s_i b)) (subst_tm (var (s_i b)) (gen_sub n_st false 3 Sg))) Sg
        | _ => None end
    | _, _ => None end
  else None.
Definition rows (k : name) (ix : Data name) : option (row name) :=
  match k with n_cell c => coh_rows n_cell name_eqb c ix | n_st b => comma_rows b ix end.
Definition T : table name :=
  {| term_rows := rows; type_rows := fun _ _ => None; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Lemma ctx_checked G : checks name T 60 (extend G star) (var (len G)) star = true -> ok_ctx name T G.
Proof. intros c. apply checks_sound in c as [w _]. now inversion w. Qed.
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

(* Refused: a unit the other way round, α ; η → 1, cannot take the place of u in v. *)
Definition back : Ctx name := let F5 := Brep.take 5 F in
  let A := fib_u n_st (var 0) (var 1) (var 2) (var 3) in
  extend (extend F5 (match A with arr B a b => arr B b a | _ => star end)) (fib_v n_st n_cell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)).
Example back_refused : checks name T 60 (extend back star) (var 7) star = false. Proof. vm_compute. reflexivity. Qed.
Example forth_accepted : checks name T 60 (extend (Brep.take 7 F) star) (var 7) star = true. Proof. vm_compute. reflexivity. Qed.
Print Assumptions fib_over.
Print Assumptions fib_map_over.
Print Assumptions fib_map_ctx_unfold.
