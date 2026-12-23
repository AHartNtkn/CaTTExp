(* The contexts of Core/FibData.v checked, in a table with the coherence rule
   for ≡ and rows of the last-structure rule at three signatures: the lax comma, and the
   L and Q of a lift. Core/Structures.v does not have those rows yet, because the
   signatures have cell entries with composite ends. [stand_in] is written by the same
   functions as st_rows ([gen_sub], [at_head]), and its rows are replaced by those of
   Structures.v once it accepts the signatures. The premise of each row is that the signature
   is a context; the condition of the rule on variance is not checked here. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData.
Import ListNotations.
Inductive name := n_cell (c : coh_name) | n_st (b : st_name).
Definition name_eqb a b := match a, b with n_cell c, n_cell d => coh_name_eqb c d | n_st p, n_st q => st_eqb p q | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal; [now apply coh_name_eqb_sound|now apply st_eqb_sound]. Qed.
(* The signatures of the comma, of L and of Q, with the number of parameters *)
Definition signatures : list (nat * Ctx name) := [(3, comma_sig); (3, out_sig); (7, below_sig)].
Definition stand_in (q : nat) (Sg : Ctx name) (b : st_name) : option (row name) :=
  let U := at_head n_st s_form false q q Sg (ids q) in
  let ok A Ar := Some {| premises := [is_ctx Sg]; arity := Ar; result := A |} in
  match s_kind b with
  | s_form => if Nat.eqb (s_i b) q then ok star (Brep.take q Sg) else None
  | s_gen => if Nat.ltb q (s_i b) then match lookup Sg (s_i b) with Some A => ok (subst_ty A (gen_sub n_st false q Sg)) (Brep.take q Sg) | None => None end else None
  | s_lift => if Nat.eqb (s_i b) q then ok (arr star (var q) U) Sg else None
  | _ => None end.
Definition comma_rows (b : st_name) (ix : Data name) : option (row name) :=
  if s_first b then None else
  match find (fun e => Nat.eqb (s_q b) (fst e) && eqb_data name name_eqb ix (sig_ix (snd e))) signatures with
  | Some (q, Sg) => stand_in q Sg b | None => None end.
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
