(* Examples for Core/Fibration.v, with two test kinds in place of the
   concrete fibration types (which need limit formers):

   Sec(p), for p : E → X:   s : X → E,  η : s ; p ≡ 1_X,  k : Sec(p)
   Sec'(p):                 k : Sec'(p),  s : X → E,  η : s ; p ≡ 1_X

   The clause k makes each an infinite tower, as Cocart's hom clause does.
   Sec' has its fibration clause first, so that a later cell clause could try
   to read the instance being defined: the attack of R1 in
   notes/reviews/kernel-without-marks-second-check-2026-12-23.md. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Fibration.
Import ListNotations.

Definition N := (cell_name + fib_name)%type.
Definition cellN (c : cell_name) : N := inl c.
Definition fibN (f : fib_name) : N := inr f.
Definition unfibN (k : N) : option fib_name := match k with inr f => Some f | inl _ => None end.
Definition N_eqb (a b : N) : bool := match a, b with
  | inl a, inl b => cell_name_eqb a b | inr a, inr b => fib_name_eqb a b | _, _ => false end.
Lemma N_eqb_sound a b : N_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; intros e;
    [now rewrite (cell_name_eqb_sound _ _ e)|now rewrite (fib_name_eqb_sound _ _ e)].
Qed.

Definition E : Tm N := var 0. Definition X : Tm N := var 1. Definition p : Tm N := var 2.
Definition Delta : Ctx N := extend (extend (extend empty star) star) (arr star E X).
Definition subj : Sub N := sub_extend (sub_extend (sub_extend sub_empty E) X) p.
Definition Sec (s : Sub N) : Ty N := tformer (fibN (fib_ty (test_kind 0))) d_nil s.
Definition Sec' (s : Sub N) : Ty N := tformer (fibN (fib_ty (test_kind 1))) d_nil s.

(* Δ, s : X → E ⊢ s ; p ≡ 1_X *)
Definition eta_ty (s : Tm N) : Ty N := eqv (arr star X X) (then_ star X E X s p) (unit_ star X).
Definition sec_spec : fib_spec N := {| f_arity := Delta;
  f_plain := [arr star X E; eta_ty (var 3); Sec subj]; f_forall := [] |}.
Definition sec'_spec : fib_spec N := {| f_arity := Delta;
  f_plain := [Sec' subj; arr star X E; eta_ty (var 4)]; f_forall := [] |}.
(* Lift(p): s : X → E, and for every y : ⋆, f : y → X, a map y → E (a ∀-clause) *)
Definition lift_spec : fib_spec N := {| f_arity := Delta; f_plain := [arr star X E];
  f_forall := [([star; arr star (var 4) X], arr star (var 4) E)] |}.
Definition spec (k : fib_kind) (ix : Data N) : option (fib_spec N) := match k, ix with
  | test_kind 0, d_nil => Some sec_spec | test_kind 1, d_nil => Some sec'_spec
  | test_kind 2, d_nil => Some lift_spec | _, _ => None end.

Definition table : table N := {|
  term_rows := fun k ix => match k with
    | inl c => cell_rows cellN N_eqb gray_coherence c ix
    | inr f => fib_term_rows fibN cellN unfibN spec N_eqb f ix end;
  type_rows := fun k ix => match k with inl _ => None | inr f => fib_type_rows spec f ix end;
  same_name := N_eqb; same_name_sound := N_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition accepts := checks N table 12.
Definition type_ok G A := check_ctx N table (check_premises N table 12) G && check_ty N table (check_premises N table 12) G A.

(* Δ, e : Sec(p) *)
Definition Gam : Ctx N := extend Delta (Sec subj).
Definition e : Tm N := var 3.
Definition pi (i : nat) (t : Tm N) : Tm N := former (fibN (proj (test_kind 0) i)) d_nil (sub_extend subj t).

Example sec_type_ok : type_ok Delta (Sec subj) = true. Proof. vm_compute. reflexivity. Qed.
(* refused: the subject must fit the arity *)
Example sec_type_bad_subject : type_ok Delta (Sec (sub_extend (sub_extend (sub_extend sub_empty E) X) E)) = false.
Proof. vm_compute. reflexivity. Qed.
(* The clause telescope is well formed: the table invariant for this spec *)
Example sec_telescope : check_ctx N table (check_premises N table 12) (app (f_arity sec_spec) (f_plain sec_spec)) = true.
Proof. vm_compute. reflexivity. Qed.
Example sec'_telescope : check_ctx N table (check_premises N table 12) (app (f_arity sec'_spec) (f_plain sec'_spec)) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: no ≡ over a fibration type *)
Example no_eqv_over_fibration : type_ok Gam (eqv (Sec subj) e e) = false. Proof. vm_compute. reflexivity. Qed.

(* The projections, each clause read at the earlier projections *)
Example proj_s : accepts Gam (pi 0 e) (arr star X E) = true. Proof. vm_compute. reflexivity. Qed.
Example proj_eta : accepts Gam (pi 1 e) (eta_ty (pi 0 e)) = true. Proof. vm_compute. reflexivity. Qed.
Example proj_k : accepts Gam (pi 2 e) (Sec subj) = true. Proof. vm_compute. reflexivity. Qed.
Example proj_out_of_range : accepts Gam (pi 3 e) (Sec subj) = false. Proof. vm_compute. reflexivity. Qed.

(* --- Certificates --- *)
(* A section of p supplied as context entries, Δ, s, η, and a template that
   makes Sec(p) from them, with its own instance as the clause k. *)
Definition Theta : Ctx N := extend (extend Delta (arr star X E)) (eta_ty (var 3)).
Definition theta_subj : Sub N := sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty E) X) p) (var 3)) (var 4).
Definition self : template := {| t_ctx := Theta; t_kind := test_kind 0; t_ix := d_nil; t_subj := subj;
  t_entries := [plain_entry (var 3); plain_entry (var 4); member_entry 0 theta_subj (var 5)] |}.
Definition C1 := encode fibN [self].
Definition inst (C : Data N) (j : nat) (s : Sub N) : Tm N := former (fibN (cert j)) C s.
Example cert_accepted : accepts Theta (inst C1 0 theta_subj) (Sec subj) = true. Proof. vm_compute. reflexivity. Qed.
(* its projections are new terms, not the recipe: nothing computes *)
Example cert_proj : accepts Theta (pi 0 (inst C1 0 theta_subj)) (arr star X E) = true. Proof. vm_compute. reflexivity. Qed.
(* refused: a recipe entry of the wrong type (η given for s) *)
Definition wrong : template := {| t_ctx := Theta; t_kind := test_kind 0; t_ix := d_nil; t_subj := subj;
  t_entries := [plain_entry (var 4); plain_entry (var 4); member_entry 0 theta_subj (var 5)] |}.
Example cert_wrong_refused : accepts Theta (inst (encode fibN [wrong]) 0 theta_subj) (Sec subj) = false.
Proof. vm_compute. reflexivity. Qed.
(* refused: a member at a subject that does not fit the template's context *)
Definition bad_member : template := {| t_ctx := Theta; t_kind := test_kind 0; t_ix := d_nil; t_subj := subj;
  t_entries := [plain_entry (var 3); plain_entry (var 4); member_entry 0 subj (var 5)] |}.
Example cert_bad_member_refused : accepts Theta (inst (encode fibN [bad_member]) 0 theta_subj) (Sec subj) = false.
Proof. vm_compute. reflexivity. Qed.

(* The attack R1: for a generic p, take the instance as the first clause and
   read the cell clauses off it: s := π_s(x), η := π_η(x). This would make
   every map have a section. The guard refuses it: a cell clause mentions x. *)
Definition pi' (i : nat) (t : Tm N) : Tm N := former (fibN (proj (test_kind 1) i)) d_nil (sub_extend subj t).
Definition attack : template := {| t_ctx := Delta; t_kind := test_kind 1; t_ix := d_nil; t_subj := subj;
  t_entries := [member_entry 0 subj (var 3); plain_entry (pi' 1 (var 3)); plain_entry (pi' 2 (var 3))] |}.
Example attack_refused : accepts Delta (inst (encode fibN [attack]) 0 subj) (Sec' subj) = false.
Proof. vm_compute. reflexivity. Qed.
(* Without the guard the recipe would type: the same entries are well typed
   in the context with x. So the refusal is the guard's. *)
Definition DeltaX : Ctx N := extend Delta (Sec' subj).
Example attack_entries_typed :
  accepts DeltaX (pi' 1 (var 3)) (arr star X E) = true /\
  accepts DeltaX (pi' 2 (var 3)) (eta_ty (pi' 1 (var 3))) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* refused too: a member whose subject mentions x. (Here τ is checked in Δ,
   where x is unbound, so scoping refuses it before the guard does.) *)
Definition attack2 : template := {| t_ctx := Delta; t_kind := test_kind 1; t_ix := d_nil; t_subj := subj;
  t_entries := [member_entry 0 (sub_extend (sub_extend (sub_extend sub_empty E) X) (former (cellN refl_name) d_nil (sub_extend sub_empty (var 3)))) (var 3);
                plain_entry (var 0); plain_entry (var 0)] |}.
Example attack2_refused : accepts Delta (inst (encode fibN [attack2]) 0 subj) (Sec' subj) = false.
Proof. vm_compute. reflexivity. Qed.

(* --- (ind) at an entry with a fibration structure --- *)
(* P = Δ, e : Sec(p). Move along c : p ≡ b, carrying e to any e₀ : Sec(b).
   Motive: π_s(e₀) ≡ π_s(e₀) (any cell type over P, b, c, e₀). *)
Definition P := Gam.
Definition B : Ty N := arr star E X.
Definition subj_at (b : Tm N) : Sub N := sub_extend (sub_extend (sub_extend sub_empty E) X) b.
Definition Qb : Ty N := Sec (subj_at (var 4)).
Definition motive : Ty N :=
  let s := former (fibN (proj (test_kind 0) 0)) d_nil (sub_extend (subj_at (var 4)) (var 6)) in eqv (arr star X E) s s.
Definition base_d : Tm N := refl cellN (arr star X E) (pi 0 e).
(* in Γ' = P, b₀ : E → X, c₀ : p ≡ b₀, e₀ : Sec(b₀) *)
Definition Gam' : Ctx N := extend (extend (extend P B) (eqv B p (var 4))) (Sec (subj_at (var 4))).
Definition moved : Tm N := ind_entry_tm fibN P B p Qb e motive (ids 4) base_d (var 4) (var 5) (var 6).
Definition s0 : Tm N := former (fibN (proj (test_kind 0) 0)) d_nil (sub_extend (subj_at (var 4)) (var 6)).
Example ind_entry_accepted : accepts Gam' moved (eqv (arr star X E) s0 s0) = true. Proof. vm_compute. reflexivity. Qed.
(* refused: the entry's structure must be a fibration type. Q := B (b : E → X
   again) is inhabited by ea := p and e₀ := b₀, and the motive |c₀| ≡ |c₀|
   is typed; only fib_head refuses it. *)
Definition GamB : Ctx N := extend (extend (extend P B) (eqv B p (var 4))) B.
Definition motiveB : Ty N := eqv star E E.
Definition movedB : Tm N := ind_entry_tm fibN P B p (arr star E X) p motiveB (ids 4) (refl cellN star E) (var 4) (var 5) (var 6).
Example ind_entry_not_fibration_refused : accepts GamB movedB (eqv star E E) = false.
Proof. vm_compute. reflexivity. Qed.
(* control: the same premises are typed *)
Example ind_entry_bad_parts_typed :
  accepts P (refl cellN star E) (eqv star E E) = true /\ accepts GamB (var 6) B = true.
Proof. split; vm_compute; reflexivity. Qed.

(* The attack is refused by the guard itself: its premises are not even
   formed, while the honest template's are. *)
Example attack_guarded : template_premises fibN cellN spec N_eqb [attack] attack = None.
Proof. vm_compute. reflexivity. Qed.
Example self_premises_formed : exists hs, template_premises fibN cellN spec N_eqb [self] self = Some hs.
Proof. eexists. vm_compute. reflexivity. Qed.

(* --- A ∀-clause --- *)
Definition Lift (s : Sub N) : Ty N := tformer (fibN (fib_ty (test_kind 2))) d_nil s.
(* Δ, e : Lift(p), y : ⋆, f : y → X ⊢ π^∀_0(e, y, f) : y → E *)
Definition Gam2 : Ctx N := extend (extend (extend Delta (Lift subj)) star) (arr star (var 4) X).
Definition piA (t y f : Tm N) : Tm N :=
  former (fibN (projA (test_kind 2) 0)) d_nil (sub_extend (sub_extend (sub_extend subj t) y) f).
Example projA_ok : accepts Gam2 (piA (var 3) (var 4) (var 5)) (arr star (var 4) E) = true.
Proof. vm_compute. reflexivity. Qed.
Example projA_wrong_type : accepts Gam2 (piA (var 3) (var 4) (var 5)) (arr star X E) = false.
Proof. vm_compute. reflexivity. Qed.
(* A certificate from a section s: the lift of f is f ; s *)
Definition ThetaL : Ctx N := extend Delta (arr star X E).
Definition lift_t : template := {| t_ctx := ThetaL; t_kind := test_kind 2; t_ix := d_nil; t_subj := subj;
  t_entries := [plain_entry (var 3); plain_entry (then_ star (var 4) X E (var 5) (var 3))] |}.
Definition subjL : Sub N := sub_extend subj (var 3).
Example lift_cert_ok : accepts ThetaL (inst (encode fibN [lift_t]) 0 subjL) (Lift subj) = true.
Proof. vm_compute. reflexivity. Qed.
(* refused: the ∀-entry at the wrong type (s ; f does not compose) *)
Definition lift_bad : template := {| t_ctx := ThetaL; t_kind := test_kind 2; t_ix := d_nil; t_subj := subj;
  t_entries := [plain_entry (var 3); plain_entry (var 3)] |}.
Example lift_cert_bad : accepts ThetaL (inst (encode fibN [lift_bad]) 0 subjL) (Lift subj) = false.
Proof. vm_compute. reflexivity. Qed.

Example lift_telescope : check_ctx N table (check_premises N table 12)
  (app (app (f_arity lift_spec) (f_plain lift_spec)) [star; arr star (var 4) X]) = true
  /\ check_ty N table (check_premises N table 12)
  (app (app (f_arity lift_spec) (f_plain lift_spec)) [star; arr star (var 4) X]) (arr star (var 4) E) = true.
Proof. split; vm_compute; reflexivity. Qed.
