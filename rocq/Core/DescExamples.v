(* The rule of Core/Desc.v checked, in a table with the coherence rule for ≡, the rows of
   Core/Structures.v, the rows of the rule, and stand-in rows for the structure Q of a lift, as
   in Core/FibDataExamples.v.
   - [desc_rows_ok]: every row of the rule, at ≡ and at →, has a well-formed arity and type.
     Parts 0–5 (the data of a fibration) are by substitution, the others by computation.
   - [desc_unfold]: unfolding definitions does not change a row of the rule.
   - [family_over_cylinder]: any endomap h over A of the total of a family F glues F to itself
     along the cylinder A ⊗ I, and the ends of the result are E again.
   - [can_ok]: the map of the derived (universal) at ≡ is a map.
   - Refused: at ≡, a map h′ with the inverse of another map h; at →, a map h : E₁ → E₀. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.FibDataExamples Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData Core.Desc.
Import ListNotations.
Inductive name := n_cell (c : coh_name) | n_st (b : st_name) | n_desc (d : desc_name).
Definition name_eqb a b := match a, b with n_cell c, n_cell d => coh_name_eqb c d | n_st p, n_st q => st_eqb p q | n_desc p, n_desc q => desc_eqb p q | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal; [now apply coh_name_eqb_sound|now apply st_eqb_sound|now apply desc_eqb_sound]. Qed.
Definition rows (k : name) (ix : Data name) : option (row name) :=
  match k with n_cell c => coh_rows n_cell name_eqb c ix | n_st b => FibDataExamples.st_or_below n_st n_cell name_eqb b ix | n_desc d => desc_rows n_st n_cell n_desc d ix end.
Definition T : table name :=
  {| term_rows := rows; type_rows := fun _ _ => None; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition ck G t A := checks name T 60 G t A.
Local Notation v := (@var name).
Lemma ck_sound D t A : ck D t A = true -> ok_ctx name T D * ok_tm name T D t A. Proof. apply checks_sound. Qed.
Definition closed_ok (D : Ctx name) := ck (extend D star) (v (len D)) star.
Lemma closed_sound D : closed_ok D = true -> ok_ctx name T D.
Proof. intros e. apply ck_sound in e as [w _]. now inversion w. Qed.
Lemma type_sound D A : closed_ok (extend D A) = true -> ok_ty name T D A.
Proof. intros e. apply closed_sound in e. now inversion e. Qed.
Definition G t := gluing_of n_st n_cell t.
Theorem fib_ok : ok_ctx name T (fib n_st n_cell). Proof. apply closed_sound. vm_compute. reflexivity. Qed.
Theorem gluing_ok t : gluing_typed T (G t).
Proof.
  assert (c : closed_ok (g_ctx (G t)) && ck (g_ctx (G t)) (g_base (G t)) star && ck (g_ctx (G t)) (g_total (G t)) star && ck (g_ctx (G t)) (g_map (G t)) (hom (g_total (G t)) (g_base (G t))) = true) by (destruct t; vm_compute; reflexivity).
  apply andb_true_iff in c as [c m]. apply andb_true_iff in c as [c e]. apply andb_true_iff in c as [c b].
  repeat split; [now apply closed_sound|now apply ck_sound..].
Qed.
Definition part_ok t i := match glued_type n_st n_cell n_desc t i with Some A => closed_ok (extend (g_ctx (G t)) A) | None => true end.
Lemma parts_ok t i : 6 <= i -> part_ok t i = true.
Proof. intros le. do 6 (destruct i as [|i]; [exfalso; now apply Nat.nle_succ_0 in le || (repeat apply le_S_n in le; now apply Nat.nle_succ_0 in le)|]). do 4 (destruct i as [|i]; [destruct t; vm_compute; reflexivity|]). destruct t; reflexivity. Qed.
Theorem desc_rows_ok d r : desc_rows n_st n_cell n_desc d d_nil = Some r -> ok_ctx name T (arity r) * ok_ty name T (arity r) (result r).
Proof.
  destruct d as [t i]. unfold desc_rows. cbn [d_glue d_part]. destruct (glued_type n_st n_cell n_desc t i) as [A|] eqn:e; [|discriminate]. intros [= <-]. cbn [arity result].
  split; [exact (fst (fst (fst (gluing_ok t))))|]. destruct (Nat.ltb i 6) eqn:l.
  - apply Nat.ltb_lt in l. destruct (fib_part_ok n_st n_cell n_desc T (fun _ => eq_refl) fib_ok t i (gluing_ok t) l) as [B [e' dB]]. rewrite e in e'. injection e' as <-. exact dB.
  - apply Nat.ltb_ge in l. pose proof (parts_ok t i l) as c. unfold part_ok in c. rewrite e in c. now apply type_sound.
Qed.
(* Unfolding definitions does not change a row *)
Lemma fib_rooted : rooted_ctx T (fib n_st n_cell) = true. Proof. vm_compute. reflexivity. Qed.
Lemma gluing_whole t : whole n_st n_cell n_desc T t = true. Proof. destruct t; vm_compute; reflexivity. Qed.
Theorem desc_unfold defs d ix r : separate T defs -> desc_rows n_st n_cell n_desc d ix = Some r ->
  desc_rows n_st n_cell n_desc d (map_data (unfold T defs) ix) = Some (map_row (unfold T defs) r).
Proof. exact (desc_natural n_st n_cell n_desc T (fun _ => eq_refl) defs d ix r fib_rooted (gluing_whole (d_glue d))). Qed.
(* Each part at any arguments *)
Theorem part_at D t i A s : glued_type n_st n_cell n_desc t i = Some A -> ok_sub name T D s (g_ctx (G t)) -> ok_tm name T D (former (n_desc (mk_desc t i)) d_nil s) (subst_ty A s).
Proof.
  intros e args. pose proof (desc_rows_ok (mk_desc t i) _ ltac:(unfold desc_rows; cbn [d_glue d_part]; rewrite e; reflexivity)) as [w dA]. cbn [arity result] in w, dA.
  eapply (by_row T); [cbn [term_rows T rows]; unfold desc_rows; cbn [d_glue d_part]; rewrite e; reflexivity|exact dA|exact w|repeat constructor; exact w|exact args|reflexivity].
Qed.

(* A, F (1–8), h : E → E and h ; p ≡ p *)
Definition endo_ctx : Ctx name := extend (extend (fib_ctx n_st n_cell (ctx_of [star]) (v 0)) (ob 1 1)) (ceq (v 1) (v 0) (comp (v 1) (v 1) (v 9) (v 0) (v 2)) (v 2)).
Definition endo_args : Sub name := subs (map (@var name) [0; 1;2;3;4;5;6;7;8; 1;2;3;4;5;6;7;8; 9;10]).
Definition endo_part i := former (n_desc (mk_desc t_arr i)) d_nil endo_args.
Example family_over_cylinder :
  let L := glued n_st n_cell (v 0) (v 1) (v 2) (v 1) (v 9) in let q := glued_map n_st n_cell (v 0) (v 1) (v 2) (v 1) (v 2) (v 9) (v 10) in
  (ck endo_ctx (endo_part 0) (hom (comma n_st L (cyl n_st (v 0)) q) L) && ck endo_ctx (endo_part 6) (eqv star (v 1) (pull n_st L (cyl n_st (v 0)) q (v 0) (end0 n_st (v 0))))
   && ck endo_ctx (endo_part 8) (eqv star (v 1) (pull n_st L (cyl n_st (v 0)) q (v 0) (end1 n_st (v 0))))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition U_ : Ctx name := extend (fib_ctx n_st n_cell (base (K := name)) (push n_st (v 0) (v 1) (v 2) (v 3) (v 4))) star.
Example can_ok : ck U_ (can n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (hom (can_from n_st n_cell (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (v 5)) = true.
Proof. vm_compute. reflexivity. Qed.

(* h′ and s′ after the arity at ≡. The rule is accepted at h and refused at h′ with the inverse of h. *)
Definition two_maps : Ctx name := let D := g_ctx (G t_eqv) in match lookup D 21, lookup D 22 with
  | Some H, Some (eqv B _ p) => extend (extend D H) (eqv B (comp (res_l n_st (v 0) (v 1) (v 3) (v 5) (v 6)) (res_r n_st (v 0) (v 2) (v 4) (v 13) (v 14)) (v 25) (v 0) (p_down n_st (v 13) (v 2) (v 14) (v 0) (v 4))) p) | _, _ => D end.
Definition with_map h s := former (n_desc (mk_desc t_eqv 6)) d_nil (subs (map (@var name) (seq 0 21 ++ [h; s; 23; 24]))).
Definition type_at h s := match glued_type n_st n_cell n_desc t_eqv 6 with Some A => subst_ty A (subs (map (@var name) (seq 0 21 ++ [h; s; 23; 24]))) | None => star end.
Example inverse_accepted : ck two_maps (with_map 21 22) (type_at 21 22) = true. Proof. vm_compute. reflexivity. Qed.
Example other_inverse_refused : ck two_maps (with_map 25 26) (type_at 25 26) = false. Proof. vm_compute. reflexivity. Qed.
(* A map E₁ → E₀ over A in place of h *)
Definition wrong_way : Ctx name := extend (extend (arr_ends n_st n_cell) (ob 9 1)) (ceq (v 9) (v 0) (comp (v 9) (v 1) (v 17) (v 0) (v 2)) (v 10)).
Definition arr_part i := former (n_desc (mk_desc t_arr i)) d_nil (ids 19).
Definition arr_type i := match glued_type n_st n_cell n_desc t_arr i with Some A => A | None => star end.
Example right_way_accepted : ck (g_ctx (G t_arr)) (arr_part 6) (arr_type 6) = true. Proof. vm_compute. reflexivity. Qed.
Example wrong_way_refused : closed_ok wrong_way = true /\ ck wrong_way (arr_part 6) (arr_type 6) = false. Proof. vm_compute. split; reflexivity. Qed.

(* The rows are in the kernel's one table (Core/Kernel.v). No term with a head [descent] is
   typed there yet: Core/Structures.v has no row for the structure Q ([no_Q]), Q is in the
   arity at ≡ and at →, and the rule has its arity as a premise. The entries of Fib(X) before
   the inverse of P : L → Q are accepted. When Structures.v has Q, this section changes, and
   the stand-ins above go. *)
Local Notation KT := Kernel.bare_kernel. Local Notation KN := (Kernel.head Empty_set).
Example descent_row_in_kernel : exists r, term_rows KN KT (Kernel.descent (mk_desc t_arr 0)) d_nil = Some r. Proof. eexists. reflexivity. Qed.
Example before_Q : checks KN KT 60 (extend (take 7 (fib Kernel.structure Kernel.rule)) star) (var 7) star = true. Proof. vm_compute. reflexivity. Qed.
Lemma no_Q : term_rows KN KT (Kernel.structure (mk_st s_form false 7 7)) (sig_ix below_sig) = None. Proof. vm_compute. reflexivity. Qed.
Lemma Q_not_typed D s A : Typing.ok_tm KN KT D (former (Kernel.structure (mk_st s_form false 7 7)) (sig_ix below_sig) s) A -> False.
Proof. intros d. inversion d; subst. pose proof no_Q as none. congruence. Qed.
Lemma arity_refused t : Typing.ok_ctx KN KT (g_ctx (gluing_of Kernel.structure Kernel.rule t)) -> False.
Proof.
  intros w. set (n := match t with t_eqv => 11 | t_arr => 7 end). apply (take_ok KT (S n)) in w.
  destruct t; cbn in w; inversion w as [|? ? _ d]; subst; inversion d; subst; eapply Q_not_typed; eassumption.
Qed.
Theorem descent_waits_for_Q D b ix s A : Typing.ok_tm KN KT D (former (Kernel.descent b) ix s) A -> False.
Proof.
  intros d. inversion d; subst. match goal with h : term_rows _ _ _ _ = Some ?r |- _ => rename h into found end. cbn [term_rows Kernel.bare_kernel Kernel.kernel Kernel.kernel_rows] in found.
  unfold desc_rows in found. destruct ix; try discriminate. destruct (glued_type _ _ _ _ _); [|discriminate]. injection found as <-. cbn [premises arity] in *.
  match goal with h : ok_all _ _ (given _) |- _ => inversion h; subst end.
  match goal with h : ok_premise _ _ (is_ty _ _) |- _ => inversion h; subst end. eapply (arity_refused (d_glue b)). eassumption.
Qed.
Print Assumptions descent_waits_for_Q.
Print Assumptions desc_rows_ok.
Print Assumptions part_at.
Print Assumptions desc_unfold.
