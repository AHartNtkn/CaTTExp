(* Examples for Core/Brep.v: BREP beside the rules for ≡, in a table of their
   names alone. They are examples of Kernel/BrepExamples.v at signatures
   without labels. A term is accepted when the checker of Core/Typing.v
   accepts it, which gives a derivation (checks_sound). A term is refused by a
   proof that no derivation exists: its row is missing, a premise of its row
   fails, or it has another type (ok_unique). *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Brep.
Import ListNotations.

Inductive name := n_cell (c : coh_name) | n_brep (b : brep_name).
Definition name_eqb a b :=
  match a, b with
  | n_cell c, n_cell d => coh_name_eqb c d
  | n_brep p, n_brep q => brep_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal.
  - now apply coh_name_eqb_sound.
  - now apply brep_eqb_sound.
Qed.
Definition rows (k : name) (ix : Data name) : option (row name) :=
  match k with
  | n_cell c => coh_rows n_cell name_eqb c ix
  | n_brep b => brep_rows n_brep b ix
  end.
Definition T : table name :=
  {| term_rows := rows; same_name := name_eqb; same_name_sound := name_eqb_sound;
     pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.

Definition checks (G : Ctx name) t A := Typing.checks name T 40 G t A.
Lemma accepted G t A : checks G t A = true -> ok_ctx name T G * ok_tm name T G t A.
Proof. apply checks_sound. Qed.
(* Refusals *)
Lemma other_type G t A B : checks G t A = true -> A <> B -> ok_tm name T G t B -> False.
Proof. intros c ne d. apply ne. exact (ok_unique name T G t A B (snd (accepted G t A c)) d). Qed.
Lemma ok_all_in hs h : In h hs -> ok_all name T hs -> inhabited (ok_premise name T h).
Proof. intros i all. induction all as [|h' hs' p rest IH]; [destruct i|]. destruct i as [<-|i]; [now constructor|auto]. Qed.
(* A premise of the row fails: here a term of the index with another type *)
Lemma premise_fails G k ix s B D t A A' : checks D t A' = true -> A' <> A ->
  match rows k ix with Some r => In (is_tm D t A) (given r) | None => False end ->
  ok_tm name T G (former k ix s) B -> False.
Proof.
  intros c ne h d. inversion d as [| |G' k' ix' r s' found all args]; subst. cbn in found. rewrite found in h.
  destruct (ok_all_in _ _ h all) as [p]. inversion p. exact (other_type _ _ _ _ c ne X0).
Qed.
Lemma no_row G k ix s A : rows k ix = None -> ok_tm name T G (former k ix s) A -> False.
Proof. intros none d. inversion d. cbn in *. congruence. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation obs := (@obs name).
Abbreviation comp := (@comp name).
Abbreviation subs := (@subs name).
Definition all_ E q i s := forall_at n_brep E q i s.
Definition leg E q i s := leg_at n_brep E q i s.
Definition nm k p q i := n_brep (mk_brep k p q i).
Definition lam_ix P E v W c : Data name := d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_tm c d_nil)))).
Definition cell_ix P E v W f g al : Data name := d_ctx P [] (d_ctx E [] (d_sub v (d_tm W (d_tm f (d_tm g (d_tm al d_nil)))))).

(* ℕ with its zero out of a parameter A *)
Definition nat_sig := ctx [star; star; obs 0 1; obs 1 1].
Definition N a := all_ nat_sig 1 1 (subs [a]).
Definition ga := ctx [star].
Example nat_formed : checks ga (N (var 0)) star = true.
Proof. vm_compute. reflexivity. Qed.
Definition zero a := former (nm b_lam 1 1 1) (lam_ix ga nat_sig (ids 1) (var 0) (var 2)) (subs [a]).
Example zero_typed : checks ga (zero (var 0)) (arr star (var 0) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition succ_body := comp (N (var 0)) (var 1) (leg nat_sig 1 1 (ids 4)) (var 1) (var 3).
Definition succ_ix := lam_ix ga nat_sig (ids 1) (N (var 0)) succ_body.
Definition succ a := former (nm b_lam 1 1 1) succ_ix (subs [a]).
Example succ_typed : checks ga (succ (var 0)) (arr star (N (var 0)) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Example zero_is_not_succ : ok_tm name T ga (zero (var 0)) (arr star (N (var 0)) (N (var 0))) -> False.
Proof. apply (other_type _ _ _ _ zero_typed). discriminate. Qed.
(* A body of the wrong type is refused: var 1 is the sort X, not a map A → X *)
Example zero_wrong_body A : ok_tm name T ga (former (nm b_lam 1 1 1) (lam_ix ga nat_sig (ids 1) (var 0) (var 1)) (subs [var 0])) A -> False.
Proof.
  apply (premise_fails _ _ _ _ _ (instantiate ga 1 (ids 1) nat_sig) (var 1) (arr star (var 0) (var 1)) star).
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - vm_compute. right. right. right. right. left. reflexivity.
Qed.
(* An operation out of a sort into the parameter A: not covered without based sorts *)
Example into_parameter_rejected A : ok_tm name T ga (all_ (ctx [star; star; obs 1 1; obs 1 0]) 1 1 (ids 1)) A -> False.
Proof. apply no_row. vm_compute. reflexivity. Qed.
(* Labels are not read here: a labelled signature has no rows *)
Example labelled_rejected A : ok_tm name T ga (former (nm b_all 0 1 1) (d_ctx nat_sig [3] d_nil) (subs [var 0])) A -> False.
Proof. apply no_row. vm_compute. reflexivity. Qed.

(* β at succ, at the generic model *)
Definition beta_src := comp (N (var 0)) (N (var 0)) (succ (var 0)) (var 1) (leg nat_sig 1 1 (Brep.model ga 1 (ids 1) nat_sig)).
Example beta_typed : checks nat_sig (former (nm b_beta 1 1 1) succ_ix (ids 4)) (arr (arr star (N (var 0)) (var 1)) beta_src succ_body) = true.
Proof. vm_compute. reflexivity. Qed.
(* The generic model's operation at succ, and its β *)
Definition op_ix : Data name := d_ctx ga [] (d_ctx nat_sig [] (d_sub (ids 1) d_nil)).
Definition succ_op := former (nm b_op 1 1 3) op_ix (ids 1).
Example op_typed : checks ga succ_op (arr star (N (var 0)) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
Example op_beta_typed :
  checks nat_sig (former (nm b_op_beta 1 1 3) op_ix (ids 4))
    (arr (arr star (N (var 0)) (var 1)) (comp (N (var 0)) (N (var 0)) succ_op (var 1) (leg nat_sig 1 1 (ids 4))) succ_body) = true.
Proof. vm_compute. reflexivity. Qed.
(* At the zero, out of the parameter A, the operation is the zero's own entry *)
Definition zero_op := former (nm b_op 1 1 2) op_ix (ids 1).
Example zero_op_typed : checks ga zero_op (arr star (var 0) (N (var 0))) = true.
Proof. vm_compute. reflexivity. Qed.
(* There is no operation at a sort *)
Example no_op_at_sort A : ok_tm name T ga (former (nm b_op 1 1 1) op_ix (ids 1)) A -> False.
Proof. apply no_row. vm_compute. reflexivity. Qed.

(* (CELL) entries: a point b out of A and a loop on it *)
Definition loop_sig := ctx [star; star; obs 0 1; arr (obs 0 1) (var 2) (var 2)].
Example loop_formed : checks ga (all_ loop_sig 1 1 (subs [var 0])) star = true.
Proof. vm_compute. reflexivity. Qed.
Example loop_lam : checks ga (former (nm b_lam 1 1 1) (lam_ix ga loop_sig (ids 1) (var 0) (var 2)) (subs [var 0]))
  (arr star (var 0) (all_ loop_sig 1 1 (subs [var 0]))) = true.
Proof. vm_compute. reflexivity. Qed.
(* A cell into a parameter is refused *)
Example cell_into_parameter A :
  ok_tm name T empty (all_ (ctx [star; obs 0 0; obs 0 0; star; arr (obs 0 0) (var 1) (var 2)]) 3 3 sub_empty) A -> False.
Proof. apply no_row. vm_compute. reflexivity. Qed.

(* η: Λ on cells at β *)
Definition u_sig := ctx [star; star; obs 0 1].
Definition U x := all_ u_sig 1 1 (subs [x]).
Definition pf := ctx [star; star; arr star (var 1) (U (var 0))].
Definition gen := Brep.model pf 1 (ids 1) u_sig.
Definition restricted := comp (var 1) (U (var 0)) (var 2) (var 3) (leg u_sig 1 1 gen).
Definition recover_ix := lam_ix pf u_sig (ids 1) (var 1) restricted.
Definition recover := former (nm b_lam 3 1 1) recover_ix (ids 3).
Definition eta_ix := cell_ix pf u_sig (ids 1) (var 1) recover (var 2) (former (nm b_beta 3 1 1) recover_ix (ids 5)).
Definition eta := former (nm b_lam_cell 3 1 1) eta_ix (ids 3).
Example eta_typed : checks pf eta (arr (arr star (var 1) (U (var 0))) recover (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.
Example eta_beta_typed :
  checks (instantiate pf 1 (ids 1) u_sig) (former (nm b_beta_cell 3 1 1) eta_ix (ids 5))
    (arr (arr (arr star (var 1) (var 3)) (comp (var 1) (U (var 0)) recover (var 3) (leg u_sig 1 1 gen))
                                         (comp (var 1) (U (var 0)) (var 2) (var 3) (leg u_sig 1 1 gen)))
         (whisker (var 1) (U (var 0)) recover (var 2) eta (var 3) (leg u_sig 1 1 gen)) (former (nm b_beta 3 1 1) recover_ix (ids 5))) = true.
Proof. vm_compute. reflexivity. Qed.

(* Λ on cells at every level. Its whiskering is composition at level 1 and
   the whisker at level 2. *)
Example whisk1_comp W U f X h : whisk (K:=name) 1 W U (subs [f; f]) f X h = comp W U f X h.
Proof. reflexivity. Qed.
Example whisk2_whisker W U f g a X h : whisk (K:=name) 2 W U (subs [f; g; a; a]) a X h = whisker W U f g a X h.
Proof. reflexivity. Qed.
Definition WU := arr star (var 1) (U (var 0)).
Definition pc2 := ctx [star; star; WU; WU; arr WU (var 2) (var 3); arr WU (var 2) (var 3);
  arr (arr WU (var 2) (var 3)) (var 4) (var 5)].
Definition gen7 := Brep.model pc2 1 (ids 1) u_sig.
Definition b2 := subs [var 2; var 3; var 4; var 5].
Definition hi_ix bnds al := d_ctx pc2 [] (d_ctx u_sig [] (d_sub (ids 1) (d_tm (var 1) (d_sub bnds (d_tm al d_nil))))).
Definition body2 := whisk 3 (var 1) (U (var 0)) b2 (var 6) (var 7) (leg u_sig 1 1 gen7).
Definition lifted2 := former (nm b_lam_hi 7 1 1) (hi_ix b2 body2) (ids 7).
Definition top2 := arr (arr WU (var 2) (var 3)) (var 4) (var 5).
Example lifted2_typed : checks pc2 lifted2 top2 = true.
Proof. vm_compute. reflexivity. Qed.
Example beta2_typed :
  checks (instantiate pc2 1 (ids 1) u_sig) (former (nm b_beta_hi 7 1 1) (hi_ix b2 body2) (ids 9))
    (arr (whisk_ty 3 (var 1) (U (var 0)) b2 lifted2 (var 7) (leg u_sig 1 1 gen7))
         (whisk 3 (var 1) (U (var 0)) b2 lifted2 (var 7) (leg u_sig 1 1 gen7)) body2) = true.
Proof. vm_compute. reflexivity. Qed.
(* A body not whiskered by the leg is refused *)
Example lifted2_wrong_body A : ok_tm name T pc2 (former (nm b_lam_hi 7 1 1) (hi_ix b2 (var 6)) (ids 7)) A -> False.
Proof.
  apply (premise_fails _ _ _ _ _ (instantiate pc2 1 (ids 1) u_sig) (var 6) (arr (whisk_ty 2 (var 1) (U (var 0)) b2 (var 4) (var 7) (leg u_sig 1 1 gen7)) (whisk 2 (var 1) (U (var 0)) b2 (var 4) (var 7) (leg u_sig 1 1 gen7)) (whisk 2 (var 1) (U (var 0)) b2 (var 5) (var 7) (leg u_sig 1 1 gen7))) (arr (arr WU (var 2) (var 3)) (var 4) (var 5))).
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - vm_compute. right. right. right. right. right. right. right. right. left. reflexivity.
Qed.
(* A boundary of odd length, or an empty one (level 0), has no row *)
Example lifted2_odd A : ok_tm name T pc2 (former (nm b_lam_hi 7 1 1) (hi_ix (subs [var 2; var 3; var 4]) body2) (ids 7)) A -> False.
Proof. apply no_row. vm_compute. reflexivity. Qed.
Example lifted2_empty A : ok_tm name T pc2 (former (nm b_lam_hi 7 1 1) (hi_ix sub_empty body2) (ids 7)) A -> False.
Proof. apply no_row. vm_compute. reflexivity. Qed.
(* A boundary whose last entry is not a 2-cell β₁ ⇒ ? fails its premise *)
Example lifted2_bad_boundary A :
  ok_tm name T pc2 (former (nm b_lam_hi 7 1 1) (hi_ix (subs [var 2; var 3; var 4; var 2]) body2) (ids 7)) A -> False.
Proof.
  apply (premise_fails _ _ _ _ _ pc2 (var 2) (arr WU (var 2) (var 3)) WU).
  - vm_compute. reflexivity.
  - vm_compute. discriminate.
  - vm_compute. right. right. right. right. right. right. right. left. reflexivity.
Qed.
