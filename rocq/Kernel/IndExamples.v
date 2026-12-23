From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax TypingWith Subst GrayMarks GrayMarksSubst DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Names Kernel.Ind Kernel.GlobeTensor
  Naturality.Glue Naturality.Cells.
Import ListNotations.

(* (CYL-ind) at work (Kernel/Ind.v). The inverse of an inv cell, its two
   cancellation cells and the action of a former are derived from the rule
   alone: no head of (DES) occurs in the terms below. *)
Local Abbreviation K := kernel_name.
Definition ctx (As : list (Ty K)) : Ctx K := fold_left (@extend K) As empty.
Definition infer ms G t := infer_term (kernel_fuel G t) no_definitions ms G t.
Definition judge ms G t := judge_term no_definitions ms G t.
Definition no_type ms G t := match infer ms G t with None => true | Some _ => false end.
Lemma infer_ok ms G t A : infer ms G t = Some A -> kernel_typed no_definitions ms G t A.
Proof. apply infer_term_sound. Qed.
Lemma no_type_ok ms G t A : no_type ms G t = true -> kernel_typed no_definitions ms G t A -> False.
Proof.
  intros none typed. apply kernel_typed_decided in typed. unfold no_type, infer in none. now rewrite typed in none.
Qed.
(* Does a (DES) head occur, in a term or in the data of its heads? *)
Fixpoint des_ty (A : Ty K) : bool := match A with star => false | arr B t u => des_ty B || des_tm t || des_tm u end
with des_tm t := match t with
  | var _ | cst _ => false
  | coh D A s => des_ctx D || des_ty A || des_sub s
  | former k ix s => (match k with primitive _ => true | _ => false end) || des_data ix || des_sub s end
with des_ctx G := match G with empty => false | extend G A => des_ctx G || des_ty A end
with des_sub s := match s with sub_empty => false | sub_extend s t => des_sub s || des_tm t end
with des_data ix := match ix with
  | d_nil => false | d_ctx G _ r => des_ctx G || des_data r | d_ty A r => des_ty A || des_data r
  | d_tm t r => des_tm t || des_data r | d_sub s r => des_sub s || des_data r end.

(* ind(A; d) at a point (b, c), and its computation cell. args instantiates P. *)
Definition ind_at ps P ns B mb a A d (args : list (Tm K)) b c : Tm K :=
  former (ind (mk_ind false ps)) (ind_ix P ns B mb a A d) (of_list sub_empty (args ++ [b; c])).
Definition comp_at ps P ns B mb a A d (args : list (Tm K)) : Tm K :=
  former (ind (mk_ind true ps)) (ind_ix P ns B mb a A d) (of_list sub_empty args).

(* 1. The inverse of c : x → y, over P = (x : ⋆), with b = 1 and c = 2 *)
Definition Px := ctx [star].
Definition E := ctx [star; star; arr star (var 0) (var 1)].
Definition c_inv : marks := [(2, inv)].
Definition one i : cell_over K := ident (var i, star).
Definition back_ty : Ty K := arr star (var 1) (var 0).
Definition back b c : Tm K := ind_at false Px [] star [] (var 0) back_ty (fst (one 0)) [var 0] b c.
Definition kappa : cell_over K :=
  (comp_at false Px [] star [] (var 0) back_ty (fst (one 0)) [var 0],
   arr (arr star (var 0) (var 0)) (back (var 0) (fst (one 0))) (fst (one 0))).
Example back_typed : infer c_inv E (back (var 1) (var 2)) = Some back_ty.
Proof. vm_compute. reflexivity. Qed.
Example back_inv : jinv (judge c_inv E (back (var 1) (var 2))) = true.
Proof. vm_compute. reflexivity. Qed.
Example kappa_typed : infer [] Px (fst kappa) = Some (snd kappa) /\ jinv (judge [] Px (fst kappa)) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* c has to be inv *)
Example back_needs_inv : no_type [] E (back (var 1) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.

(* 2. λ : c⁻ ; c ⇒ 1 and ρ : c ; c⁻ ⇒ 1. Their types mention ind at the
   variables. At the base, d is κ whiskered by 1, then a unitor. *)
Definition gen_back : cell_over K := (back (var 1) (var 2), back_ty).
Definition gen_c : cell_over K := (var 2, arr star (var 0) (var 1)).
Definition eq_ty (s t : cell_over K) : Ty K := arr (snd s) (fst s) (fst t).
Definition lam_ty := eq_ty (cc 0 gen_back gen_c) (one 1).
Definition rho_ty := eq_ty (cc 0 gen_c gen_back) (one 0).
Definition unit2 : cell_over K :=
  let t := eq_ty (cc 0 (one 0) (one 0)) (one 0) in (coh (disc 0) t (ids 1), t).
Definition lam_base := cc 1 (cc 0 kappa (one 0)) unit2.
Definition rho_base := cc 1 (cc 0 (one 0) kappa) unit2.
Definition lam : Tm K := ind_at false Px [] star [] (var 0) lam_ty (fst lam_base) [var 0] (var 1) (var 2).
Definition rho : Tm K := ind_at false Px [] star [] (var 0) rho_ty (fst rho_base) [var 0] (var 1) (var 2).
Example lam_typed : infer c_inv E lam = Some lam_ty /\ jinv (judge c_inv E lam) = true.
Proof. split; vm_compute; reflexivity. Qed.
Example rho_typed : infer c_inv E rho = Some rho_ty /\ jinv (judge c_inv E rho) = true.
Proof. split; vm_compute; reflexivity. Qed.
Example no_des_used : des_tm lam || des_tm rho = false.
Proof. vm_compute. reflexivity. Qed.
(* A base of the wrong type is refused: ρ's base at λ's type *)
Example wrong_base : no_type c_inv E (ind_at false Px [] star [] (var 0) lam_ty (fst rho_base) [var 0] (var 1) (var 2)) = true.
Proof. vm_compute. reflexivity. Qed.

(* 3. The action of a former along c: x ⊗ D¹ → y ⊗ D¹, and x ⊗ D² → y ⊗ D² *)
Definition act_ty k : Ty K := arr star (tensor brep k (var 0)) (tensor brep k (var 1)).
Definition act k : Tm K :=
  ind_at false Px [] star [] (var 0) (act_ty k) (fst (ident (tensor brep k (var 0), star))) [var 0] (var 1) (var 2).
Example act_typed : infer c_inv E (act 1) = Some (act_ty 1) /\ jinv (judge c_inv E (act 1)) = true /\
  infer c_inv E (act 2) = Some (act_ty 2) /\ jinv (judge c_inv E (act 2)) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* 4. An entry of dimension 1, with a mark: P = (x y : ⋆, f : x → y inv), then
   g : x → y inv and θ : f ⇒ g inv. The inverses move along θ: f⁻ ⇒ g⁻. This is
   (C4) of notes/cylinder-induction.md for c ↦ c⁻. *)
Definition hom : Ty K := arr star (var 0) (var 1).
Definition Pf := ctx [star; star; hom].
Definition Eg := extend (extend Pf hom) (arr hom (var 2) (var 3)).
Definition f_inv : marks := [(2, inv)].
Definition all_inv : marks := [(2, inv); (3, inv); (4, inv)].
Definition backs_ty : Ty K := arr back_ty (back (var 1) (var 2)) (back (var 1) (var 3)).
Definition back_cell mb : Tm K :=
  ind_at false Pf f_inv hom mb (var 2) backs_ty (fst (ident (back (var 1) (var 2), back_ty))) [var 0; var 1; var 2] (var 3) (var 4).
Example back_cell_typed : infer all_inv Eg (back_cell [(3, inv)]) = Some backs_ty /\
  jinv (judge all_inv Eg (back_cell [(3, inv)])) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* Without the mark on g in the telescope, g⁻ is not a term, so the type is refused. *)
Example back_cell_needs_mark : no_type all_inv Eg (back_cell []) = true.
Proof. vm_compute. reflexivity. Qed.
(* Nor does it help to give that mark in the marks ns of P: the rule ignores
   what ns says about b and c. The control has the mark in the right place. *)
Definition entry_at ns mb A d : Tm K :=
  ind_at false Pf ns hom mb (var 2) A d [var 0; var 1; var 2] (var 3) (var 4).
Definition backs_base : Tm K := fst (ident (back (var 1) (var 2), back_ty)).
Example mark_through_ns : no_type all_inv Eg (entry_at [(2, inv); (3, inv)] [] backs_ty backs_base) = true /\
  infer all_inv Eg (entry_at [(2, inv)] [(3, inv)] backs_ty backs_base) = Some backs_ty /\
  infer [(4, inv)] Eg (entry_at [(3, inv)] [] hom (var 2)) = Some hom.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* If g is marked, f has to be. P does not mark f here, so the refusal comes from
   the rule's own premise for a. *)
Definition marked_entry : Tm K := entry_at [] [(3, inv)] hom (var 2).
Example marked_entry_needs_f : infer all_inv Eg marked_entry = Some hom /\
  no_type [(3, inv); (4, inv)] Eg marked_entry = true.
Proof. split; vm_compute; reflexivity. Qed.

(* 5. Marks. P = (x w : ⋆, f : x → w); transport f along c : x → y inv, to a
   map y → w. It is inv when f is, and with the ps variant ps when f is. *)
Definition Pw := ctx [star; star; hom].
Definition Ey := extend (extend Pw star) (arr star (var 0) (var 3)).
Definition moved ps : Tm K :=
  ind_at ps Pw (if ps then [(2, ps_mark)] else []) star [] (var 0) (arr star (var 3) (var 1)) (var 2) [var 0; var 1; var 2] (var 3) (var 4).
Definition verdict ms t := (jinv (judge ms Ey t), jps (judge ms Ey t)).
Example moved_typed : infer [(4, inv)] Ey (moved false) = Some (arr star (var 3) (var 1)) /\
  verdict [(4, inv)] (moved false) = (false, false) /\
  verdict [(2, inv); (4, inv)] (moved false) = (true, false) /\
  verdict [(2, ps_mark); (4, inv)] (moved false) = (false, false).
Proof. repeat split; vm_compute; reflexivity. Qed.
Example moved_ps : infer [(2, ps_mark); (4, inv)] Ey (moved true) = Some (arr star (var 3) (var 1)) /\
  verdict [(2, ps_mark); (4, inv)] (moved true) = (false, true) /\
  no_type [(4, inv)] Ey (moved true) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* The ps variant asks d to be ps by itself, also when P does not mark f. *)
Definition moved_unmarked : Tm K :=
  ind_at true Pw [] star [] (var 0) (arr star (var 3) (var 1)) (var 2) [var 0; var 1; var 2] (var 3) (var 4).
Example ps_needs_d : infer [(2, ps_mark); (4, inv)] Ey moved_unmarked = Some (arr star (var 3) (var 1)) /\
  no_type [(4, inv)] Ey moved_unmarked = true.
Proof. split; vm_compute; reflexivity. Qed.
(* An entry b marked grpd is refused, whatever the marks of a; without that mark
   the same term is accepted. *)
Example grpd_entry_refused :
  infer [(0, grpd 1); (1, grpd 1); (2, inv)] E
    (ind_at false Px [(0, grpd 1)] star [] (var 0) back_ty (fst (one 0)) [var 0] (var 1) (var 2)) = Some back_ty /\
  no_type [(0, grpd 1); (1, grpd 1); (2, inv)] E
    (ind_at false Px [(0, grpd 1)] star [(1, grpd 1)] (var 0) back_ty (fst (one 0)) [var 0] (var 1) (var 2)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Nor may b carry a user scheme, since nothing compares the evidence. *)
Example scheme_entry_refused :
  infer [(2, scheme BinNums.xH); (4, inv)] Eg (ind_at false Pf [(2, scheme BinNums.xH)] hom [] (var 2) hom (var 2) [var 0; var 1; var 2] (var 3) (var 4)) = Some hom /\
  no_type [(2, scheme BinNums.xH); (3, scheme BinNums.xH); (4, inv)] Eg
    (ind_at false Pf [(2, scheme BinNums.xH)] hom [(3, scheme BinNums.xH)] (var 2) hom (var 2) [var 0; var 1; var 2] (var 3) (var 4)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* Nor a gap mark (chapter 8's mix), for the same reason. *)
Example mix_entry_refused :
  no_type [(2, mix 0 1 2); (3, mix 0 1 2); (4, inv)] Eg
    (ind_at false Pf [(2, mix 0 1 2)] hom [(3, mix 0 1 2)] (var 2) hom (var 2) [var 0; var 1; var 2] (var 3) (var 4)) = true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions lam_typed.
Print Assumptions ind_natural.
Print Assumptions ind_results_typed.
Print Assumptions ind_ranked.
Print Assumptions kernel_conservative.
