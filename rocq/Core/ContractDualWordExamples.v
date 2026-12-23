(* Tests for S129 step (3), D of word_case (Core/ContractDualWord.v), at the 9 patterns
   of Core/PlanarTreeExamples.v that are read as a CaTT context. For each, compare
     lhs: the reading Θ′, A′ of (Γ₀, A₀), mapped by D and put in its pasting order again
          (sorted_reading), and
     rhs: the reading of (D Γ₀, D A₀).
   They are equal, and not None, at W, V, Dl, Dr, Da, Dal. At H, Sq and RL, whose
   readings contain nested coherences, they differ, and rhs is still a reading
   (`a_H`, `a_Sq`, `a_RL`). The nested coherence is written differently: in lhs it
   is the globular dual of the read coherence; in rhs it is the reading of the planar
   dual, whose pattern lists its entries in another order. So the lemma for step (3)
   cannot be syntactic equality. It has to be equality up to the presentation of
   nested coherence patterns, or be stated about acceptance only. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.PlanarRule Core.PlanarTree Core.Maps Core.ContractDual Core.ContractDualPlanar Core.ContractDualPlanarCases Core.PlanarTreeExamples.
Import ListNotations.
Local Abbreviation K := pname.
Definition name_of (k : K) : option coh_name := match k with rule c => Some c | _ => None end.
Definition mm_terms (k : K) (ix0 ix : Data K) : option (nat * Tm K) := match k with
  | mmh m => option_map (fun r => (len (arity r), former k ix (ids (len (arity r))))) (mm_rows mmh m ix)
  | _ => None end.
Definition D := planar_dual rule tree_table view name_of mm_terms.
Definition rd G A := Generic.word_reading rule pname_eqb view G A.
Definition cmp G A := (option_map (fun '(Th, A', _) => (map_ctx D Th, map_ty D A')) (rd G A), option_map (fun '(Th, A', _) => (Th, A')) (rd (map_ctx D G) (map_ty D A))).

Definition lhs G A := option_map (fun '(Th, A', _) => let '(Th2, A2, _) := Generic.sorted_reading (map_ctx D Th) (map_ty D A') in (Th2, A2)) (rd G A).
Definition rhs G A := option_map (fun '(Th, A', _) => (Th, A')) (rd (map_ctx D G) (map_ty D A)).
Example t_W : lhs W whisker = rhs W whisker /\ lhs W whisker <> None. Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
Example t_V : lhs V vwhisker = rhs V vwhisker /\ lhs V vwhisker <> None. Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
Example t_Dl : lhs Dl Tl = rhs Dl Tl /\ lhs Dl Tl <> None. Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
Example t_Dr : lhs Dr Tr = rhs Dr Tr /\ lhs Dr Tr <> None. Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
Example t_Da : lhs Da Ta = rhs Da Ta /\ lhs Da Ta <> None. Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
Example t_Dal : lhs Dal Tal = rhs Dal Tal /\ lhs Dal Tal <> None. Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
Example n_H : lhs H hwhisker <> rhs H hwhisker. Proof. vm_compute. intros e. inversion e. Qed.
Example a_H : rhs H hwhisker <> None. Proof. vm_compute. discriminate. Qed.
Example n_Sq : lhs Sq square <> rhs Sq square. Proof. vm_compute. intros e. inversion e. Qed.
Example a_Sq : rhs Sq square <> None. Proof. vm_compute. discriminate. Qed.
Example n_RL : lhs RL root_leaf <> rhs RL root_leaf. Proof. vm_compute. intros e. inversion e. Qed.
Example a_RL : rhs RL root_leaf <> None. Proof. vm_compute. discriminate. Qed.
