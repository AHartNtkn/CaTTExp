(* Both gap orientations through the public Thm 12 checker. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Tests Require Import Common VerifiedCorpus.
From CaTTExp.Facts Require Import InterchangerRefusal InterchangerValues
  PastingDuality PastingDualityGenerators PastingMirrorCells.
Import ListNotations.

Local Definition gap (first : bool) := if first then 0 else 1.
Local Definition left_map := maps [var 0] (var 1).
Local Definition right_map := maps [var 1] (var 2).

Local Definition interchanger_declarations first :=
  [star; star; star;
    left_map; left_map; cell To (gap first) left_map (var 3) (var 4);
    right_map; right_map; cell To (gap first) right_map (var 6) (var 7)].

Local Definition interchanger_context first := tel_ctx (interchanger_declarations first).

Local Definition interchanger_lookup first : look :=
  fun c => nth c (interchanger_declarations first) star.
Local Definition interchanger_names := seq 0 9.
Local Definition interchanger_top := [GN 8 [GN 5 [GE 0]]].
Local Abbreviation source first := (interchanger_source_chain first 0 3 5 4 6 8 7).
Local Abbreviation target first := (interchanger_target_chain first 0 3 5 4 6 8 7).

Example mirror_switches_interchanger_gap first :
  orient_pasting Mirror (interchanger_tree first 0 1 2 3 5 4 6 8 7) =
    interchanger_tree (negb first) 0 1 2 3 5 4 6 8 7.
Proof. now destruct first. Qed.

Local Lemma last_gap_interchanger :
  is_cell (interchanger_lookup false) interchanger_names 1 [0] 2 2
    (source false) (target false) interchanger_top.
Proof.
  split; [repeat constructor; cbn [interchanger_names seq In]; auto|].
  split; [cbn [interchanger_names seq In]; auto|]. split.
  - constructor; [|constructor]. split.
    + eapply piece_vertex with (Xs := [1]); try reflexivity;
        try (cbn [interchanger_names seq In]; tauto).
      * split; [reflexivity|exact I].
      * change (pieces (interchanger_lookup false) interchanger_names [GN 5 [GE 0]]
          ([0] ++ []) [1]).
        constructor; [|constructor].
        eapply piece_vertex with (Xs := [0]); try reflexivity;
          try (cbn [interchanger_names seq In]; tauto).
        -- split; [reflexivity|exact I].
        -- change (pieces (interchanger_lookup false) interchanger_names [GE 0]
             ([0] ++ []) [0]).
           constructor; [constructor; [now left|reflexivity]|constructor].
    + split; [reflexivity|]. repeat split; try exact I; right; reflexivity.
  - vm_compute. etransitivity.
    + exact (Permutation_app_comm (target false) (source false)).
    + apply perm_swap.
Qed.

Example mirror_sends_last_gap_interchanger_to_first :
  (forall c, orient_lookup Mirror (interchanger_lookup false) c = interchanger_lookup true c) /\
  is_cell (orient_lookup Mirror (interchanger_lookup false)) interchanger_names 0 [0] 2 2
    (source true) (target true) interchanger_top.
Proof.
  split.
  - intro c. do 9 (destruct c as [|c]; [reflexivity|]). now destruct c.
  - exact (mirror_cell _ _ _ _ _ _ _ _ _ last_gap_interchanger).
Qed.

Local Definition reverse_boundary first :=
  lower_ty 9 (reverse_interchanger_type first 0 1 2 3 5 4 6 8 7).

Local Definition forward_boundary first :=
  match reverse_boundary first with
  | cell To g A t u => cell To g A u t
  | A => A
  end.

Local Definition interchanger_instance first A :=
  let Γ := interchanger_context first in
  j_tm Γ (coh Γ A (map var (seq 0 (length Γ)))) A.

Definition interchanger_positive_tests (_ : unit) : list test :=
  flat_map (fun first => [J (j_ty (interchanger_context first) (reverse_boundary first));
    J (interchanger_instance first (forward_boundary first))]) [true; false].

Definition interchanger_reverse_tests (_ : unit) : list test :=
  map (fun first => J (interchanger_instance first (reverse_boundary first))) [true; false].

Local Definition interchanger_groups (_ : unit) : list (bool * (unit -> list test)) :=
  [(true, interchanger_positive_tests); (false, interchanger_reverse_tests)].

Example interchanger_directions_check :
  mismatched_groups verified_matches (interchanger_groups tt) 0 = [].
Proof. apply verified_groups_from_stage. vm_compute. reflexivity. Qed.

Local Definition rejects_at_coherence (t : test) : bool :=
  match t tt with
  | Check_judgment (j_tm _ (coh Γ A _) _ as J) =>
      match stage_check [] J with
      | side_fails (j_side (s_coherent D B)) => ctx_eqb Γ D && eqty A B
      | _ => false
      end
  | _ => false
  end.

Example each_reverse_fails_its_coherence_side_condition :
  forallb rejects_at_coherence (interchanger_reverse_tests tt) = true.
Proof. vm_compute. reflexivity. Qed.
