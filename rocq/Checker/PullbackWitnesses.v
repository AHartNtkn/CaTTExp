(* Read the displayed total object and projection of a pullback. *)
From CaTTExp.Kernel Require Import Limits Morphisms.
From CaTTExp.Checker Require Export SliceWitnesses.

Definition displayed_pullback_args (P : sg) : option (tm * tm * tm * tm * tm) :=
  match entries P with
  | [field (cell Eq _ (maps _ N) left_cell right_cell) _;
     field (maps _ X) _; field (maps _ E) _; carrier] =>
      match hd_error (displayed_coherence_args left_cell), hd_error (displayed_coherence_args right_cell) with
      | Some p, Some f =>
          let E := unwk 1 E in let X := unwk 2 X in let N := unwk 3 N in
          let p := unwk 3 p in let f := unwk 3 f in
          if eqsg P (pull_sg E X N p f) then Some (E, X, N, p, f) else None
      | _, _ => None
      end
  | _ => None
  end.

(* The decoded total and map are the family of the declared carrier.
   Ambient terms alone provide no witness for the other fibration data. *)
Definition displayed_family_origin (hid : list entry) (N E p : tm) : option family :=
  match N with
  | var i =>
      match el_of hid i with
      | Some F => if eqtm E (fam_total F) && eqtm p (fam_map F) then Some F else None
      | None => None
      end
  | _ => None
  end.

Definition exact_value_origin N E p w : option value :=
  if eqtm N (val_source w) && eqtm E (val_total w) && eqtm p (val_map w)
  then Some w else None.

Definition displayed_structure_origin previous hid Z N E p : option value :=
  match E, core_arg N with
  | gen P 0, Some Y =>
      match exact_value_origin N E p (structure Y P) with
      | Some w => if check_term previous [] hid (Some Z) w then Some w else None
      | None => None
      end
  | _, _ => None
  end.

Definition recover_recorded_family_origin
  (recover : list entry -> tm -> tm -> tm -> tm -> option value) hid Z N E p :=
  match displayed_family_origin hid N E p with
  | Some F => Some F
  | None => option_map Val (recover hid Z N E p)
  end.

(* Only a displayed pullback consumes a recursive step. An itself/Val
   wrapper around a recovered value adds no observation to this search. *)
Fixpoint recover_value_origin fuel previous hid Z N E p : option value :=
  match displayed_family_origin hid N E p with
  | Some F => exact_value_origin N E p (itself N F)
  | None =>
      match displayed_structure_origin previous hid Z N E p with
      | Some w => Some w
      | None =>
          match fuel, E with
          | S n, gen P 0 =>
              match displayed_pullback_args P with
              | Some (total_object, X, base_object, map, arrow) =>
                  if eqtm N X && eqtm p (gen P 2) then
                    match recover_recorded_family_origin (recover_value_origin n previous)
                        hid Z base_object total_object map with
                    | Some F => exact_value_origin N E p (pulled X arrow base_object F)
                    | None => None
                    end
                  else None
              | None => None
              end
          | _, _ => None
          end
      end
  end.

(* The equation in [pull_sg] displays the two terms needed from a family
   over Γ. For a family over the hidden entries, follow its recorded origin. *)
Definition recover_family_origin
  (recover : list entry -> tm -> tm -> tm -> tm -> bool) hid Z N E p :=
  let width := total entry_size hid in
  (over_last width N && over_last width E && over_last width p) ||
  recover hid Z N E p.

Fixpoint recover_slice_value_origin fuel previous hid Z N E p : bool :=
  opt (displayed_family_origin hid N E p) ||
  opt (displayed_structure_origin previous hid Z N E p) ||
  match fuel, E with
  | S n, gen P 0 =>
      match displayed_pullback_args P with
      | Some (total_object, X, base_object, map, _) =>
          eqtm N X && eqtm p (gen P 2) &&
          recover_family_origin (recover_slice_value_origin n previous)
            hid Z base_object total_object map
      | None => false
      end
  | _, _ => false
  end.

Definition demanded_value_projection_b fuel previous hid Z vis S_ p :=
  let width := total entry_size vis in
  over_last width S_ && over_last width p &&
  recover_slice_value_origin fuel previous hid Z (core Z) (unwk width S_) (unwk width p).

Definition checked_total_candidate_b previous hid Z E candidate :=
  match candidate with
  | Some w => eqtm E (val_total w) && check_term previous [] hid (Some Z) w
  | None => false
  end.

(* A signature can have the entry layout of a pullback and still be a
   structure. Check its companion independently of pullback recognition. *)
Definition checked_value_total_b fuel previous hid Z E :=
  checked_total_candidate_b previous hid Z E (value_of_total hid E) ||
  match E with
  | gen P 0 =>
      checked_total_candidate_b previous hid Z E (value_of_structure P) ||
      match displayed_pullback_args P with
      | Some (_, X, _, _, _) => opt (recover_value_origin fuel previous hid Z X E (gen P 2))
      | None => false
      end
  | _ => false
  end.

(* A fixed map in an ordinary comma records all three terms. Check each
   again after weakening so removing the visible prefix cannot hide a use. *)
Definition displayed_fixed_value_map_b fuel previous hid Z vis E N p :=
  let width := total entry_size vis in
  match recover_value_origin fuel previous hid Z
    (unwk width N) (unwk width E) (unwk width p) with
  | Some w =>
      eqtm E (wk width (val_total w)) && eqtm N (wk width (val_source w)) &&
      eqtm p (wk width (val_map w))
  | None => false
  end.
