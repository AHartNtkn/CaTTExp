(* Recover the kernel value recorded by a demanded pullback projection. *)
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

Definition displayed_family_origin (hid : list entry) (N E p : tm) : option family :=
  let width := total entry_size hid in
  if over_last width N && over_last width E && over_last width p then
    (* Only the total and map are observed by raw family placement. *)
    Some (Fam Cocart After [E; E; E; E; E; E; p; E])
  else match N with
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

Definition recover_family_origin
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
                    match recover_family_origin (recover_value_origin n previous)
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

Definition demanded_value_projection_b fuel previous hid Z vis S_ p :=
  let width := total entry_size vis in
  match recover_value_origin fuel previous hid Z (core Z) (unwk width S_) (unwk width p) with
  | Some w => eqtm S_ (wk width (val_total w)) && eqtm p (wk width (val_map w))
  | None => false
  end.
