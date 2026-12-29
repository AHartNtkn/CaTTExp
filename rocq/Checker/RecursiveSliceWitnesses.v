(* Exact recovery of displayed projection provenance. *)
From CaTTExp.Checker Require Export SliceWitnesses.

(* Read the underlying leg in the requested orientation. The old decoder
   chooses the first matching orientation, which can hide the demanded leg. *)
Definition displayed_star_comma_args (flip : bool) P : option (bool * tm * tm) :=
  match entries P with
  | [star_cell To F G r []; field (maps _ second) _; field (maps _ first) _; carrier] =>
      let X := if flip then unwk 1 first else unwk 2 second in
      option_map (fun '(direction, N, _, _, _, _) => (direction, N, X))
        (if flip then star_comma_at P X r true G F else star_comma_at P X r false F G)
  | _ => None
  end.

Definition displayed_star_comma_projection_b (source : projection_test) hid Z vis flip P demanded :=
  match displayed_star_comma_args flip P, hd_error (displayed_coherence_args demanded) with
  | Some (direction, N, X), Some p =>
      eqtm demanded (thenm (gen P 0) X (core_at vis Z) (gen P (comma_leg direction)) p) &&
      source hid Z vis X p && fixed_in_b vis hid N
  | _, _ => false
  end.

Definition star_carrier_projection hid Z vis flip P : option tm :=
  match displayed_star_comma_args flip P with
  | Some (direction, N, var i) =>
      if fixed_in_b vis hid N then
        option_map (thenm (gen P 0) (var i) (core_at vis Z) (gen P (comma_leg direction)))
          (slice_carrier_projection Z vis i)
      else None
  | _ => None
  end.

Definition displayed_el_projection_b (source : projection_test) hid Z vis S_ demanded :=
  match hd_error (displayed_coherence_args demanded) with
  | Some p => existsb (fun '(i, F) =>
      eqtm S_ (fam_total F) &&
      eqtm demanded (thenm S_ (var i) (core_at vis Z) (fam_map F) p) &&
      source hid Z vis (var i) p) (els vis)
  | None => false
  end.

Definition direct_demanded_projection previous hid Z vis S_ p :=
  let C := core_at vis Z in
  demanded_projection previous hid Z vis S_ p ||
  ((eqtm S_ C && eqtm p (id_ob C)) ||
   match S_ with
   | var i =>
       match slice_carrier_projection Z vis i with
       | Some q => eqtm p q
       | None => false
       end
   | _ => false
   end).

Definition displayed_comma_projection_either_b source hid Z vis P p :=
  existsb (fun flip => displayed_comma_projection_b source hid Z vis flip P p ||
    displayed_star_comma_projection_b source hid Z vis flip P p) [false; true].

Definition displayed_projection_step source hid Z vis S_ p :=
  displayed_el_projection_b source hid Z vis S_ p ||
  match S_ with
  | gen P 0 => displayed_comma_projection_either_b source hid Z vis P p
  | _ => false
  end.

(* Follow the displayed projections in El and comma terms. The previous
   checks are a fixed fallback. The fuel bounds the separate demand search. *)
Fixpoint recursive_demanded_projection fuel previous hid Z vis S_ p : bool :=
  direct_demanded_projection previous hid Z vis S_ p ||
  match fuel with
  | 0 => false
  | S n => displayed_projection_step (recursive_demanded_projection n previous) hid Z vis S_ p
  end.
