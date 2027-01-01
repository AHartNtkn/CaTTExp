(* Exact recovery of displayed projection provenance. *)
From CaTTExp.Checker Require Export SliceWitnesses PullbackWitnesses.

Local Notation "a && b" := (if a then b else false).
Local Notation "a || b" := (if a then true else b).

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
   | gen P 0 => eqtm p (gen P 1) && structure_projection_b previous hid Z vis P
   | _ => false
   end).

Definition displayed_comma_projection_either_b source hid Z vis P p :=
  existsb (fun flip => displayed_comma_projection_b source hid Z vis flip P p ||
    displayed_star_comma_projection_b source hid Z vis flip P p) [false; true].

Definition disk_lift_source_candidate (demanded : tm) : option tm :=
  match demanded with
  | lft _ (displayed :: _) _ => hd_error (displayed_coherence_args displayed)
  | _ => None
  end.

Definition displayed_disk_projection_at_b (source : projection_test)
  hid Z vis flip P S_ D demanded :=
  match D, disk_lift_source_candidate demanded with
  | gen Q 0, Some p =>
      let k := (length (entries Q) - 1) / 2 in
      eqtm (gen P 0) (with_disk flip S_ k) &&
      eqtm demanded (disk_proj flip S_ k (core_at vis Z) p) &&
      source hid Z vis S_ p
  | _, _ => false
  end.

Definition displayed_disk_projection_b source hid Z vis P demanded :=
  match entries P with
  | [field (maps [a; b] _) _; carrier] =>
      let a := unwk 1 a in
      let b := unwk 1 b in
      displayed_disk_projection_at_b source hid Z vis false P a b demanded ||
      displayed_disk_projection_at_b source hid Z vis true P b a demanded
  | _ => false
  end.

Definition displayed_projection_step source hid Z vis S_ p :=
  displayed_el_projection_b source hid Z vis S_ p ||
  match S_ with
  | gen P 0 => displayed_comma_projection_either_b source hid Z vis P p ||
      displayed_disk_projection_b source hid Z vis P p
  | _ => false
  end.

(* Follow the displayed projections in El, comma and disk terms. The previous
   checks are a fixed fallback. The fuel bounds the separate demand search. *)
Fixpoint recursive_demanded_projection fuel previous hid Z vis S_ p : bool :=
  direct_demanded_projection previous hid Z vis S_ p ||
  (demanded_value_projection_b fuel previous hid Z vis S_ p ||
  match fuel with
  | 0 => false
  | S n => displayed_projection_step (recursive_demanded_projection n previous) hid Z vis S_ p
  end).

(* The field and cone rules that omit their projection use the leg through
   a carrier. A demand check is needed on the other leg of a fibre comma. *)
Definition choose_projection (found : option tm) (other : unit -> option tm) : option tm :=
  match found with Some p => Some p | None => other tt end.

Definition select_carrier_source_projection source hid Z vis S_ : option tm :=
  match S_ with
  | var i => slice_carrier_projection Z vis i
  | gen P 0 =>
      choose_projection (ordinary_carrier_projection source hid Z vis false P) (fun _ =>
      choose_projection (ordinary_carrier_projection source hid Z vis true P) (fun _ =>
      choose_projection (star_carrier_projection hid Z vis false P) (fun _ =>
        star_carrier_projection hid Z vis true P)))
  | _ => None
  end.

Definition select_disk_list_projection (select : tm -> option tm) Z vis flip S_ D :=
  match D with
  | gen P 0 =>
      let k := (length (entries P) - 1) / 2 in
      if eqtm D (disk k) then option_map (list_proj flip S_ k (core_at vis Z)) (select S_)
      else None
  | _ => None
  end.

Definition select_list_projection select Z vis Xs : option tm :=
  match Xs with
  | [S_] => select S_
  | [a; b] =>
      choose_projection (select_disk_list_projection select Z vis false a b) (fun _ =>
        select_disk_list_projection select Z vis true b a)
  | _ => None
  end.
