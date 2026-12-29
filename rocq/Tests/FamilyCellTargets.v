(* A structured family over Core(X) whose total is not covariant in X. *)
From CaTTExp.Tests Require Import OverStar.

Local Definition prefix (o : sign) (s : side) := [el o s; carrier].
Local Definition X := var fib_size.
Local Definition C := core X.
Local Definition ordinary o s := pulled C (Core.incl X) X (fam o s 0).

Local Definition structured o s :=
  let F := ordinary o s in
  (* Over a carrier W with p : W → Core(X), the last field maps from
     the comma of F's projection and p to an ambient object. *)
  let V := gen (comma_ob_sg false 1 (wk 2 (val_total F)) (var 1) (wk 2 C)
    (wk 2 (val_map F)) (var 0)) 0 in
  let S := var (S fib_size) in
  structure X (Sg Last
    [field (maps [V] (wk 2 S)) [Some 2]; field (maps [var 0] (wk 1 C)) [Some 1]; carrier]).

Local Definition family_map o source target :=
  let '(F, G) := match o with Cocart => (source, target) | Cart => (target, source) end in
  star_cell To F G (Some 2) [].

Local Definition family_loop F :=
  let W := val_total F in
  let end_ := (id_ob W, unit_l W (val_source F) (val_map F)) in
  star_cell Eq F F (Some 2) [end_; end_].

Local Definition full_and_cut es e :=
  [J (j_side (s_any (Sg First (e :: es))));
   J (j_side (s_any (Sg First (first_part e :: es))))].

Definition accepted_family_cell_targets (_ : unit) : list test :=
  let es := prefix Cocart After in
  let val_es := valued (fld es (maps [C] X)) (wk_value 1 (structured Cocart After)) in
  [T [star] (gen (Sg First val_es) 0)] ++
  both (fun o s => full_and_cut (prefix o s) (family_map o (structured o s) (ordinary o s))) ++
  full_and_cut es (family_loop (ordinary Cocart After)).

Definition refused_family_cell_targets (_ : unit) : list test :=
  both (fun o s => full_and_cut (prefix o s) (family_map o (ordinary o s) (structured o s))) ++
  let es := prefix Cocart After in
  let F := structured Cocart After in
  full_and_cut es (family_map Cocart F F) ++ full_and_cut es (family_loop F).
