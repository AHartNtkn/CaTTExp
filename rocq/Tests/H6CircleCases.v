(* The point, arrow and equality over the pullback of the circle identity family. *)
From CaTTExp.Tests Require Import OverStar H6CircleLoop.

Local Definition identity_family_context :=
  sub_ctx (at_ [id_ob circle; circle; circle])
    (firstn 6 (sg_ctx [el Cocart After; carrier])).
Local Definition identity_family_at k :=
  Fam Cocart After (vs k 6 ++ [id_ob circle; circle]).
Local Definition circle_pull :=
  pull circle circle circle (id_ob circle) (id_ob circle).

Local Definition point_entries :=
  valued (fld [el Cocart After; carrier] (maps [circle] (v 8)))
    (pulled circle (id_ob circle) circle (identity_family_at 10)).

Local Definition arrow_type k := cell To 1 (maps [circle] (v (13 + k))) (v (4 + k)) (v (4 + k)).

(* Use the transport of 1_a as the representative of 1_G. The data
   of r over that representative supply the two parts of the
   constant-loop value for the equality r ≡ 1_a. *)
Local Definition over_circle_identity :=
  let es := fld point_entries (arrow_type 0) in
  let '(A, _, _) := declared es in
  let H := view A in
  let i := idt (set_gap 1 (upto 0 H)) (src H 0) in
  let I := transport 1 (target_fam es A) H i in
  valued_by (fst_ I) (snd_ I) [] es.

Local Definition equality_entries :=
  let A := arrow_type 3 in
  let i := idt (set_gap 1 (upto 0 (view A))) (v 7) in
  fld over_circle_identity (cell Eq 1 A (v 2) i).

(* The value of a identifies its pullback source with S¹. Move the
   pointwise loop of 1_{S¹} across that equality before postcomposing
   it with the total map of the unit transport. *)
Local Definition loop_on_source P :=
  let e0 := fst (self_pull circle circle (id_ob circle)) in
  let e := glue (view star) [circle; circle_pull; P] [(0, 1, e0); (1, 2, v 5)] 0 2 in
  let T := maps [v 1] (v 1) in
  con (path_from star circle) (eqT T (id_ob (v 1)) (id_ob (v 1))) pointwise_circle_loop [e; P].

Local Definition twist T :=
  let H := view (pT T) in
  let '(P, E) := (nth 0 (inputs H) (v 0), output H) in
  let u := tgt H 0 in let x := src H 0 in
  let iu := thenm P P E (id_ob P) u in
  let on_u := term (postc (Cel (view (eqT (maps [P] P) (id_ob P) (id_ob P))) (loop_on_source P)) E u) in
  let around_u := glue (H1 P E) [u; iu; iu; u]
    [(1, 0, unit_l P E u); (1, 2, on_u); (2, 3, unit_l P E u)] 0 3 in
  glue (H1 P E) [x; u; u] [(0, 1, v 2); (1, 2, around_u)] 0 2.

Local Definition circle_signature (twisted : bool) : sg :=
  let w := if twisted then twist (cell_transport equality_entries) else v 2 in
  Sg First (valued_by w (v 1) [] equality_entries).

Local Definition circle_case twisted : judgment :=
  j_tm identity_family_context (gen (circle_signature twisted) 0) star.

(* In the nonconstant case, the two terms of the first equality still
   type-check. The constant second part has the type of the r transport
   comparison, with the first part unmodified. *)
Local Definition circle_failure_types : ty * ty :=
  let es := equality_entries in
  let e := hd carrier (entries (circle_signature true)) in
  let Γ := part_ty es e 0 :: sg_ctx es ++ identity_family_context in
  let found := wk_ty 3 (nth 2 Γ star) in
  let wanted := match part_ty es e 1 with cell _ _ A _ _ => A | _ => star end in
  (found, wanted).

Definition circle_acceptances (_ : unit) : list test :=
  [J (j_tm [] pointwise_circle_loop (eqT (maps [circle] circle) (id_ob circle) (id_ob circle)));
   J (circle_case false)].

Definition circle_refusals (_ : unit) : list test :=
  let '(found, wanted) := circle_failure_types in
  [refuses_type (circle_case true) (v 2) found wanted].
