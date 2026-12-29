(* Signatures over objects: the contexts, all components of 1_υ and of [υ], and the telescopes of (mor) and (lift) *)
From CaTTExp.Tests Require Export Common.
Definition over_base := Sg First [over (v 3); field (maps [v 4] (v 1)) [None]; proj (v 2); carrier].                                     (* X over B, with d : A → X over w *)
Definition Gm := G [star; star; maps [v 0] (v 1)].
(* r : d → d over ω : d ; p → d ; p. A cell ω₀ : w → w gives such an ω, moved along o_d : d ; p ≡ w *)
Definition Gmw := cell To 1 (maps [v 2] (v 1)) (v 0) (v 0) :: Gm.
Definition cell_over_base (ω : tm) := Sg First [over ω; field (cell To 1 (maps [v 7] (v 3)) (v 1) (v 1)) [None]; over (v 4); field (maps [v 5] (v 1)) [None]; proj (v 3); carrier].
Definition moved_back : tm := let T := maps [v 8] (v 7) in
  con (path_to T (v 6)) (cell To 1 (wk_ty 2 T) (v 1) (v 1)) (v 5) [v 1; thenm (v 8) (v 4) (v 7) (v 2) (v 3)].
Definition monoid := sig First 0 [carrier; op_ (maps [] (v 0)); op_ (maps [v 0; v 0] (v 0));
   op_ (eqT (maps [v 0; v 0; v 0] (v 0)) (term (whisk [Some ([v 0; v 0], v 2); None] None (map_cel [v 0; v 0] (v 0) (v 2))))
     (term (whisk [None; Some ([v 0; v 0], v 2)] None (map_cel [v 0; v 0] (v 0) (v 2)))))] [].
Definition cells := let m := maps [v 0] (v 1) in let a := cell To 1 m (v 2) (v 3) in
  sig First 1 [carrier; op_ m; op_ m; op_ a; op_ a; op_ (cell To 1 a (v 4) (v 5))] [v 0].
Definition list_source := sig First 1 [carrier; op_ (maps [v 0; tensor (v 1) (v 1)] (v 1))] [v 0].
(* H.6. One ambient input and two carrier inputs recorded at different cuts.
   The equality field follows a directed cell in gap 1 of the three-input map. *)
Definition mixed_middle_fields :=
  let A := maps [v 1; v 2; v 0] (v 0) in
  let records := [Some 1; None; Some 2] in
  let B := cell To 1 (wk_ty 2 A) (v 1) (v 0) in
  Sg First [field (cell Eq 1 (wk_ty 1 B) (v 0) (v 0)) records;
    field B records; field (wk_ty 1 A) records; field A records; carrier; carrier].
(* The comma source is over the older carrier and the ambient object. The
   target also uses the newer carrier, through a nested pullback. *)
Definition nested_last_comma_fields :=
  let S := times (v 1) (v 2) in
  let P := pull (v 0) (v 2) top (bang (v 0)) (bang (v 2)) in
  Sg Last [field (maps [v 2; S] (times (v 1) P)) [None; Some 1]; carrier; carrier].

Definition structures (_ : unit) : list test := mor_ok [] nat_sg ++ lift_ok [] nat_sg ++ mor_ok [] monoid ++ lift_ok [] monoid ++ mor_ok (G [star]) cells ++ mor_ok (G [star]) list_source
  ++ gens_ok Gmw (cell_over_base moved_back) ++ mor_ok Gmw (cell_over_base moved_back) ++ lift_ok Gmw (cell_over_base moved_back) ++ gens_ok Gm over_base ++ mor_ok Gm over_base ++ lift_ok Gm over_base ++ lift_ok Gm (comma_sg Cocart After (v 2) (v 1) (v 0)) ++ lifts_ok Gm (comma_sg Cart Before (v 2) (v 1) (v 0)) (gens (comma_sg Cart Before (v 2) (v 1) (v 0)))
  ++ mor_ok [star] mixed_middle_fields ++ lift_ok [star] mixed_middle_fields
  ++ gens_ok [star] nested_last_comma_fields
  ++ mor_ok [star] nested_last_comma_fields ++ lift_ok [star] nested_last_comma_fields.
