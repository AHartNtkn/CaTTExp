(* Signatures over objects: the contexts, all components of 1_υ and of [υ], and the telescopes of (mor) and (lift) *)
From CaTTExp.Tests Require Export Common.
Definition over_base := Sg First [over (v 3); field (maps [v 4] (v 1)) [None]; proj (v 2); carrier].                                     (* X over B, with d : A → X over w *)
Definition monoid := sig First 0 [carrier; op_ (maps [] (v 0)); op_ (maps [v 0; v 0] (v 0));
   op_ (eqT (maps [v 0; v 0; v 0] (v 0)) (term (whisk [Some ([v 0; v 0], v 2); None] None (map_cel [v 0; v 0] (v 0) (v 2))))
     (term (whisk [None; Some ([v 0; v 0], v 2)] None (map_cel [v 0; v 0] (v 0) (v 2)))))] [].
Definition cells := let m := maps [v 0] (v 1) in let a := cell To 1 m (v 2) (v 3) in
  sig First 1 [carrier; op_ m; op_ m; op_ a; op_ a; op_ (cell To 1 a (v 4) (v 5))] [v 0].
Definition list_source := sig First 1 [carrier; op_ (maps [v 0; tensor (v 1) (v 1)] (v 1))] [v 0].
Definition Gm := G [star; star; maps [v 0] (v 1)].
Definition structures (_ : unit) : list test := mor_ok [] nat_sg ++ lift_ok [] nat_sg ++ mor_ok [] monoid ++ lift_ok [] monoid ++ mor_ok (G [star]) cells ++ mor_ok (G [star]) list_source
  ++ gens_ok Gm over_base ++ mor_ok Gm over_base ++ lift_ok Gm over_base ++ lift_ok Gm (comma_sg Cocart After (v 2) (v 1) (v 0)) ++ lifts_ok Gm (comma_sg Cart Before (v 2) (v 1) (v 0)) (gens (comma_sg Cart Before (v 2) (v 1) (v 0))).
