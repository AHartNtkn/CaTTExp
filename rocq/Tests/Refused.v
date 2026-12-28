(* Side conditions that must fail, each beside a similar one that holds *)
From CaTTExp.Tests Require Export OverStar.
Definition sc D A := s_coherent (tel_ctx D) (lower_ty (length D) A).
Definition m1 := maps [v 0] (v 1). Definition m2 := maps [v 1] (v 2).
Definition two2 := [star; star; star; m1; m1; cell To 1 m1 (v 3) (v 4); m2; m2; cell To 1 m2 (v 6) (v 7)].        (* α : f → f′ and β : g → g′ *)
Definition α := Cel (view (cell To 1 m1 (v 3) (v 4))) (v 5). Definition β := Cel (view (cell To 1 m2 (v 6) (v 7))) (v 8).
Definition fb f := pre (v 0) f β. Definition ag g := postc α (v 2) g.
Definition l1 := term (seqc (fb (v 3)) (ag (v 7))). Definition l2 := term (seqc (ag (v 6)) (fb (v 4))).
Definition fg f g := thenm (v 0) (v 1) (v 2) f g. Definition HH := cell To 1 (maps [v 0] (v 2)) (fg (v 3) (v 6)) (fg (v 4) (v 7)).
Definition sg0 d es := s_signature (Sg d es).
Definition sig_ d n es := s_signature (sig d n es (map v (rev (seq 0 n)))).
Definition fn A C := gen (functions_sg A C) 0.
Definition over_star A := fld [el Cocart After 8; carrier] A.
Definition two_cell := let es := arrow1 Cocart After in field (cell To 1 (cell To 1 (maps [v 25] (v 16)) (v 7) (v 7)) (v 2) (v 2)) [None] :: es.
Definition accepted : list side_condition :=
 [ sc two2 (cell To 1 HH l1 l2);
   sig_ First 1 [carrier; op_ (maps [fn (v 0) (v 1)] (v 1))]; sig_ Last 1 [carrier; op_ (maps [v 1] (fn (v 0) (v 1)))]; sg0 First (valued (over_star (maps [v 8] (v 8))) (itself (v 9) (fam Cocart After 1)));
   s_natural nat_sg (maps [top] (v 5)); s_natural nat_sg (maps [top] (fn top (v 5))) ].
Definition refused : list side_condition :=
 [ sc two2 HH; sc two2 (maps [v 0] (v 2));                                                                                    (* two cells f ; g → f′ ; g′ *)
   sc two2 (cell To 1 HH l2 l1);                                                                 (* the interchanger in the other direction *)
   sc [star; star; m1] (maps [v 1] (v 0)); sc [star; star; m1; m1] (cell Eq 1 m1 (v 2) (v 3));
   sc [star; star] (eqT star (v 0) (v 1)); sc [star; star; m1; m1; cell To 1 m1 (v 2) (v 3)] (cell To 1 m1 (v 3) (v 2));
   sc [star; star; star] (maps [v 0; v 1] (v 2)); sc [star; star; maps [v 0; v 0] (v 1)] (maps [v 0] (v 1));
   sc [star; star; m1; maps [v 0] (v 0)] m1; s_coherent [star] star;
   sig_ First 1 [carrier; op_ (maps [fn (v 1) (v 0)] (v 1))];                               (* X contravariant in a source of a first signature *)
   sig_ Last 1 [carrier; op_ (maps [v 1] (fn (v 1) (v 0)))];                                (* and in a target of a last one *)
   sig_ Last 1 [carrier; proj (v 0)];                                                        (* no base in a last signature *)
   sig_ First 1 [carrier; op_ (maps [v 1] (v 0))]; sig_ Last 1 [carrier; op_ (maps [v 0] (v 0))];
   sig_ Last 1 [carrier; op_ (maps [v 1; v 1] (v 0))];                                      (* X twice in a last signature *)
   sg0 First (over_star (maps [v 8] (v 8)));                                                 (* no value over ⋆ *)
   sig_ First 1 [carrier; proj (v 0); op_ (maps [v 0] (v 1))];                              (* no value over a base *)
   sg0 First two_cell; sg0 First (over_itself two_cell);                                      (* a directed 2-cell over ⋆ *)
   sg0 First (valued (over_star (maps [v 8; v 8] (v 8))) (itself (v 9) (fam Cocart After 1)));       (* two sources over ⋆ *)
   sg0 First (valued (over_star (maps [v 8] (v 8))) (itself (v 9) (Fam Cart After (vs 1 8))));          (* the other variance *)
   sg0 First (valued (over_star (maps [core (v 8)] (v 8))) (structure (v 9) (Sg Last [field (maps [times (v 0) (v 11)] (v 11)) [Some 1]; field (maps [v 0] (wk 1 (core (v 9)))) [Some 1]; carrier])));
   sg0 First [field (maps [v 0] (v 0)) [None]; carrier];                                      (* a wrong record *)
   s_natural nat_sg (maps [v 5] (v 5)); s_natural nat_sg (maps [top] (fn (v 5) top));
   s_gap To 0 star; s_gap To 2 (maps [v 0] (v 1)); s_gap To 1 (cell Eq 1 (maps [v 0] (v 1)) (v 2) (v 2)); s_gap To 0 (cell To 1 (maps [v 0] (v 1)) (v 2) (v 2)) ].
