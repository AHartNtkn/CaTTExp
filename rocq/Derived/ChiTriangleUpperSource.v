(* Normalize the upper four transports and cancel the shared comma route. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition
  DirectedEndpointTransportLaws PasteSubstitution Presupposition PullbackConeBaseNaturality PullbackConeComparison
  PullbackEndpointProjectionPasting ResidualFormation ResultTypeFormation RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Local Definition compare_prefix_parameters :=
  [star; star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 1) (v 3);
   mapT (v 3) (v 4); mapT (v 4) (v 5);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 8)) (v 9)].
Local Definition compare_prefix_type W A N V T E f b t p h a delta :=
  let rt := thenm W A N f b in
  let finish := thenm V T E h a in
  let c := thenm N V E t finish in
  let on q := thenm W A E f q in
  let new := thenm A V E p finish in
  let moved := thenm A N E b c in
  let carried := thenm W N E rt c in
  let bx := thenm A N V b t in
  let through := thenm A V E bx finish in
  let backward := glue (mH A E) [moved; through; new]
    [(1, 0, assoc3 A N V E b t finish); (1, 2, post A V E finish bx p delta)] 0 2 in
  let ah := thenm A V T p h in
  let post_h q := thenm W V T q h in
  let x0 := thenm W N V rt t in
  let x1 := thenm W A V f bx in
  let x2 := thenm W A V f p in
  let after_prefix := thenm W A T f ah in
  let prefix := chain_three_maps W T (post_h x0) (post_h x1) (post_h x2) after_prefix
    (post W V T h x0 x1 (assoc3 W A N V f b t)) (post W V T h x1 x2 (wh W A V f bx p delta))
    (assoc3 W A V T f p h) in
  let raw := thenm W V E x0 finish in
  let y0 := thenm W T E (post_h x0) a in
  let y1 := thenm W T E after_prefix a in
  let y2 := on (thenm A T E ah a) in
  let ordinary := chain_three_maps W E raw carried (on moved) (on new)
    (assoc3 W N V E rt t finish) (assoc3 W A N E f b c) (wh W A E f moved new backward) in
  let posted := glue (mH W E) [raw; y0; y1; y2; on new]
    [(1, 0, assoc3 W V T E x0 h a); (1, 2, post W T E a (post_h x0) after_prefix prefix);
     (2, 3, assoc3 W A T E f ah a); (3, 4, wh W A E f (thenm A T E ah a) new (assoc3 A V T E p h a))] 0 4 in
  eqq W E raw (on new) ordinary posted.
Local Definition compare_prefix W A N V T E f b t p h a delta :=
  gencoh compare_prefix_parameters
    (compare_prefix_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; A; N; V; T; E; f; b; t; p; h; a; delta].

Local Definition compare_mixed_parameters :=
 [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 2) (v 3);
  eqm (v 1) (v 2) (v 5) (v 6)].
Local Definition compare_mixed_type W A T E f l r a edge :=
  let on q := thenm W A E f (thenm A T E q a) in
  let flat q := thenm W T E (thenm W A T f q) a in
  eqq W E (on l) (on r)
    (wh W A E f (thenm A T E l a) (thenm A T E r a) (post A T E a l r edge))
    (glue (mH W E) [on l; flat l; flat r; on r]
      [(1, 0, assoc3 W A T E f l a);
       (1, 2, post W T E a (thenm W A T f l) (thenm W A T f r) (wh W A T f l r edge));
       (2, 3, assoc3 W A T E f r a)] 0 3).
Local Definition compare_mixed W A T E f l r a edge :=
  gencoh compare_mixed_parameters
    (compare_mixed_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; A; T; E; f; l; r; a; edge].

Local Definition compare_middle_parameters :=
 [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2); mapT (v 1) (v 2);
  eqm (v 1) (v 2) (v 5) (v 4); eqm (v 1) (v 2) (v 5) (v 6); eqm (v 1) (v 2) (v 6) (v 7);
  eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 5)) (thenm (v 0) (v 1) (v 2) (v 3) (v 6));
  eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 3) (v 5)) (thenm (v 0) (v 1) (v 2) (v 3) (v 6))
    (wh (v 0) (v 1) (v 2) (v 3) (v 5) (v 6) (v 9)) (v 11)].
Local Definition compare_middle_type W A E f a b c d l m r m' :=
  let on q := thenm W A E f q in
  eqq W E (on a) (on d)
    (wh W A E f a d (cylinder_endpoint_chain A E a c d (unary_map_span A E b a c l m) r))
    (glue (mH W E) [on a; on b; on c; on d]
      [(1, 0, wh W A E f b a l); (1, 2, m'); (2, 3, wh W A E f c d r)] 0 3).
Local Definition compare_middle W A E f a b c d l m r m' compared :=
  gencoh compare_middle_parameters
    (compare_middle_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; A; E; f; a; b; c; d; l; m; r; m'; compared].

Local Definition regroup_lead W E c ch sh raw ac full al :=
  glue (mH W E) [c; ch; sh; raw] [(1, 0, ac); (2, 1, full); (2, 3, al)] 0 3.
Local Definition regroup_paths_type W E c ch sh raw flat bm bn old ac full al ar ab wb wr :=
  let normalized :=
    glue (mH W E) [c; ch; sh; raw; flat] [(1, 0, ac); (2, 1, full); (2, 3, al); (3, 4, ar)] 0 4 in
  let main := four_endpoint_paths W E old bn bm flat c wr wb ab normalized in
  eqq W E c old main
    (chain_three_maps W E c raw bn old (regroup_lead W E c ch sh raw ac full al) (chain_three_maps W E raw flat bm bn ar ab wb) wr).
Local Definition regroup_paths_parameters :=
 [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
  eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7); eqm (v 0) (v 1) (v 7) (v 8); eqm (v 0) (v 1) (v 8) (v 9)].
Local Definition regroup_paths W E c ch sh raw flat bm bn old ac full al ar ab wb wr :=
  gencoh regroup_paths_parameters
    (regroup_paths_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16))
    [W; E; c; ch; sh; raw; flat; bm; bn; old; ac; full; al; ar; ab; wb; wr].

Local Definition compare_lead_parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 7) (v 3)) (v 8);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 9)].
Local Definition compare_lead_type W T E a sh uh dh ch c raw pre mid lef ac al :=
  let new q := thenm W T E q a in
  let normalized := cylinder_endpoint_chain W T sh uh ch pre (cylinder_endpoint_chain W T uh dh ch mid lef) in
  let lead := glue (mH W E) [c; new ch; new sh; raw]
    [(1, 0, ac); (2, 1, post W T E a sh ch normalized); (2, 3, al)] 0 3 in
  eqq W E c raw lead
    (glue (mH W E) [c; new ch; new dh; new uh; new sh; raw]
      [(1, 0, ac); (2, 1, post W T E a dh ch lef); (3, 2, post W T E a uh dh mid);
       (4, 3, post W T E a sh uh pre); (4, 5, al)] 0 5).
Local Definition compare_lead W T E a sh uh dh ch c raw pre mid lef ac al :=
  gencoh compare_lead_parameters
    (compare_lead_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
    [W; T; E; a; sh; uh; dh; ch; c; raw; pre; mid; lef; ac; al].

Local Definition congruent_paths_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 2) (v 3);
   eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 3) (v 4);
   eqm (v 0) (v 1) (v 4) (v 5); eqm (v 0) (v 1) (v 4) (v 5);
   eqq (v 0) (v 1) (v 2) (v 3) (v 6) (v 7);
   eqq (v 0) (v 1) (v 3) (v 4) (v 8) (v 9);
   eqq (v 0) (v 1) (v 4) (v 5) (v 10) (v 11)].
Local Definition congruent_paths_type W E a b c d p p' q q' r r' :=
  eqq W E a d (chain_three_maps W E a b c d p q r) (chain_three_maps W E a b c d p' q' r').
Local Definition congruent_paths W E a b c d p p' q q' r r' cp cq cr :=
  gencoh congruent_paths_parameters
    (congruent_paths_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; E; a; b; c; d; p; p'; q; q'; r; r'; cp; cq; cr].

Section Paths.
Context (W E c ch sh raw bn ph uh dh qh old ac al pre mid lef af wa ad wd : tm).
Local Definition cancellation_lead :=
  glue (mH W E) [c; ch; dh; uh; sh; raw]
    [(1, 0, ac); (2, 1, lef); (3, 2, mid); (4, 3, pre); (4, 5, al)] 0 5.
Local Definition cancellation_prefix :=
  glue (mH W E) [raw; sh; uh; ph; bn] [(1, 0, al); (1, 2, pre); (2, 3, af); (3, 4, wa)] 0 4.
Local Definition cancellation_center :=
  let inside := glue (mH W E) [ph; uh; dh; qh] [(1, 0, af); (1, 2, mid); (2, 3, ad)] 0 3 in
  glue (mH W E) [bn; ph; qh; old] [(1, 0, wa); (1, 2, inside); (2, 3, wd)] 0 3.
Local Definition cancellation_expected :=
  glue (mH W E) [c; ch; dh; qh; old] [(1, 0, ac); (2, 1, lef); (2, 3, ad); (3, 4, wd)] 0 4.
Local Definition cancel_paths_type := eqq W E c old (chain_three_maps W E c raw bn old cancellation_lead cancellation_prefix cancellation_center) cancellation_expected.
End Paths.
Local Definition cancel_paths_parameters := [
  star;
  star;
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  mapT (v 0) (v 1);
  eqm (v 0) (v 1) (v 3) (v 2);
  eqm (v 0) (v 1) (v 4) (v 5);
  eqm (v 0) (v 1) (v 4) (v 8);
  eqm (v 0) (v 1) (v 8) (v 9);
  eqm (v 0) (v 1) (v 9) (v 3);
  eqm (v 0) (v 1) (v 8) (v 7);
  eqm (v 0) (v 1) (v 7) (v 6);
  eqm (v 0) (v 1) (v 9) (v 10);
  eqm (v 0) (v 1) (v 10) (v 11)].
Local Definition cancel_paths W E c ch sh raw bn ph uh dh qh old ac al pre mid lef af wa ad wd :=
  gencoh cancel_paths_parameters
    (cancel_paths_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) (v 20))
    [W; E; c; ch; sh; raw; bn; ph; uh; dh; qh; old; ac; al; pre; mid; lef; af; wa; ad; wd].

Section Upper.
Context (W A N V T E L f b t p h a d s t0 delta coord left : tm).
Local Definition rt := thenm W A N f b.
Local Definition finish := thenm V T E h a.
Local Definition c := thenm W V E t0 finish.
Local Definition cn := thenm N V E t finish.
Local Definition on q := thenm W A E f q.
Local Definition old := thenm A L E d (thenm L T E s a).
Local Definition new := thenm A V E p finish.
Local Definition moved := thenm A N E b cn.
Local Definition carried := thenm W N E rt cn.
Local Definition bx := thenm A N V b t.
Local Definition through := thenm A V E bx finish.
Local Definition backward := glue (mH A E) [moved; through; new]
    [(1, 0, assoc3 A N V E b t finish); (1, 2, post A V E finish bx p delta)] 0 2.
Local Definition ah := thenm A V T p h.
Local Definition dh := thenm A L T d s.
Local Definition ph := thenm A T E ah a.
Local Definition qh := thenm A T E dh a.
Local Definition reverse_source := cylinder_endpoint_chain A E new qh old
    (unary_map_span A E ph new qh (assoc3 A V T E p h a) (post A T E a ah dh coord))
    (assoc3 A L T E d s a).
Local Definition post_h q := thenm W V T q h.
Local Definition x0 := thenm W N V rt t.
Local Definition x1 := thenm W A V f bx.
Local Definition x2 := thenm W A V f p.
Local Definition after_prefix := thenm W A T f ah.
Local Definition after_center := thenm W A T f dh.
Local Definition prefix := chain_three_maps W T (post_h x0) (post_h x1) (post_h x2) after_prefix
    (post W V T h x0 x1 (assoc3 W A N V f b t)) (post W V T h x1 x2 (wh W A V f bx p delta))
    (assoc3 W A V T f p h).
Local Definition normalized := cylinder_endpoint_chain W T (post_h x0) after_prefix (post_h t0) prefix
    (cylinder_endpoint_chain W T after_prefix after_center (post_h t0) (wh W A T f ah dh coord) left).
Local Definition normalized_source :=
    glue (mH W E) [c; thenm W T E (post_h t0) a; thenm W T E (post_h x0) a; thenm W V E x0 finish; carried]
      [(1, 0, assoc3 W V T E t0 h a);
       (2, 1, post W T E a (post_h x0) (post_h t0) normalized);
       (2, 3, assoc3 W V T E x0 h a); (3, 4, assoc3 W N V E rt t finish)] 0 4.
Local Definition actual := four_endpoint_paths W E (on old) (on new) (on moved) carried c
    (wh W A E f new old reverse_source) (wh W A E f moved new backward) (assoc3 W A N E f b cn)
    normalized_source.
Local Definition c_h := thenm W T E (post_h t0) a.
Local Definition d_h := thenm W T E after_center a.
Local Definition expected := glue (mH W E) [c; c_h; d_h; on qh; on old]
    [(1, 0, assoc3 W V T E t0 h a);
     (2, 1, post W T E a after_center (post_h t0) left);
     (2, 3, assoc3 W A T E f dh a);
     (3, 4, wh W A E f qh old (assoc3 A L T E d s a))] 0 4.

Definition chi_triangle_upper_source_type := eqq W E c (on old) actual expected.

Local Definition ph_f := on ph.
Local Definition qh_f := on qh.
Local Definition u_h := thenm W T E after_prefix a.
Local Definition s_h := thenm W T E (post_h x0) a.
Local Definition raw := thenm W V E x0 finish.
Local Definition post_prefix := post W T E a (post_h x0) after_prefix prefix.
Local Definition post_middle := post W T E a after_prefix after_center (wh W A T f ah dh coord).
Local Definition post_left := post W T E a after_center (post_h t0) left.
Local Definition post_all := post W T E a (post_h x0) (post_h t0) normalized.
Local Definition a_c := assoc3 W V T E t0 h a.
Local Definition a_raw := assoc3 W V T E x0 h a.
Local Definition a_roundtrip := assoc3 W N V E rt t finish.
Local Definition a_nested := assoc3 W A N E f b cn.
Local Definition w_backward := wh W A E f moved new backward.
Local Definition w_reverse := wh W A E f new old reverse_source.
Local Definition a_prefix := assoc3 W A T E f ah a.
Local Definition a_center := assoc3 W A T E f dh a.
Local Definition w_prefix := wh W A E f ph new (assoc3 A V T E p h a).
Local Definition w_center := wh W A E f qh old (assoc3 A L T E d s a).
Local Definition three_prefix := chain_three_maps W E raw carried (on moved) (on new) a_roundtrip a_nested w_backward.
Local Definition three_lead := regroup_lead W E c c_h s_h raw a_c post_all a_raw.
Local Definition old_route := chain_three_maps W E c raw (on new) (on old) three_lead three_prefix w_reverse.
Local Definition new_lead :=
  cancellation_lead W E c c_h s_h raw u_h d_h a_c a_raw post_prefix post_middle post_left.
Local Definition new_prefix :=
  cancellation_prefix W E s_h raw (on new) ph_f u_h a_raw post_prefix a_prefix w_prefix.
Local Definition inside_center :=
  glue (mH W E) [ph_f; u_h; d_h; qh_f] [(1, 0, a_prefix); (1, 2, post_middle); (2, 3, a_center)] 0 3.
Local Definition new_center :=
  cancellation_center W E (on new) ph_f u_h d_h qh_f (on old) post_middle a_prefix w_prefix a_center w_center.
Local Definition new_route := chain_three_maps W E c raw (on new) (on old) new_lead new_prefix new_center.
Local Definition route_readout :=
  regroup_paths W E c c_h s_h raw carried (on moved) (on new) (on old) a_c post_all a_raw a_roundtrip a_nested w_backward w_reverse.
Local Definition route_replacement :=
  congruent_paths W E c raw (on new) (on old) three_lead new_lead three_prefix new_prefix w_reverse new_center
    (compare_lead W T E a (post_h x0) after_prefix after_center (post_h t0) c raw
      prefix (wh W A T f ah dh coord) left a_c a_raw)
    (compare_prefix W A N V T E f b t p h a delta)
    (compare_middle W A E f new ph qh old (assoc3 A V T E p h a) (post A T E a ah dh coord)
      (assoc3 A L T E d s a) inside_center (compare_mixed W A T E f ah dh a coord)).
Local Definition route_cancel :=
  cancel_paths W E c c_h s_h raw (on new) ph_f u_h d_h qh_f (on old)
    a_c a_raw post_prefix post_middle post_left a_prefix w_prefix a_center w_center.
Local Definition upper_comparison :=
  PullbackConeComparison.square_chain W E c (on old) actual old_route expected route_readout
    (PullbackConeComparison.square_chain W E c (on old) old_route new_route expected route_replacement route_cancel).
Local Definition regrouping_type := eqq W E c (on old) actual old_route.
Local Definition replacement_type := eqq W E c (on old) old_route new_route.
Local Definition cancellation_type := eqq W E c (on old) new_route expected.
End Upper.

Local Definition upper_parameters :=
  [star; star; star; star; star; star; star;
   mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3); mapT (v 1) (v 3);
   mapT (v 3) (v 4); mapT (v 4) (v 5); mapT (v 1) (v 6); mapT (v 6) (v 4); mapT (v 0) (v 3);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 8) (v 9)) (v 10);
   eqm (v 1) (v 4) (thenm (v 1) (v 3) (v 4) (v 10) (v 11)) (thenm (v 1) (v 6) (v 4) (v 13) (v 14));
   eqm (v 0) (v 4) (thenm (v 0) (v 1) (v 4) (v 7) (thenm (v 1) (v 6) (v 4) (v 13) (v 14)))
     (thenm (v 0) (v 3) (v 4) (v 15) (v 11))].
Local Definition upper_template_type := chi_triangle_upper_source_type
  (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition upper_template := upper_comparison
  (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Lemma upper_context_typed : derivable [] (j_ctx (tel_ctx upper_parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 78 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma upper_regrouping_typed :
  derivable [] (j_tm (tel_ctx upper_parameters) (route_readout (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (regrouping_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  apply (run_at_sound [] 100 110 _ _ upper_context_typed). vm_compute. reflexivity.
Qed.

Local Lemma upper_replacement_typed :
  derivable [] (j_tm (tel_ctx upper_parameters) (route_replacement (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (replacement_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  apply (run_at_sound [] 100 110 _ _ upper_context_typed). vm_compute. reflexivity.
Qed.

Local Lemma upper_cancellation_typed :
  derivable [] (j_tm (tel_ctx upper_parameters) (route_cancel (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (cancellation_type (v 18) (v 17) (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))).
Proof.
  apply (run_at_sound [] 100 110 _ _ upper_context_typed). vm_compute. reflexivity.
Qed.

Local Lemma upper_template_typed :
  derivable [] (j_tm (tel_ctx upper_parameters) upper_template upper_template_type).
Proof.
  assert (registry : definitions_ok []) by constructor.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry upper_regrouping_typed)) as first_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ first_formed) as (path_formed & actual_typed & old_route_typed & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ path_formed) as (maps_formed & start_typed & end_typed & _).
  destruct (Logic.proj1 (maps_formation_iff [] (tel_ctx upper_parameters) [v 18] (v 13)) maps_formed)
    as (_ & E_typed & sources).
  pose proof (Forall_inv sources) as W_typed.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry upper_cancellation_typed)) as last_formed.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ last_formed) as (_ & new_route_typed & expected_typed & _).
  pose proof (PullbackConeComparison.square_chain_typed [] (tel_ctx upper_parameters) (v 18) (v 13) _ _ _ _ _
    _ _ W_typed E_typed start_typed end_typed old_route_typed new_route_typed expected_typed
    upper_replacement_typed upper_cancellation_typed) as last.
  exact (PullbackConeComparison.square_chain_typed [] (tel_ctx upper_parameters) (v 18) (v 13) _ _ _ _ _
    _ _ W_typed E_typed start_typed end_typed actual_typed old_route_typed expected_typed
    upper_regrouping_typed last).
Qed.

Definition chi_triangle_upper_source W A N V T E L f b t p h a d s t0 delta coord left :=
  upper_template[! [left; coord; delta; t0; s; d; a; h; p; t; b; f; L; E; T; V; N; A; W]].

Local Lemma upper_type_instance W A N V T E L f b t p h a d s t0 delta coord left :
  upper_template_type[^ [left; coord; delta; t0; s; d; a; h; p; t; b; f; L; E; T; V; N; A; W]] =
  chi_triangle_upper_source_type W A N V T E L f b t p h a d s t0 delta coord left.
Proof. lazy. reflexivity. Qed.

Theorem chi_triangle_upper_source_typed Sigma Gamma W A N V T E L f b t p h a d s t0 delta coord left :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma A star) -> derivable Sigma (j_tm Gamma N star) ->
  derivable Sigma (j_tm Gamma V star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma L star) ->
  derivable Sigma (j_tm Gamma f (mapT W A)) -> derivable Sigma (j_tm Gamma b (mapT A N)) ->
  derivable Sigma (j_tm Gamma t (mapT N V)) -> derivable Sigma (j_tm Gamma p (mapT A V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma d (mapT A L)) -> derivable Sigma (j_tm Gamma s (mapT L T)) ->
  derivable Sigma (j_tm Gamma t0 (mapT W V)) ->
  derivable Sigma (j_tm Gamma delta (eqm A V (thenm A N V b t) p)) ->
  derivable Sigma (j_tm Gamma coord (eqm A T (thenm A V T p h) (thenm A L T d s))) ->
  derivable Sigma (j_tm Gamma left (eqm W T (thenm W A T f (thenm A L T d s)) (thenm W V T t0 h))) ->
  derivable Sigma (j_tm Gamma (chi_triangle_upper_source W A N V T E L f b t p h a d s t0 delta coord left)
    (chi_triangle_upper_source_type W A N V T E L f b t p h a d s t0 delta coord left)).
Proof.
  intros registry W_type A_type N_type V_type T_type E_type L_type f_type b_type t_type p_type h_type a_type
    d_type s_type t0_type delta_type coord_type left_type.
  set (args := [left; coord; delta; t0; s; d; a; h; p; t; b; f; L; E; T; V; N; A; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx upper_parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ upper_context_typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ upper_template_typed)) as checked.
  unfold args in checked. now rewrite upper_type_instance in checked.
Qed.
