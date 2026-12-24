(* A map of spans induces a map of their comma extensions.
   The two span triangles are inserted at the ends of the directed arrow. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Structures Core.StructureNames Core.FibData Core.Desc Core.Equations Core.Subst.
Import ListNotations.

Section CommaMap.
Context {N : Type} (name_eqb : N -> N -> bool)
  (names_sound : forall a b, name_eqb a b = true -> a = b).

Local Abbreviation K := (head N).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure N).
Local Abbreviation cell := (@rule N).
Local Abbreviation T := (kernel name_eqb names_sound).
Local Abbreviation same := (same_head name_eqb).

Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation W := (v 3).
Local Abbreviation w := (v 4).
Local Abbreviation Bp := (v 5).
Local Abbreviation h := (mp Bp B (v 6)).
Local Abbreviation Ap := (v 7).
Local Abbreviation fp := (v 8).
Local Abbreviation Wp := (v 9).
Local Abbreviation wp := (v 10).
Local Abbreviation a := (mp Ap A (v 11)).
Local Abbreviation b := (mp Wp W (v 12)).
Local Abbreviation left_map := (mp A B f).
Local Abbreviation right_map := (mp W B w).
Local Abbreviation left_map_p := (mp Ap Bp fp).
Local Abbreviation right_map_p := (mp Wp Bp wp).
Local Definition left_triangle := eqn Ap B (tm (cmp left_map_p h)) (tm (cmp a left_map)) (v 13).
Local Definition right_triangle := eqn Wp B (tm (cmp right_map_p h)) (tm (cmp b right_map)) (v 14).

Definition comma_span_map_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; ob 3 1; star; ob 5 1; star; ob 7 5;
    star; ob 9 5; ob 7 0; ob 9 3; eq_ty left_triangle; eq_ty right_triangle].

Local Definition index := sig_ix (ext_sig true (K := K)).
Local Definition source_parameters := [Ap; Bp; fp; Wp; wp].
Local Definition target_parameters := [A; B; f; W; w].
Local Definition U := ext_head st true Ap Bp fp Wp wp.
Local Definition V := ext_head st true A B f W w.
Local Definition source_entry j := at_head st s_gen false 5 j index (subs source_parameters).
Local Definition target_entry j := at_head st s_gen false 5 j index (subs target_parameters).
Local Definition left_leg := mp U Ap (source_entry 6).
Local Definition right_leg := mp U Wp (source_entry 7).
Local Definition cone_left := cmp left_leg a.
Local Definition cone_right := cmp right_leg b.
Local Definition shift_left :=
  path cell (assoc cell left_leg a left_map)
    [pre_ cell left_leg (turn cell left_triangle); turn cell (assoc cell left_leg left_map_p h)].
Local Definition shift_right :=
  path cell (assoc cell right_leg right_map_p h)
    [pre_ cell right_leg right_triangle; turn cell (assoc cell right_leg b right_map)].
Local Definition cone_arrow :=
  let l := lhs shift_left in
  let source_left := tm (cmp left_leg left_map_p) in
  let source_right := tm (cmp right_leg right_map_p) in
  let l' := tm (cmp (cmp left_leg left_map_p) h) in
  let r' := tm (cmp (cmp right_leg right_map_p) h) in
  let r := rhs shift_right in
  let H := hom U B in
  let across := whisker U Bp source_left source_right (source_entry 8) B (tm h) in
  comp2 U B l r' (comp2 U B l l' (arrow_of cell H l l' (pf shift_left)) r' across)
    r (arrow_of cell H r' r (pf shift_right)).
Local Definition map_arguments :=
  subs (target_parameters ++ [U; tm cone_left; tm cone_right; cone_arrow]).

Definition comma_span_map := at_head st s_lift false 5 5 index map_arguments.
Definition comma_span_map_left :=
  usual_lift_cell_at st cell same (@multimap N) false 5 6 index map_arguments.
Definition comma_span_map_right :=
  usual_lift_cell_at st cell same (@multimap N) false 5 7 index map_arguments.

Theorem comma_span_map_ok :
  ok_tm K T comma_span_map_context comma_span_map (hom U V).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem comma_span_map_left_ok :
  ok_tm K T comma_span_map_context comma_span_map_left
    (eqv (hom U A) (tm cone_left) (comp U V comma_span_map A (target_entry 6))).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem comma_span_map_right_ok :
  ok_tm K T comma_span_map_context comma_span_map_right
    (eqv (hom U W) (tm cone_right) (comp U V comma_span_map W (target_entry 7))).
Proof. refine (snd (checks_sound K T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem comma_span_map_at D s :
  ok_sub K T D s comma_span_map_context ->
  (ok_tm K T D (subst_tm comma_span_map s) (subst_ty (hom U V) s) *
   ok_tm K T D (subst_tm comma_span_map_left s)
     (subst_ty (eqv (hom U A) (tm cone_left) (comp U V comma_span_map A (target_entry 6))) s) *
   ok_tm K T D (subst_tm comma_span_map_right s)
     (subst_ty (eqv (hom U W) (tm cone_right) (comp U V comma_span_map W (target_entry 7))) s))%type.
Proof.
  intros args. assert (scope : ctx_in comma_span_map_context = true) by reflexivity.
  repeat split.
  - exact (tm_subst K T _ _ _ args scope _ _ comma_span_map_ok).
  - exact (tm_subst K T _ _ _ args scope _ _ comma_span_map_left_ok).
  - exact (tm_subst K T _ _ _ args scope _ _ comma_span_map_right_ok).
Qed.
Section RestrictSourceFamily.
Local Abbreviation R := (v 4).
Local Abbreviation u := (v 5).
Local Abbreviation test_leg := (v 6).
Local Abbreviation F := (pull st A B f R u).
Local Definition F_A := p_up st A B f R u.
Local Definition F_R := p_down st A B f R u.
Local Definition test_map := cmp (mp W R test_leg) (mp R B u).
Local Definition comparison_left :=
  turn cell (eqn F B (comp F A F_A B f) (comp F R F_R B u) (p_cell st A B f R u)).
Local Definition comparison_right := turn cell (one_l cell test_map).
Local Definition restriction_arguments :=
  subs [A; B; f; W; tm test_map; R; u; F; F_R; W; test_leg;
    F_A; tm (id_ W); pf comparison_left; pf comparison_right].
Definition restricted_comma_context : Ctx K := ctx_of [star; star; ob 0 1; star; star; ob 4 1; ob 3 4].
Definition restricted_comma := ext_head st true F R F_R W test_leg.
Definition original_comma := ext_head st true A B f W (tm test_map).
Local Definition restricted_comma_label :=
  at_head st s_gen false 5 7 index (subs [F; R; F_R; W; test_leg]).
Local Definition original_comma_label :=
  at_head st s_gen false 5 7 index (subs [A; B; f; W; tm test_map]).

Definition restricted_comma_map := subst_tm comma_span_map restriction_arguments.
Definition restricted_comma_map_label := subst_tm comma_span_map_right restriction_arguments.

Local Lemma restriction_arguments_ok :
  ok_sub K T restricted_comma_context restriction_arguments comma_span_map_context.
Proof.
  apply (check_sub_sound K T (check_premises K T 60) (check_premises_sound K T 60)).
  vm_compute. reflexivity.
Qed.

Theorem restricted_comma_map_ok :
  ok_tm K T restricted_comma_context restricted_comma_map
    (hom restricted_comma original_comma).
Proof. exact (fst (fst (comma_span_map_at _ _ restriction_arguments_ok))). Qed.

Theorem restricted_comma_map_label_ok :
  ok_tm K T restricted_comma_context restricted_comma_map_label
    (eqv (hom restricted_comma W)
      (comp restricted_comma W restricted_comma_label W (tm (id_ W)))
      (comp restricted_comma original_comma restricted_comma_map W original_comma_label)).
Proof. exact (snd (comma_span_map_at _ _ restriction_arguments_ok)). Qed.
End RestrictSourceFamily.
End CommaMap.

Print Assumptions comma_span_map_ok.
Print Assumptions comma_span_map_left_ok.
Print Assumptions comma_span_map_right_ok.
Print Assumptions comma_span_map_at.
Print Assumptions restricted_comma_map_ok.
Print Assumptions restricted_comma_map_label_ok.
