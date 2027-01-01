(* Read the pullback square compatibility as the square used to rebase
   the cartesian transport arrow. *)
From CaTTExp.Facts Require Import PullbackPairProjection TransportSourcePullback.
From CaTTExp.Facts Require Import TransportDirectedCoherences.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport PullbackSquareProjectionCompatibility PullbackSquarePastingLaws.
Local Abbreviation v := var.


Local Definition chain := PullbackSquarePastingLaws.chain.
Local Definition post W E X p e e' s :=
  term (postc (Cel (view (eqm W E e e')) s) X p).

Definition source_square_total_beta W P E X k e e' p beta_e :=
  let left := thenm W P X k (thenm P E X e p) in
  let mid := thenm W E X (thenm W P E k e) p in
  let right := thenm W E X e' p in
  glue (H1 W X) [left; mid; right]
    [(0, 1, assoc W P E X k e p); (1, 2, post W E X p (thenm W P E k e) e' beta_e)] 0 2.

Local Definition projection_data W P E S_ X k e d p b square q e' sq' beta_e beta_d :=
  let z := thenm P E X e p in let v := thenm P S_ X d b in
  let z' := thenm W E X e' p in let v' := thenm W S_ X q b in
  let ze := thenm W E X (thenm W P E k e) p in
  let vd := thenm W S_ X (thenm W P S_ k d) b in
  let kz := thenm W P X k z in let kv := thenm W P X k v in
  let ke := assoc3 W P E X k e p in
  let kd := assoc3 W P S_ X k d b in
  let l := post W E X p (thenm W P E k e) e' beta_e in
  let r := post W S_ X b (thenm W P S_ k d) q beta_d in
  let base := wh W P X k z v square in
  pasted_square_cancellation_type W X ze vd kz kv z' v' ke kd l r sq' base.

Local Definition square_type W P E S_ X k e d p b square q e' sq' beta_e beta_d :=
  let z := thenm P E X e p in
  let z' := thenm W E X e' p in let v' := thenm W S_ X q b in
  let β := source_square_total_beta W P E X k e e' p beta_e in
  eqq W X z' v' (changed_source_square W P S_ X k d b z square q beta_d z' β) sq'.

Local Definition parameters :=
  let v := var in
  [star; star; star; star; star;
   maps [v 0] (v 1); maps [v 1] (v 2); maps [v 1] (v 3);
   maps [v 2] (v 4); maps [v 3] (v 4);
   eqm (v 1) (v 4) (thenm (v 1) (v 2) (v 4) (v 6) (v 8)) (thenm (v 1) (v 3) (v 4) (v 7) (v 9));
   maps [v 0] (v 3); maps [v 0] (v 2);
   eqm (v 0) (v 4) (thenm (v 0) (v 2) (v 4) (v 12) (v 8)) (thenm (v 0) (v 3) (v 4) (v 11) (v 9));
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 5) (v 6)) (v 12);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 5) (v 7)) (v 11);
   projection_data (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
     (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15)].

Local Definition cancel_whisker W X a b c l z :=
  let v := var in
  let Δ := [star; star; maps [v 0] (v 1); maps [v 0] (v 1); maps [v 0] (v 1);
    eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4)] in
  let back := reverse_map_equality (v 0) (v 1) (v 2) (v 3) (v 5) in
  let first := chain (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) in
  gencoh Δ (eqq (v 0) (v 1) (v 3) (v 4)
    (chain (v 0) (v 1) (v 3) (v 2) (v 4) back first) (v 6))
    [W; X; a; b; c; l; z].

Local Definition start_shape W X L A B R C D ka kb l r w kb_inv :=
  let square := three (mH W X) L A B R ka w kb in
  let left_route := chain W X L R D square r in
  let end_path := glue (mH W X) [B; R; D] [(0, 1, kb_inv); (1, 2, r)] 0 2 in
  let begin_path := glue (mH W X) [A; L; C] [(0, 1, reverse_map_equality W X L A ka); (1, 2, l)] 0 2 in
  let staged := glue (mH W X) [C; A; B; D]
    [(1, 0, begin_path); (1, 2, w); (2, 3, end_path)] 0 3 in
  let transported := chain W X C L D (reverse_map_equality W X L C l) left_route in
  eqq W X C D staged transported.

Local Definition start_normalize W X L A B R C D ka kb l r w kb_inv comp :=
  let v := var in
  let Δ := [star; star; maps [v 0] (v 1); maps [v 0] (v 1); maps [v 0] (v 1);
    maps [v 0] (v 1); maps [v 0] (v 1); maps [v 0] (v 1);
    eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 5) (v 4);
    eqm (v 0) (v 1) (v 2) (v 6); eqm (v 0) (v 1) (v 5) (v 7);
    eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 4) (v 5);
    eqq (v 0) (v 1) (v 4) (v 5) (v 13) (reverse_map_equality (v 0) (v 1) (v 5) (v 4) (v 9))] in
  gencoh Δ (start_shape (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)) [W; X; L; A; B; R; C; D; ka; kb; l; r; w; kb_inv; comp].

Local Definition assoc_orientation W P R X k u p :=
  let v := var in
  let Δ := [star; star; star; star; maps [v 0] (v 1); maps [v 1] (v 2); maps [v 2] (v 3)] in
  let flat := thenm (v 0) (v 2) (v 3) (thenm (v 0) (v 1) (v 2) (v 4) (v 5)) (v 6) in
  let nested := thenm (v 0) (v 1) (v 3) (v 4) (thenm (v 1) (v 2) (v 3) (v 5) (v 6)) in
  gencoh Δ (eqq (v 0) (v 3) nested flat
    (assoc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
    (reverse_map_equality (v 0) (v 3) flat nested (assoc3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))))
    [W; P; R; X; k; u; p].

Local Definition reverse_assoc_compare W P E X k e p z' l :=
  let z := thenm P E X e p in
  let kz := thenm W P X k z in
  let ze := thenm W E X (thenm W P E k e) p in
  let ka := assoc3 W P E X k e p in
  let direct := assoc W P E X k e p in
  let back := reverse_map_equality W X ze kz ka in
  projected_congruence (eqm W X kz ze) (eqm W X kz z') direct
    (glue (H1 (wk 1 W) (wk 1 X)) [wk 1 kz; wk 1 ze; wk 1 z']
      [(0, 1, var 0); (1, 2, wk 1 l)] 0 2)
    back (assoc_orientation W P E X k e p).

Definition source_square_compatibility W P E S_ X k e d p b square q e' sq' beta_e beta_d κ :=
  let Z := thenm P E X e p in let V := thenm P S_ X d b in
  let z' := thenm W E X e' p in let v' := thenm W S_ X q b in
  let ze := thenm W E X (thenm W P E k e) p in
  let vd := thenm W S_ X (thenm W P S_ k d) b in
  let kz := thenm W P X k Z in let kv := thenm W P X k V in
  let ka := assoc3 W P E X k e p in
  let kd := assoc3 W P S_ X k d b in
  let l := post W E X p (thenm W P E k e) e' beta_e in
  let r := post W S_ X b (thenm W P S_ k d) q beta_d in
  let base := wh W P X k Z V square in
  let outer := three (mH W X) ze kz kv vd ka base kd in
  let left := chain W X ze z' v' l sq' in
  let right := chain W X ze vd v' outer r in
  let back := reverse_map_equality W X ze z' l in
  let at_κ := projected_congruence (eqm W X ze v') (eqm W X z' v') left
    (chain (wk 1 W) (wk 1 X) (wk 1 z') (wk 1 ze) (wk 1 v') (wk 1 back) (var 0))
    right κ in
  let old_beta := source_square_total_beta W P E X k e e' p beta_e in
  let standardized := glue (H1 W X) [kz; ze; z'] [(0, 1, reverse_map_equality W X ze kz ka); (1, 2, l)] 0 2 in
  let norm := reverse_assoc_compare W P E X k e p z' l in
  let rβ := TransportDirectedCoherences.base_end W P S_ X k d q beta_d b in
  let lhs := changed_source_square W P S_ X k d b Z square q beta_d z' old_beta in
  let m1 := changed_source_square W P S_ X k d b Z square q beta_d z' standardized in
  let change_l := projected_congruence (eqm W X kz z') (eqm W X z' v') old_beta
    (glue (H1 (wk 1 W) (wk 1 X)) [wk 1 z'; wk 1 kz; wk 1 kv; wk 1 v']
      [(1, 0, var 0); (1, 2, wk 1 base); (2, 3, wk 1 rβ)] 0 3) standardized norm in
  let m2 := chain W X z' ze v' back right in
  let m3 := chain W X z' ze v' back left in
  glue (view (eqm W X z' v')) [lhs; m1; m2; m3; sq']
    [(0, 1, change_l); (1, 2, start_normalize W X ze kz kv vd z' v' ka kd l r base (assoc W P S_ X k d b) (assoc_orientation W P S_ X k d b));
     (3, 2, at_κ); (3, 4, cancel_whisker W X ze z' v' l sq')] 0 4.
