(* The two components of the fullness filler over a framed transport comparison (Def 19, §8). *)
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import DependentPairPaths FamilyPairEqualityReadback FullStarDirectedSource FullStarFillers
 RestrictedFamilyPairPath TransportFamilyRestriction TransportSourcePair.

Definition full_star_filler_comparison_from_transport F X H W h a b
    (previous first R : pair) (actual : tm * tm) (g square δ δc κ κc : tm) :=
  let E := fam_total F in let p := fam_map F in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let gd := Pair (pT previous) (pS previous) g square in
  let restricted := restricted_family_pair_path W H E X p a b h (fst_ previous) g (snd_ previous) square δ δc in
  let g0 := restricted_family_map F W H X h a b previous in
  let g1 := restricted_family_map F W H X h a b gd in
  let P := gen (pull_sg E W X p hb) in
  let eqκ := family_pair_complete_readback E W X p ha (P 0) (P 2)
    (fst_ g1) (snd_ g1) (fst_ R) (snd_ R) κ κc in
  let compose (u v w : pair) (l r : tm * tm) : tm * tm :=
    (composed_path (pT R) (fst_ u) (fst_ v) (fst_ w) (fst l) (fst r),
     compose_dependent_comparisons (pT R) (pS R) (fst_ u) (fst_ v) (fst_ w)
       (snd_ u) (snd_ v) (snd_ w) (fst l) (fst r) (snd l) (snd r)) in
  compose first g1 R (compose first g0 g1 actual restricted) eqκ.

Definition full_star_filler_comparison v s G X H W h a b d r g square δ δc κ κc :=
  let F := Fam v s G in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let previous := comma_pair F H X To b a d in
  let first := comma_pair F W X To hb ha (prefix_oriented v s W H X h b a d) in
  let supplied := comma_pair F W X To hb ha r in
  let actual := full_star_transport_source_pair v s G H W X a b d h in
  full_star_filler_comparison_from_transport F X H W h a b previous first supplied actual g square δ δc κ κc.

(* The filler witness using the generators of the chosen filler source. *)
Definition full_star_filler_value v s G X n d δ δc :=
  let X' := wk n X in let G' := map (wk n) G in
  let C := wk_sg n (full_star_arrows X (Fam v s G)) in
  let H := gen C in let Q := gen (wk_sg n (full_star_fillers v s X G)) in
  let '(a,b) := match v with Cart => (H 1,H 2) | Cocart => (H 2,H 1) end in
  let '(g,c) := full_star_classifier_value C X' (Fam v s G') in
  full_star_filler_comparison v s G' X' (H 0) (Q 0) (Q 1) a b d (Q 2) g c δ δc (Q 3) (Q 4).

Lemma full_star_filler_transport_boundaries v s G X n d t :
  let X' := wk n X in let F := Fam v s (map (wk n) G) in
  let H := gen (wk_sg n (full_star_arrows X (Fam v s G))) in
  let Q := gen (wk_sg n (full_star_fillers v s X G)) in
  let W := Q 0 in let h := Q 1 in
  let '(a,b) := match v with Cart => (H 1,H 2) | Cocart => (H 2,H 1) end in
  let ha := thenm W (H 0) X' h a in let hb := thenm W (H 0) X' h b in
  let T := transport 2 F (view (full_star_filler_type v s X G n d)) t in
  let first := comma_pair F W X' To hb ha (prefix_oriented v s W (H 0) X' h b a d) in
  let supplied := comma_pair F W X' To hb ha (Q 2) in
  pT T = eq_fst first supplied /\ pS T = eq_snd_over first supplied.
Proof. destruct v; split; reflexivity. Qed.
