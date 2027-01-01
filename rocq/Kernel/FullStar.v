(* The arrow classifier and chosen arrow of a full carrier over ⋆ (Def 19, §8). *)
From CaTTExp.Kernel Require Export Operations Places.

(* A point of H is a pair of maps a,b from one source and a map of
   their pullback families. The family cell records its total over W. *)
Definition full_star_arrows (X : tm) (F : family) : sg :=
  star_comma_sg false X X F None X F (Some 3).

(* Read a map of pullbacks as a map into the total of El, together
   with its equation over X. *)
Definition full_star_value_from_projections P Q H E X p a g q qa qb square over_g : tm * tm :=
  let wa := thenm P Q H g qa in let w := thenm P Q E g q in
  let qa_to_X := thenm Q H X qa a in
  let q_to_X := thenm Q E X q p in
  let c := glue (H1 P X)
    [thenm P E X w p; thenm P Q X g q_to_X; thenm P Q X g qa_to_X;
     thenm P H X wa a; thenm P H X qb a]
    [(1, 0, assoc P Q E X g q p);
     (1, 2, whisk_eq P Q X g q_to_X qa_to_X square);
     (2, 3, assoc P Q H X g qa a);
     (3, 4, term (postc (Cel (view (eqT (maps [P] H) wa qb)) over_g) X a))]
    0 4 in
  (w, c).

Definition full_star_arrow_value F X H a b g over_g : tm * tm :=
  let E := fam_total F in let p := fam_map F in
  let A := pull_sg E H X p a in let B := pull_sg E H X p b in
  full_star_value_from_projections (gen B 0) (gen A 0) H E X p a g
    (gen A 1) (gen A 2) (gen B 2) (gen A 3) over_g.

Definition full_star_classifier_value (P : sg) (X : tm) (F : family) : tm * tm :=
  let H := gen P in
  let '(a, b) := match family_sign F with
    | Some (Cart, _) => (H 1, H 2)
    | _ => (H 2, H 1)
    end in
  full_star_arrow_value F X (H 0) a b (H 3) (H 4).

(* Prepend d and o_d to the ordered entries of the surrounding signature.
   A successful El lookup always returns Fam with an explicit side. *)
Definition full_star_chosen_arrow (es : list entry) (x : nat) : option (list entry) :=
  match el_of es x with
  | None => None
  | Some F =>
      let X := var x in
      let P := full_star_arrows X F in
      let H := gen P in
      let gap := match family_sign F with Some (_, s) => gap_at s | None => 1 end in
      let A := cell To gap (maps [H 0] X) (H 1) (H 2) in
      let next := record es (field A []) :: es in
      let '(w, c) := full_star_classifier_value (wk_sg 1 P) (wk 1 X) (wk_fam 1 F) in
      let source := hd None (map (shortest next) (inputs (view (pT (cell_transport next))))) in
      Some (over_cell w c [] source :: next)
  end.
