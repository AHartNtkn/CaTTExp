(* A sufficiently large operation identifier cannot occur in bounded syntax. *)
From CaTTExp.Kernel Require Import Syntax Unfolding.
From CaTTExp.Facts Require Import OperationHeadBounds Substitution.

Section Stable.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).

Local Lemma map_head_bounded {X : Type} (bound : X -> nat) (translate : X -> X) xs :
  list_all X (fun x => bound x <= h -> translate x = x) xs ->
  list_head_bound bound xs <= h -> map translate xs = xs.
Proof.
  intros IH. induction IH as [|x fixed xs _ tail]; [reflexivity|].
  intros bound_list. change (Nat.max (bound x) (list_head_bound bound xs) <= h) in bound_list.
  apply Nat.max_lub_iff in bound_list as [head rest].
  cbn [map]. now rewrite (fixed head), (tail rest).
Qed.

Local Lemma faces_head_bounded bs :
  list_all (tm * tm)
    (prod_all tm (fun t => term_head_bound t <= h -> U t = t)
      tm (fun t => term_head_bound t <= h -> U t = t)) bs ->
  list_head_bound (fun p => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) bs <= h ->
  map (fun p => (U (fst p), U (snd p))) bs = bs.
Proof.
  intros IH. induction IH as [|p fixed bs _ tail]; [reflexivity|].
  destruct fixed as [s fixed_s t fixed_t]. intro bound.
  cbn [list_head_bound fold_right fst snd] in bound.
  repeat rewrite Nat.max_lub_iff in bound. destruct bound as [[source target] rest].
  cbn [map fst snd]. now rewrite (fixed_s source), (fixed_t target), (tail rest).
Qed.

Local Ltac split_equal_fields :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
      first [constr_eq lhs rhs; reflexivity |
        lazymatch lhs with
        | ?f ?x => lazymatch rhs with
          | ?g ?y => simple apply (@f_equal2 _ _ _ (fun k z => k z) f g x y);
              [split_equal_fields | idtac]
          end
        end]
  end.

Local Ltac solve_field_bound :=
  first [match goal with |- ?lhs = ?rhs => constr_eq lhs rhs; reflexivity end |
    match goal with
    | fixed : _ -> _ = _ |- _ => simple apply fixed; assumption
    end |
    eapply map_head_bounded; [eassumption|assumption] |
    eapply faces_head_bounded; [eassumption|assumption]].

Local Ltac decompose_bound :=
  repeat match goal with
  | part : Nat.max _ _ <= _ |- _ => apply Nat.max_lub_iff in part as [? ?]
  end.

Local Ltac solve_constructor_bound bounded :=
  cbn [type_head_bound term_head_bound telescope_head_bound signature_head_bound entry_head_bound
    value_head_bound family_head_bound motive_head_bound motive_value_head_bound list_head_bound fold_right] in bounded;
  decompose_bound;
  split_equal_fields; solve_field_bound.

Lemma unfold_head_bounded_syntax :
  (forall A, type_head_bound A <= h -> T A = A) /\
  (forall t, term_head_bound t <= h -> U t = t) /\
  (forall E, telescope_head_bound E <= h -> unfold_tel h b E = E) /\
  (forall P, signature_head_bound P <= h -> unfold_sg h b P = P) /\
  (forall e, entry_head_bound e <= h -> unfold_entry h b e = e) /\
  (forall w, value_head_bound w <= h -> unfold_value h b w = w) /\
  (forall F, family_head_bound F <= h -> unfold_fam h b F = F) /\
  (forall M, motive_head_bound M <= h -> unfold_motive h b M = M) /\
  (forall w, motive_value_head_bound w <= h -> unfold_motive_value h b w = w).
Proof.
  apply syntax_ind.
  - reflexivity.
  - intros Xs HXs Z HZ bounded.
    change (
      maps (map U Xs) (U Z) =
      maps Xs Z).
    solve_constructor_bound bounded.
  - intros k gap A HA t Ht u Hu bounded.
    change (
      cell k gap (T A) (U t) (U u) =
      cell k gap A t u).
    solve_constructor_bound bounded.
  - reflexivity.
  - intros D HD A HA s Hs bounded.
    change (
      coh (map T D) (T A) (map U s) =
      coh D A s).
    solve_constructor_bound bounded.
  - intros i args at_args bounded.
    change ((if i =? h then sub (opaque_argument (map U args)) b else op i (map U args)) =
      op i args).
    change (Nat.max (S i) (list_head_bound term_head_bound args) <= h) in bounded.
    apply Nat.max_lub_iff in bounded as [below args_bound].
    assert (different : (i =? h) = false) by (apply Nat.eqb_neq; lia).
    rewrite different, (map_head_bounded term_head_bound U args at_args args_bound).
    reflexivity.
  - intros M HM C HC p Hp s Hs bounded.
    change (
      con (unfold_motive h b M) (T C) (U p) (map U s) =
      con M C p s).
    solve_constructor_bound bounded.
  - intros M HM C HC p Hp bounded.
    change (
      conb (unfold_motive h b M) (T C) (U p) =
      conb M C p).
    solve_constructor_bound bounded.
  - intros d gap A HA x Hx y Hy t Ht s Hs s' Hs' l Hl r Hr bounded.
    change (
      inv d gap (T A) (U x) (U y) (U t) (U s) (U s') (U l) (U r) =
      inv d gap A x y t s s' l r).
    solve_constructor_bound bounded.
  - intros P HP i bounded.
    change (
      gen (unfold_sg h b P) i =
      gen P i).
    solve_constructor_bound bounded.
  - intros P HP s Hs i bounded.
    change (
      lft (unfold_sg h b P) (map U s) i =
      lft P s i).
    solve_constructor_bound bounded.
  - intros Xs HXs Ys HYs A HA bs Hbs p Hp q Hq r Hr i bounded.
    change (
      arr (map U Xs) (map U Ys) (U A) (map (fun p => (U (fst p), U (snd p))) bs) (U p) (U q)
        (U r) i =
      arr Xs Ys A bs p q r i).
    solve_constructor_bound bounded.
  - intros d A HA C HC Ws HWs t Ht i bounded.
    change (
      res d (U A) (U C) (map U Ws) (U t) i =
      res d A C Ws t i).
    solve_constructor_bound bounded.
  - intros d gap A HA u Hu bounded.
    change (
      ePt d gap (T A) (U u) =
      ePt d gap A u).
    solve_constructor_bound bounded.
  - intros P HP s Hs bounded.
    change (
      eLift (unfold_sg h b P) (map U s) =
      eLift P s).
    solve_constructor_bound bounded.
  - intros P HP s Hs bounded.
    change (
      eMor (unfold_sg h b P) (map U s) =
      eMor P s).
    solve_constructor_bound bounded.
  - intros Xs HXs Ys HYs A HA bs Hbs p Hp q Hq r Hr bounded.
    change (
      eArr (map U Xs) (map U Ys) (U A) (map (fun p => (U (fst p), U (snd p))) bs) (U p) (U q)
        (U r) =
      eArr Xs Ys A bs p q r).
    solve_constructor_bound bounded.
  - intros d A HA C HC Ws HWs t Ht bounded.
    change (
      eRes d (U A) (U C) (map U Ws) (U t) =
      eRes d A C Ws t).
    solve_constructor_bound bounded.
  - intros d es Hes bounded.
    change (
      Sg d (map (unfold_entry h b) es) =
      Sg d es).
    solve_constructor_bound bounded.
  - reflexivity.
  - intros B HB bounded.
    change (
      proj (U B) =
      proj B).
    solve_constructor_bound bounded.
  - reflexivity.
  - intros A HA r bounded.
    change (
      field (T A) r =
      field A r).
    solve_constructor_bound bounded.
  - intros w Hw bounded.
    change (
      over (U w) =
      over w).
    solve_constructor_bound bounded.
  - intros w Hw r bounded.
    change (
      over_value (unfold_value h b w) r =
      over_value w r).
    solve_constructor_bound bounded.
  - intros w Hw c Hc i Hi r bounded.
    change (
      over_cell (U w) (U c) (map U i) r =
      over_cell w c i r).
    solve_constructor_bound bounded.
  - intros k F HF G HG r bs Hbs bounded.
    change (
      star_cell k (unfold_value h b F) (unfold_value h b G) r
        (map (fun p => (U (fst p), U (snd p))) bs) =
      star_cell k F G r bs).
    solve_constructor_bound bounded.
  - intros w Hw r bounded.
    change (
      over_value_first (unfold_value h b w) r =
      over_value_first w r).
    solve_constructor_bound bounded.
  - intros w Hw r bounded.
    change (
      over_cell_first (U w) r =
      over_cell_first w r).
    solve_constructor_bound bounded.
  - intros F HF G HG r bs Hbs bounded.
    change (
      star_cell_first (unfold_value h b F) (unfold_value h b G) r
        (map (fun p => (U (fst p), U (snd p))) bs) =
      star_cell_first F G r bs).
    solve_constructor_bound bounded.
  - intros X HX t Ht N HN F HF bounded.
    change (
      pulled (U X) (U t) (U N) (unfold_fam h b F) =
      pulled X t N F).
    solve_constructor_bound bounded.
  - intros N HN F HF bounded.
    change (
      itself (U N) (unfold_fam h b F) =
      itself N F).
    solve_constructor_bound bounded.
  - intros Z HZ P HP bounded.
    change (
      structure (U Z) (unfold_sg h b P) =
      structure Z P).
    solve_constructor_bound bounded.
  - intros v side G HG bounded.
    change (
      Fam v side (map U G) =
      Fam v side G).
    solve_constructor_bound bounded.
  - intros w Hw bounded.
    change (
      Val (unfold_value h b w) =
      Val w).
    solve_constructor_bound bounded.
  - intros E HE bounded.
    change (
      ordinary_motive (unfold_tel h b E) =
      ordinary_motive E).
    solve_constructor_bound bounded.
  - intros P HP sigma Hsigma sources Hsources variance F HF G HG bounded.
    change (
      family_motive (unfold_sg h b P) (map U sigma) (map U sources) variance
        (unfold_motive_value h b F) (unfold_motive_value h b G) =
      family_motive P sigma sources variance F G).
    solve_constructor_bound bounded.
  - intros w Hw bounded.
    change (
      motive_direct (unfold_value h b w) =
      motive_direct w).
    solve_constructor_bound bounded.
  - intros w Hw f Hf bounded.
    change (
      motive_after (unfold_value h b w) (U f) =
      motive_after w f).
    solve_constructor_bound bounded.
Qed.

Lemma unfold_type_head_bounded A : type_head_bound A <= h -> T A = A.
Proof. exact (Logic.proj1 unfold_head_bounded_syntax A). Qed.

Lemma unfold_context_head_bounded D : context_head_bound D <= h -> unfold_ctx h b D = D.
Proof.
  induction D as [|A D IH]; [reflexivity|].
  change (Nat.max (type_head_bound A) (context_head_bound D) <= h ->
    T A :: unfold_ctx h b D = A :: D).
  rewrite Nat.max_lub_iff. intros [head tail].
  now rewrite unfold_type_head_bounded, IH.
Qed.
End Stable.
