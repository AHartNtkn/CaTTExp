(* The raw opaque expansion is natural for both renaming and substitution. *)
From CaTTExp.Kernel Require Import Core Unfolding.
From CaTTExp.Facts Require Import Substitution.

Section Unfolding.
Context (h : nat) (b : tm).
Local Abbreviation U := (unfold_tm h b).
Local Abbreviation T := (unfold_ty h b).
Local Abbreviation E := (unfold_entry h b).
Local Abbreviation Sg' := (unfold_sg h b).

Lemma unfold_entry_size e : entry_size (E e) = entry_size e.
Proof. destruct e; try reflexivity. destruct k, bs; reflexivity. Qed.

Lemma unfold_mor_size e : mor_size (E e) = mor_size e.
Proof. destruct e; reflexivity. Qed.

Lemma unfold_total es measure :
  (forall e, measure (E e) = measure e) ->
  total measure (map E es) = total measure es.
Proof.
  intros stable. induction es as [|e es IH]; [reflexivity|].
  cbn [map total]. now rewrite stable, IH.
Qed.

Lemma unfold_sg_size P : sg_size (Sg' P) = sg_size P.
Proof. destruct P. apply unfold_total, unfold_entry_size. Qed.

Lemma unfold_sg_mor P : sg_mor (Sg' P) = sg_mor P.
Proof. destruct P. apply unfold_total, unfold_mor_size. Qed.

Lemma unfold_motive_tel M :
  motive_tel (unfold_motive h b M) = unfold_tel h b (motive_tel M).
Proof. destruct M; reflexivity. Qed.

Lemma unfold_tel_size X : tel_size (unfold_tel h b X) = tel_size X.
Proof.
  destruct X; cbn [unfold_tel tel_size]; try reflexivity.
  - apply unfold_sg_mor.
  - now rewrite unfold_sg_size, unfold_sg_mor.
Qed.

Lemma unfold_motive_size M :
  tel_size (motive_tel (unfold_motive h b M)) = tel_size (motive_tel M).
Proof. rewrite unfold_motive_tel. apply unfold_tel_size. Qed.

Lemma opaque_argument_map (action : tm -> tm) s i :
  action top = top ->
  action (opaque_argument s i) = opaque_argument (map action s) i.
Proof.
  intros closed. unfold opaque_argument.
  induction s as [|t s IH] in i |- *; destruct i; cbn; auto.
Qed.

Section Traverse.
Context {V : Type} (v : V -> nat -> tm) (up : nat -> V -> V).
Context (compatible : V -> V -> Prop).
Context (variable : forall f g, compatible f g -> forall i, U (v f i) = v g i).
Context (under : forall n f g, compatible f g -> compatible (up n f) (up n g)).
Context (expand : forall g s,
  tr_tm V v up g (sub (opaque_argument s) b) =
  sub (opaque_argument (map (tr_tm V v up g) s)) b).

Local Abbreviation R := (tr_tm V v up).
Local Abbreviation RT := (tr_ty V v up).
Local Abbreviation RE := (tr_entry V v up).
Local Abbreviation RP := (tr_sg V v up).

Local Lemma unfold_map_traversal f g ts :
  compatible f g ->
  list_all tm (fun t => forall f g, compatible f g -> U (R f t) = R g (U t)) ts ->
  map U (map (R f) ts) = map (R g) (map U ts).
Proof.
  intros agree IH. induction IH as [|t t_IH ts _ ts_IH]; [reflexivity|].
  cbn [map]. now rewrite (t_IH f g agree), ts_IH.
Qed.

Local Lemma unfold_pairs_traversal f g bs :
  compatible f g ->
  list_all (tm * tm)
    (prod_all tm
      (fun t => forall f g, compatible f g -> U (R f t) = R g (U t)) tm
      (fun t => forall f g, compatible f g -> U (R f t) = R g (U t))) bs ->
  map (fun p => (U (fst p), U (snd p))) (map (fun p => (R f (fst p), R f (snd p))) bs) =
  map (fun p => (R g (fst p), R g (snd p))) (map (fun p => (U (fst p), U (snd p))) bs).
Proof.
  intros agree IH. induction IH as [|p p_IH bs _ bs_IH]; [reflexivity|].
  destruct p_IH as [t t_IH u u_IH]. cbn [map fst snd]. now rewrite (t_IH f g agree), (u_IH f g agree), bs_IH.
Qed.

Local Lemma unfold_entries_traversal f g es :
  compatible f g ->
  list_all entry (fun e => forall f g, compatible f g -> E (RE f e) = RE g (E e)) es ->
  map E (entries (RP f (Sg First es))) = entries (RP g (Sg First (map E es))).
Proof.
  intros agree IH. induction IH as [|e e_IH es _ es_IH]; [reflexivity|].
  change (E (RE (up (total entry_size es) f) e) :: map E (entries (RP f (Sg First es))) =
    RE (up (total entry_size (map E es)) g) (E e) :: entries (RP g (Sg First (map E es)))).
  rewrite (unfold_total es entry_size unfold_entry_size), es_IH.
  now rewrite (e_IH _ _ (under _ _ _ agree)).
Qed.

Local Ltac constructor_arguments :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
      first [constr_eq lhs rhs; reflexivity |
        lazymatch lhs with
        | ?f ?x => lazymatch rhs with
          | ?g ?y =>
              simple apply (@f_equal2 _ _ _ (fun h z => h z) f g x y);
              [constructor_arguments | idtac]
          end
        end]
  end.

Local Ltac solve_fields :=
  constructor_arguments; solve [
    match goal with |- ?x = ?y => constr_eq x y; reflexivity end |
    match goal with
    | IH : forall f g, compatible f g -> _ = _ |- _ =>
        simple apply IH; first [assumption | apply under; assumption]
    end |
    eapply unfold_map_traversal; [solve [assumption | apply under; assumption]|eassumption] |
    eapply unfold_pairs_traversal; [solve [assumption | apply under; assumption]|eassumption]].

Lemma unfold_traversal :
  (forall A f g, compatible f g -> T (RT f A) = RT g (T A)) /\
  (forall t f g, compatible f g -> U (R f t) = R g (U t)) /\
  (forall X f g, compatible f g ->
    unfold_tel h b (tr_tel V v up f X) = tr_tel V v up g (unfold_tel h b X)) /\
  (forall P f g, compatible f g -> Sg' (RP f P) = RP g (Sg' P)) /\
  (forall e f g, compatible f g -> E (RE f e) = RE g (E e)) /\
  (forall w f g, compatible f g ->
    unfold_value h b (tr_value V v up f w) = tr_value V v up g (unfold_value h b w)) /\
  (forall F f g, compatible f g ->
    unfold_fam h b (tr_fam V v up f F) = tr_fam V v up g (unfold_fam h b F)) /\
  (forall M f g, compatible f g ->
    unfold_motive h b (tr_motive V v up f M) = tr_motive V v up g (unfold_motive h b M)) /\
  (forall w f g, compatible f g ->
    unfold_motive_value h b (tr_motive_value V v up f w) =
    tr_motive_value V v up g (unfold_motive_value h b w)).
Proof.
  apply syntax_ind.
  - reflexivity.
  - intros Xs HXs Z HZ f g agree.
    change (
      maps (map U (map (R f) Xs)) (U (R f Z)) =
      maps (map (R g) (map U Xs)) (R g (U Z))).
    solve_fields.
  - intros k gap A HA t Ht u Hu f g agree.
    change (
      cell k gap (T (RT f A)) (U (R f t)) (U (R f u)) =
      cell k gap (RT g (T A)) (R g (U t)) (R g (U u))).
    solve_fields.
  - intros i f g agree. exact (variable f g agree i).
  - intros D _ A _ s Hs f g agree.
    change (
      coh (map T D) (T A) (map U (map (R f) s)) =
      coh (map T D) (T A) (map (R g) (map U s))).
    solve_fields.
  - intros i s at_s f g agree.
    change ((if i =? h then sub (opaque_argument (map U (map (R f) s))) b
             else op i (map U (map (R f) s))) =
      R g (if i =? h then sub (opaque_argument (map U s)) b else op i (map U s))).
    destruct (i =? h).
    + now rewrite expand, (unfold_map_traversal f g s agree at_s).
    + change (op i (map U (map (R f) s)) = op i (map (R g) (map U s))).
      now rewrite (unfold_map_traversal f g s agree at_s).
  - intros M HM C HC p Hp e He f g agree.
    change (
      con (unfold_motive h b (tr_motive V v up f M)) (T (RT (up (tel_size (motive_tel M)) f) C))
        (U (R f p)) (map U (map (R f) e)) =
      con (tr_motive V v up g (unfold_motive h b M))
        (RT (up (tel_size (motive_tel (unfold_motive h b M))) g) (T C)) (R g (U p))
        (map (R g) (map U e))).
    rewrite unfold_motive_size.
    solve_fields.
  - intros M HM C HC p Hp f g agree.
    change (
      conb (unfold_motive h b (tr_motive V v up f M))
        (T (RT (up (tel_size (motive_tel M)) f) C)) (U (R f p)) =
      conb (tr_motive V v up g (unfold_motive h b M))
        (RT (up (tel_size (motive_tel (unfold_motive h b M))) g) (T C)) (R g (U p))).
    rewrite unfold_motive_size.
    solve_fields.
  - intros d gap A HA x Hx y Hy t Ht s Hs s' Hs' l Hl r Hr f g agree.
    change (
      inv d gap (T (RT f A)) (U (R f x)) (U (R f y)) (U (R f t)) (U (R f s)) (U (R f s'))
        (U (R f l)) (U (R f r)) =
      inv d gap (RT g (T A)) (R g (U x)) (R g (U y)) (R g (U t)) (R g (U s)) (R g (U s'))
        (R g (U l)) (R g (U r))).
    solve_fields.
  - intros P HP i f g agree.
    change (
      gen (Sg' (RP f P)) i =
      gen (RP g (Sg' P)) i).
    solve_fields.
  - intros P HP s Hs i f g agree.
    change (
      lft (Sg' (RP f P)) (map U (map (R f) s)) i =
      lft (RP g (Sg' P)) (map (R g) (map U s)) i).
    solve_fields.
  - intros Xs HXs Ys HYs A HA bs Hbs p Hp q Hq r Hr i f g agree.
    change (
      arr (map U (map (R f) Xs)) (map U (map (R f) Ys)) (U (R f A))
        (map (fun p => (U (fst p), U (snd p))) (map (fun p => (R f (fst p), R f (snd p))) bs))
        (U (R f p)) (U (R f q)) (U (R f r)) i =
      arr (map (R g) (map U Xs)) (map (R g) (map U Ys)) (R g (U A))
        (map (fun p => (R g (fst p), R g (snd p))) (map (fun p => (U (fst p), U (snd p))) bs))
        (R g (U p)) (R g (U q)) (R g (U r)) i).
    solve_fields.
  - intros d A HA C HC Ws HWs t Ht i f g agree.
    change (
      res d (U (R f A)) (U (R f C)) (map U (map (R f) Ws)) (U (R f t)) i =
      res d (R g (U A)) (R g (U C)) (map (R g) (map U Ws)) (R g (U t)) i).
    solve_fields.
  - intros d gap A HA u Hu f g agree.
    change (
      ePt d gap (T (RT f A)) (U (R f u)) =
      ePt d gap (RT g (T A)) (R g (U u))).
    solve_fields.
  - intros P HP s Hs f g agree.
    change (
      eLift (Sg' (RP f P)) (map U (map (R f) s)) =
      eLift (RP g (Sg' P)) (map (R g) (map U s))).
    solve_fields.
  - intros P HP s Hs f g agree.
    change (
      eMor (Sg' (RP f P)) (map U (map (R f) s)) =
      eMor (RP g (Sg' P)) (map (R g) (map U s))).
    solve_fields.
  - intros Xs HXs Ys HYs A HA bs Hbs p Hp q Hq r Hr f g agree.
    change (
      eArr (map U (map (R f) Xs)) (map U (map (R f) Ys)) (U (R f A))
        (map (fun p => (U (fst p), U (snd p))) (map (fun p => (R f (fst p), R f (snd p))) bs))
        (U (R f p)) (U (R f q)) (U (R f r)) =
      eArr (map (R g) (map U Xs)) (map (R g) (map U Ys)) (R g (U A))
        (map (fun p => (R g (fst p), R g (snd p))) (map (fun p => (U (fst p), U (snd p))) bs))
        (R g (U p)) (R g (U q)) (R g (U r))).
    solve_fields.
  - intros d A HA C HC Ws HWs t Ht f g agree.
    change (
      eRes d (U (R f A)) (U (R f C)) (map U (map (R f) Ws)) (U (R f t)) =
      eRes d (R g (U A)) (R g (U C)) (map (R g) (map U Ws)) (R g (U t))).
    solve_fields.
  - intros d es at_es f g agree.
    change (Sg d (map E (entries (RP f (Sg First es)))) =
      Sg d (entries (RP g (Sg First (map E es))))).
    now rewrite (unfold_entries_traversal f g es agree at_es).
  - reflexivity.
  - intros B HB f g agree.
    change (
      proj (U (R f B)) =
      proj (R g (U B))).
    solve_fields.
  - reflexivity.
  - intros A HA r f g agree.
    change (
      field (T (RT f A)) r =
      field (RT g (T A)) r).
    solve_fields.
  - intros w Hw f g agree.
    change (
      over (U (R f w)) =
      over (R g (U w))).
    solve_fields.
  - intros w Hw r f g agree.
    change (
      over_value (unfold_value h b (tr_value V v up f w)) r =
      over_value (tr_value V v up g (unfold_value h b w)) r).
    solve_fields.
  - intros w Hw c Hc i Hi r f g agree.
    change (
      over_cell (U (R f w)) (U (R f c)) (map U (map (R f) i)) r =
      over_cell (R g (U w)) (R g (U c)) (map (R g) (map U i)) r).
    solve_fields.
  - intros k F HF G HG r bs Hbs f g agree.
    change (
      star_cell k (unfold_value h b (tr_value V v up f F))
        (unfold_value h b (tr_value V v up f G)) r
        (map (fun p => (U (fst p), U (snd p))) (map (fun p => (R f (fst p), R f (snd p))) bs)) =
      star_cell k (tr_value V v up g (unfold_value h b F))
        (tr_value V v up g (unfold_value h b G)) r
        (map (fun p => (R g (fst p), R g (snd p))) (map (fun p => (U (fst p), U (snd p))) bs))).
    solve_fields.
  - intros w Hw r f g agree.
    change (
      over_value_first (unfold_value h b (tr_value V v up f w)) r =
      over_value_first (tr_value V v up g (unfold_value h b w)) r).
    solve_fields.
  - intros w Hw r f g agree.
    change (
      over_cell_first (U (R f w)) r =
      over_cell_first (R g (U w)) r).
    solve_fields.
  - intros F HF G HG r bs Hbs f g agree.
    change (
      star_cell_first (unfold_value h b (tr_value V v up f F))
        (unfold_value h b (tr_value V v up f G)) r
        (map (fun p => (U (fst p), U (snd p))) (map (fun p => (R f (fst p), R f (snd p))) bs)) =
      star_cell_first (tr_value V v up g (unfold_value h b F))
        (tr_value V v up g (unfold_value h b G)) r
        (map (fun p => (R g (fst p), R g (snd p))) (map (fun p => (U (fst p), U (snd p))) bs))).
    solve_fields.
  - intros X HX t Ht N HN F HF f g agree.
    change (
      pulled (U (R f X)) (U (R f t)) (U (R f N)) (unfold_fam h b (tr_fam V v up f F)) =
      pulled (R g (U X)) (R g (U t)) (R g (U N)) (tr_fam V v up g (unfold_fam h b F))).
    solve_fields.
  - intros N HN F HF f g agree.
    change (
      itself (U (R f N)) (unfold_fam h b (tr_fam V v up f F)) =
      itself (R g (U N)) (tr_fam V v up g (unfold_fam h b F))).
    solve_fields.
  - intros Z HZ P HP f g agree.
    change (
      structure (U (R f Z)) (Sg' (RP f P)) =
      structure (R g (U Z)) (RP g (Sg' P))).
    solve_fields.
  - intros s o G HG f g agree.
    change (
      Fam s o (map U (map (R f) G)) =
      Fam s o (map (R g) (map U G))).
    solve_fields.
  - intros w Hw f g agree.
    change (
      Val (unfold_value h b (tr_value V v up f w)) =
      Val (tr_value V v up g (unfold_value h b w))).
    solve_fields.
  - intros X HX f g agree.
    change (
      ordinary_motive (unfold_tel h b (tr_tel V v up f X)) =
      ordinary_motive (tr_tel V v up g (unfold_tel h b X))).
    solve_fields.
  - intros P HP sigma Hsigma sources Hsources variance F HF G HG f g agree.
    change (
      family_motive (Sg' (RP f P)) (map U (map (R f) sigma))
        (map U (map (R (up (sg_size P + sg_mor P) f)) sources)) variance
        (unfold_motive_value h b (tr_motive_value V v up (up (sg_size P + sg_mor P) f) F))
        (unfold_motive_value h b (tr_motive_value V v up (up (sg_size P + sg_mor P) f) G)) =
      family_motive (RP g (Sg' P)) (map (R g) (map U sigma))
        (map (R (up (sg_size (Sg' P) + sg_mor (Sg' P)) g)) (map U sources)) variance
        (tr_motive_value V v up (up (sg_size (Sg' P) + sg_mor (Sg' P)) g) (unfold_motive_value h b F))
        (tr_motive_value V v up (up (sg_size (Sg' P) + sg_mor (Sg' P)) g) (unfold_motive_value h b G))).
    rewrite unfold_sg_size, unfold_sg_mor.
    solve_fields.
  - intros w Hw f g agree.
    change (
      motive_direct (unfold_value h b (tr_value V v up f w)) =
      motive_direct (tr_value V v up g (unfold_value h b w))).
    solve_fields.
  - intros w Hw t Ht f g agree.
    change (
      motive_after (unfold_value h b (tr_value V v up f w)) (U (R f t)) =
      motive_after (tr_value V v up g (unfold_value h b w)) (R g (U t))).
    solve_fields.
Qed.
End Traverse.
End Unfolding.
