(* A variable traversal can insert new operation heads only in its variable images. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Facts Require Import OperationHeadBounds Substitution.

Local Definition bound_action (backwards : bool) (n old new : nat) : Prop :=
  if backwards then new <= n -> old <= n else old <= n -> new <= n.

Local Lemma unchanged_bound backwards n a : bound_action backwards n a a.
Proof. destruct backwards; exact (fun same => same). Qed.

Local Lemma max_bound_action backwards n a b c d :
  bound_action backwards n a c -> bound_action backwards n b d ->
  bound_action backwards n (Nat.max a b) (Nat.max c d).
Proof. destruct backwards; unfold bound_action; rewrite !Nat.max_lub_iff; tauto. Qed.

Section Traverse.
Context (n : nat) (backwards : bool).
Context {V : Type} (v : V -> nat -> tm) (up : nat -> V -> V).

Local Definition variable_bound f := forall i, bound_action backwards n 0 (term_head_bound (v f i)).
Context (under : forall width f, variable_bound f -> variable_bound (up width f)).

Local Definition transfer {X : Type} (bound : X -> nat) (action : V -> X -> X) (x : X) :=
  forall f, variable_bound f -> bound_action backwards n (bound x) (bound (action f x)).

Local Abbreviation term_transfer := (transfer term_head_bound (tr_tm V v up)).
Local Abbreviation entry_transfer := (transfer entry_head_bound (tr_entry V v up)).
Local Abbreviation act := (tr_tm V v up).
Local Abbreviation P' := (tr_sg V v up).
Local Abbreviation bound := (bound_action backwards n).

Local Lemma term_list_bound f ts :
  list_all tm term_transfer ts -> variable_bound f ->
  bound (list_head_bound term_head_bound ts) (list_head_bound term_head_bound (map (act f) ts)).
Proof.
  intros each variables. induction each as [|t head ts _ tail];
    cbn [map list_head_bound fold_right]; [apply unchanged_bound|].
  apply max_bound_action; [now apply head|exact tail].
Qed.

Local Lemma face_list_bound f ts :
  list_all (tm * tm) (prod_all tm term_transfer tm term_transfer) ts -> variable_bound f ->
  bound (list_head_bound (fun p => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) ts)
    (list_head_bound (fun p => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p)))
      (map (fun p => (act f (fst p), act f (snd p))) ts)).
Proof.
  intros each variables.
  induction each as [|p [t left u right] ts _ tail]; cbn [map list_head_bound fold_right fst snd];
    [apply unchanged_bound|].
  apply max_bound_action; [apply max_bound_action; [now apply left | now apply right] | exact tail].
Qed.

Local Lemma entry_list_bound f es :
  list_all entry entry_transfer es -> variable_bound f ->
  bound (list_head_bound entry_head_bound es)
    (list_head_bound entry_head_bound (entries (P' f (Sg First es)))).
Proof.
  intros each variables. induction each as [|e head es _ tail]; [apply unchanged_bound|].
  change (bound (Nat.max (entry_head_bound e) (list_head_bound entry_head_bound es))
    (Nat.max (entry_head_bound (tr_entry V v up (up (total entry_size es) f) e))
      (list_head_bound entry_head_bound (entries (P' f (Sg First es)))))).
  apply max_bound_action; [now apply head, under|exact tail].
Qed.

Local Ltac solve_head_bound :=
  cbn [type_head_bound term_head_bound telescope_head_bound signature_head_bound entry_head_bound
    value_head_bound family_head_bound motive_head_bound motive_value_head_bound list_head_bound fold_right];
  solve [repeat first [
    match goal with |- bound ?a ?b => constr_eq a b; apply unchanged_bound end |
    match goal with |- bound (Nat.max _ _) (Nat.max _ _) => apply max_bound_action end |
    solve [eapply term_list_bound; [eassumption|first [eassumption|now apply under]]] |
    solve [eapply face_list_bound; eassumption] |
    solve [eauto 3 using under]]].

Lemma traversal_head_bound :
  (forall A, transfer type_head_bound (tr_ty V v up) A) /\
  (forall t, term_transfer t) /\
  (forall E, transfer telescope_head_bound (tr_tel V v up) E) /\
  (forall P, transfer signature_head_bound (tr_sg V v up) P) /\
  (forall e, entry_transfer e) /\
  (forall w, transfer value_head_bound (tr_value V v up) w) /\
  (forall F, transfer family_head_bound (tr_fam V v up) F) /\
  (forall M, transfer motive_head_bound (tr_motive V v up) M) /\
  (forall w, transfer motive_value_head_bound (tr_motive_value V v up) w).
Proof.
  apply syntax_ind; unfold transfer.
  - intros. apply unchanged_bound.
  - intros Xs HXs Z HZ f variables.
    change (bound (type_head_bound (maps Xs Z))
      (type_head_bound (maps (map (act f) Xs) (act f Z)))).
    solve_head_bound.
  - intros k gap A HA t Ht u Hu f variables.
    change (bound (type_head_bound (cell k gap A t u))
      (type_head_bound (cell k gap (tr_ty V v up f A) (act f t) (act f u)))).
    solve_head_bound.
  - intros i f variables. exact (variables i).
  - intros D HD A HA s Hs f variables.
    change (bound (term_head_bound (coh D A s))
      (term_head_bound (coh D A (map (act f) s)))).
    solve_head_bound.
  - intros i s Hs f variables.
    change (bound (term_head_bound (op i s))
      (term_head_bound (op i (map (act f) s)))).
    solve_head_bound.
  - intros M HM C HC p Hp s Hs f variables.
    change (bound (term_head_bound (con M C p s))
      (term_head_bound (con (tr_motive V v up f M)
        (tr_ty V v up (up (tel_size (motive_tel M)) f) C) (act f p) (map (act f) s)))).
    solve_head_bound.
  - intros M HM C HC p Hp f variables.
    change (bound (term_head_bound (conb M C p))
      (term_head_bound (conb (tr_motive V v up f M)
        (tr_ty V v up (up (tel_size (motive_tel M)) f) C) (act f p)))).
    solve_head_bound.
  - intros d gap A HA x Hx y Hy t Ht s Hs s' Hs' l Hl r Hr f variables.
    change (bound (term_head_bound (inv d gap A x y t s s' l r))
      (term_head_bound (inv d gap (tr_ty V v up f A) (act f x) (act f y) (act f t) (act f s)
        (act f s') (act f l) (act f r)))).
    solve_head_bound.
  - intros P HP i f variables.
    change (bound (term_head_bound (gen P i))
      (term_head_bound (gen (P' f P) i))).
    solve_head_bound.
  - intros P HP s Hs i f variables.
    change (bound (term_head_bound (lft P s i))
      (term_head_bound (lft (P' f P) (map (act f) s) i))).
    solve_head_bound.
  - intros Xs HXs Ys HYs A HA bs Hbs p Hp q Hq r Hr i f variables.
    change (bound (term_head_bound (arr Xs Ys A bs p q r i))
      (term_head_bound (arr (map (act f) Xs) (map (act f) Ys) (act f A)
        (map (fun p => (act f (fst p), act f (snd p))) bs) (act f p) (act f q) (act f r) i))).
    solve_head_bound.
  - intros d A HA C HC Ws HWs t Ht i f variables.
    change (bound (term_head_bound (res d A C Ws t i))
      (term_head_bound (res d (act f A) (act f C) (map (act f) Ws) (act f t) i))).
    solve_head_bound.
  - intros d gap A HA u Hu f variables.
    change (bound (telescope_head_bound (ePt d gap A u))
      (telescope_head_bound (ePt d gap (tr_ty V v up f A) (act f u)))).
    solve_head_bound.
  - intros P HP s Hs f variables.
    change (bound (telescope_head_bound (eLift P s))
      (telescope_head_bound (eLift (P' f P) (map (act f) s)))).
    solve_head_bound.
  - intros P HP s Hs f variables.
    change (bound (telescope_head_bound (eMor P s))
      (telescope_head_bound (eMor (P' f P) (map (act f) s)))).
    solve_head_bound.
  - intros Xs HXs Ys HYs A HA bs Hbs p Hp q Hq r Hr f variables.
    change (bound (telescope_head_bound (eArr Xs Ys A bs p q r))
      (telescope_head_bound (eArr (map (act f) Xs) (map (act f) Ys) (act f A)
        (map (fun p => (act f (fst p), act f (snd p))) bs) (act f p) (act f q) (act f r)))).
    solve_head_bound.
  - intros d A HA C HC Ws HWs t Ht f variables.
    change (bound (telescope_head_bound (eRes d A C Ws t))
      (telescope_head_bound (eRes d (act f A) (act f C) (map (act f) Ws) (act f t)))).
    solve_head_bound.
  - intros d es at_es f variables. exact (entry_list_bound f es at_es variables).
  - intros. apply unchanged_bound.
  - intros B HB f variables.
    change (bound (entry_head_bound (proj B))
      (entry_head_bound (proj (act f B)))).
    solve_head_bound.
  - intros. apply unchanged_bound.
  - intros A HA r f variables.
    change (bound (entry_head_bound (field A r))
      (entry_head_bound (field (tr_ty V v up f A) r))).
    solve_head_bound.
  - intros w Hw f variables.
    change (bound (entry_head_bound (over w))
      (entry_head_bound (over (act f w)))).
    solve_head_bound.
  - intros w Hw r f variables.
    change (bound (entry_head_bound (over_value w r))
      (entry_head_bound (over_value (tr_value V v up f w) r))).
    solve_head_bound.
  - intros w Hw c Hc i Hi r f variables.
    change (bound (entry_head_bound (over_cell w c i r))
      (entry_head_bound (over_cell (act f w) (act f c) (map (act f) i) r))).
    solve_head_bound.
  - intros k F HF G HG r bs Hbs f variables.
    change (bound (entry_head_bound (star_cell k F G r bs))
      (entry_head_bound (star_cell k (tr_value V v up f F) (tr_value V v up f G) r
        (map (fun p => (act f (fst p), act f (snd p))) bs)))).
    solve_head_bound.
  - intros w Hw r f variables.
    change (bound (entry_head_bound (over_value_first w r))
      (entry_head_bound (over_value_first (tr_value V v up f w) r))).
    solve_head_bound.
  - intros w Hw r f variables.
    change (bound (entry_head_bound (over_cell_first w r))
      (entry_head_bound (over_cell_first (act f w) r))).
    solve_head_bound.
  - intros F HF G HG r bs Hbs f variables.
    change (bound (entry_head_bound (star_cell_first F G r bs))
      (entry_head_bound (star_cell_first (tr_value V v up f F) (tr_value V v up f G) r
        (map (fun p => (act f (fst p), act f (snd p))) bs)))).
    solve_head_bound.
  - intros X HX t Ht N HN F HF f variables.
    change (bound (value_head_bound (pulled X t N F))
      (value_head_bound (pulled (act f X) (act f t) (act f N) (tr_fam V v up f F)))).
    solve_head_bound.
  - intros N HN F HF f variables.
    change (bound (value_head_bound (itself N F))
      (value_head_bound (itself (act f N) (tr_fam V v up f F)))).
    solve_head_bound.
  - intros Z HZ P HP f variables.
    change (bound (value_head_bound (structure Z P))
      (value_head_bound (structure (act f Z) (P' f P)))).
    solve_head_bound.
  - intros variance side G HG f variables.
    change (bound (family_head_bound (Fam variance side G))
      (family_head_bound (Fam variance side (map (act f) G)))).
    solve_head_bound.
  - intros w Hw f variables.
    change (bound (family_head_bound (Val w))
      (family_head_bound (Val (tr_value V v up f w)))).
    solve_head_bound.
  - intros E HE f variables.
    change (bound (motive_head_bound (ordinary_motive E))
      (motive_head_bound (ordinary_motive (tr_tel V v up f E)))).
    solve_head_bound.
  - intros P HP sigma Hsigma sources Hsources variance F HF G HG f variables.
    change (bound (motive_head_bound (family_motive P sigma sources variance F G))
      (motive_head_bound (family_motive (P' f P) (map (act f) sigma)
        (map (act (up (sg_size P + sg_mor P) f)) sources) variance
        (tr_motive_value V v up (up (sg_size P + sg_mor P) f) F)
        (tr_motive_value V v up (up (sg_size P + sg_mor P) f) G)))).
    solve_head_bound.
  - intros w Hw f variables.
    change (bound (motive_value_head_bound (motive_direct w))
      (motive_value_head_bound (motive_direct (tr_value V v up f w)))).
    solve_head_bound.
  - intros w Hw t Ht f variables.
    change (bound (motive_value_head_bound (motive_after w t))
      (motive_value_head_bound (motive_after (tr_value V v up f w) (act f t)))).
    solve_head_bound.
Qed.
End Traverse.

Local Lemma variable_renaming_bound n backwards (f : nat -> nat) i :
  bound_action backwards n 0 (term_head_bound (var (f i))).
Proof. apply unchanged_bound. Qed.

Local Definition renaming_head_bound n backwards :=
  traversal_head_bound n backwards (fun f i => var (f i)) up_ren
    (fun width f _ i => variable_renaming_bound n backwards (up_ren width f) i).

Lemma rename_type_head_bound A f n : type_head_bound (ren_ty f A) <= n <-> type_head_bound A <= n.
Proof.
  split.
  - exact (Logic.proj1 (renaming_head_bound n true) A f (variable_renaming_bound n true f)).
  - exact (Logic.proj1 (renaming_head_bound n false) A f (variable_renaming_bound n false f)).
Qed.

Lemma rename_term_head_bound t f n : term_head_bound (ren f t) <= n <-> term_head_bound t <= n.
Proof.
  split.
  - exact (Logic.proj1 (Logic.proj2 (renaming_head_bound n true)) t f (variable_renaming_bound n true f)).
  - exact (Logic.proj1 (Logic.proj2 (renaming_head_bound n false)) t f (variable_renaming_bound n false f)).
Qed.

Local Lemma substitute_under_bound n backwards width f :
  (forall i, bound_action backwards n 0 (term_head_bound (f i))) ->
  forall i, bound_action backwards n 0 (term_head_bound (up_sub width f i)).
Proof.
  intros variables i. unfold up_sub. destruct (i <? width); [apply unchanged_bound|].
  specialize (variables (i - width)).
  unfold wk. destruct backwards; unfold bound_action in *; now rewrite rename_term_head_bound.
Qed.

Local Definition substitution_head_bound n backwards :=
  traversal_head_bound n backwards (fun f i => f i) up_sub (substitute_under_bound n backwards).

Lemma substitute_type_head_bound A f n :
  (forall i, term_head_bound (f i) <= n) ->
  type_head_bound A <= n -> type_head_bound (sub_ty f A) <= n.
Proof.
  intros variables.
  exact (Logic.proj1 (substitution_head_bound n false) A f (fun i _ => variables i)).
Qed.

Lemma substitute_type_head_bound_reflect A f n :
  type_head_bound (sub_ty f A) <= n -> type_head_bound A <= n.
Proof.
  exact (Logic.proj1 (substitution_head_bound n true) A f (fun _ _ => Nat.le_0_l n)).
Qed.

Lemma substitute_term_head_bound t f n :
  (forall i, term_head_bound (f i) <= n) ->
  term_head_bound t <= n -> term_head_bound (sub f t) <= n.
Proof.
  intros variables.
  exact (Logic.proj1 (Logic.proj2 (substitution_head_bound n false)) t f (fun i _ => variables i)).
Qed.

Lemma substitute_term_head_bound_reflect t f n :
  term_head_bound (sub f t) <= n -> term_head_bound t <= n.
Proof.
  exact (Logic.proj1 (Logic.proj2 (substitution_head_bound n true)) t f (fun _ _ => Nat.le_0_l n)).
Qed.

Lemma argument_at_head_bound s i n :
  args_head_bound s <= n -> term_head_bound (at_ s i) <= n.
Proof.
  unfold at_. induction s as [|t s IH] in i |- *; [destruct i; intros _; apply Nat.le_0_l|].
  unfold args_head_bound in *. cbn [list_head_bound fold_right].
  rewrite Nat.max_lub_iff. intros [head tail].
  destruct i as [|i]; [exact head|exact (IH i tail)].
Qed.
