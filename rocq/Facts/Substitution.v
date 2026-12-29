(* Raw substitution laws, on the kernel syntax of Defs 1–3. *)
From CaTTExp.Kernel Require Import Syntax.

(* The induction hypotheses include each term in a list and each face in a pair. *)
Scheme All for list.
Scheme All for prod.
Scheme syntax_ty_ind := Induction for ty Sort Prop
  with syntax_tm_ind := Induction for tm Sort Prop
  with syntax_tel_ind := Induction for tel Sort Prop
  with syntax_sg_ind := Induction for sg Sort Prop
  with syntax_entry_ind := Induction for entry Sort Prop
  with syntax_value_ind := Induction for value Sort Prop
  with syntax_family_ind := Induction for family Sort Prop
  with syntax_motive_ind := Induction for contraction_motive Sort Prop
  with syntax_motive_value_ind := Induction for motive_value Sort Prop.
Combined Scheme syntax_ind from syntax_ty_ind, syntax_tm_ind, syntax_tel_ind, syntax_sg_ind,
  syntax_entry_ind, syntax_value_ind, syntax_family_ind, syntax_motive_ind, syntax_motive_value_ind.

Local Lemma map_all {A B} (P : A -> Prop) (f g : A -> B) xs :
  (forall x, P x -> f x = g x) -> list_all A P xs -> map f xs = map g xs.
Proof.
  intros pointwise all. induction all; cbn [map]; [reflexivity|].
  f_equal; auto.
Qed.

(* Split constructor applications without comparing entire traversals for convertibility. *)
Local Ltac equal_fields :=
  lazymatch goal with
  | |- ?lhs = ?rhs =>
      first [constr_eq lhs rhs; reflexivity |
        lazymatch lhs with
        | ?f ?x => lazymatch rhs with
          | ?g ?y =>
              simple apply (@f_equal2 _ _ _ (fun h z => h z) f g x y);
              [equal_fields | try (constr_eq x y; reflexivity)]
          end
        end]
  end.

(* Traversing a signature or telescope preserves the number of variables it binds. *)
Section Sizes.
Context {V : Type} (at_var : V -> nat -> tm) (up : nat -> V -> V).

Local Definition tr_entries f es := entries (tr_sg V at_var up f (Sg First es)).

Lemma entry_size_tr f e : entry_size (tr_entry V at_var up f e) = entry_size e.
Proof.
  destruct e; try reflexivity.
  destruct k, bs; reflexivity.
Qed.

Lemma mor_size_tr f e : mor_size (tr_entry V at_var up f e) = mor_size e.
Proof. destruct e; reflexivity. Qed.

Lemma total_tr f es measure :
  (forall g e, measure (tr_entry V at_var up g e) = measure e) ->
  total measure (tr_entries f es) = total measure es.
Proof.
  intros stable. induction es as [|e es IH]; [reflexivity|].
  change (measure (tr_entry V at_var up (up (total entry_size es) f) e) +
    total measure (tr_entries f es) = measure e + total measure es).
  now rewrite stable, IH.
Qed.

Lemma tel_size_tr f E : tel_size (tr_tel V at_var up f E) = tel_size E.
Proof.
  destruct E as [|[d es]|[d es]| | ]; cbn [tr_tel tel_size sg_size sg_mor];
    try reflexivity.
  - change (total mor_size (tr_entries f es) = total mor_size es).
    apply total_tr, mor_size_tr.
  - change (total entry_size (tr_entries f es) + total mor_size (tr_entries f es) =
      total entry_size es + total mor_size es).
    now rewrite (total_tr f es entry_size entry_size_tr), (total_tr f es mor_size mor_size_tr).
Qed.

Lemma motive_tel_tr f M :
  motive_tel (tr_motive V at_var up f M) = tr_tel V at_var up f (motive_tel M).
Proof. destruct M; reflexivity. Qed.

Lemma motive_size_tr f M : tel_size (motive_tel (tr_motive V at_var up f M)) = tel_size (motive_tel M).
Proof. rewrite motive_tel_tr. apply tel_size_tr. Qed.

Lemma mor_telescope_size_tr f P :
  sg_size (tr_sg V at_var up f P) + sg_mor (tr_sg V at_var up f P) = sg_size P + sg_mor P.
Proof. exact (tel_size_tr f (eMor P [])). Qed.
End Sizes.

(* Two traversals agree with a third whenever their actions agree on variables and
   this agreement survives crossing binders. The environments can have different types. *)
Section Fusion.
Context {U V W : Type}
  (a : U -> nat -> tm) (b : V -> nat -> tm) (c : W -> nat -> tm)
  (up_a : nat -> U -> U) (up_b : nat -> V -> V) (up_c : nat -> W -> W)
  (compatible : U -> V -> W -> Prop)
  (variable : forall f g h, compatible f g h -> forall n, tr_tm V b up_b g (a f n) = c h n)
  (binder : forall n f g h, compatible f g h -> compatible (up_a n f) (up_b n g) (up_c n h)).

Local Definition comp_ty A := forall f g h, compatible f g h ->
  tr_ty V b up_b g (tr_ty U a up_a f A) = tr_ty W c up_c h A.
Local Definition comp_tm t := forall f g h, compatible f g h ->
  tr_tm V b up_b g (tr_tm U a up_a f t) = tr_tm W c up_c h t.
Local Definition comp_tel E := forall f g h, compatible f g h ->
  tr_tel V b up_b g (tr_tel U a up_a f E) = tr_tel W c up_c h E.
Local Definition comp_sg P := forall f g h, compatible f g h ->
  tr_sg V b up_b g (tr_sg U a up_a f P) = tr_sg W c up_c h P.
Local Definition comp_entry e := forall f g h, compatible f g h ->
  tr_entry V b up_b g (tr_entry U a up_a f e) = tr_entry W c up_c h e.
Local Definition comp_value w := forall f g h, compatible f g h ->
  tr_value V b up_b g (tr_value U a up_a f w) = tr_value W c up_c h w.
Local Definition comp_fam F := forall f g h, compatible f g h ->
  tr_fam V b up_b g (tr_fam U a up_a f F) = tr_fam W c up_c h F.
Local Definition comp_motive M := forall f g h, compatible f g h ->
  tr_motive V b up_b g (tr_motive U a up_a f M) = tr_motive W c up_c h M.
Local Definition comp_motive_value w := forall f g h, compatible f g h ->
  tr_motive_value V b up_b g (tr_motive_value U a up_a f w) = tr_motive_value W c up_c h w.

Lemma traverse_comp :
  (forall A, comp_ty A) /\
  (forall t, comp_tm t) /\
  (forall E, comp_tel E) /\
  (forall P, comp_sg P) /\
  (forall e, comp_entry e) /\
  (forall w, comp_value w) /\
  (forall F, comp_fam F) /\
  (forall M, comp_motive M) /\
  (forall w, comp_motive_value w).

Proof.
  apply syntax_ind; unfold comp_ty, comp_tm, comp_tel, comp_sg, comp_entry, comp_value, comp_fam,
    comp_motive, comp_motive_value; intros.
  all: simpl.
  all: try lazymatch goal with
    | |- context [tel_size (motive_tel (tr_motive U a up_a ?env ?M))] => rewrite (motive_size_tr a up_a env M)
    | |- context [sg_size (tr_sg U a up_a ?env ?P) + sg_mor (tr_sg U a up_a ?env ?P)] =>
        rewrite (mor_telescope_size_tr a up_a env P)
    end.
  all: first [solve [eapply variable; eassumption] | equal_fields]; try solve [eauto using binder].
  all: try solve [rewrite map_map; eapply map_all; [|eassumption]; intros x ih; apply ih; eauto using binder].
  all: try solve [match goal with all_pairs : list_all (tm * tm) _ _ |- _ =>
    rewrite map_map;
    induction all_pairs as [|xy both xs tail ih]; [reflexivity|];
    destruct both as [x ix y iy]; cbn [map fst snd];
    f_equal; [f_equal; [apply ix | apply iy]; assumption | exact ih]
  end].
  match goal with all_entries : list_all entry _ _ |- _ =>
    induction all_entries as [|e ih es tail ih_tail]; [reflexivity|]
  end.
  change (tr_entry V b up_b (up_b (total entry_size (tr_entries a up_a f es)) g)
            (tr_entry U a up_a (up_a (total entry_size es) f) e) ::
          tr_entries b up_b g (tr_entries a up_a f es) =
          tr_entry W c up_c (up_c (total entry_size es) h) e :: tr_entries c up_c h es).
  rewrite (total_tr a up_a f es entry_size (entry_size_tr a up_a)).
  f_equal; [apply ih, binder; assumption | exact ih_tail].
Qed.

Local Lemma traverse_ty_comp : forall A, comp_ty A.
Proof. exact (proj1 traverse_comp). Qed.
Local Lemma traverse_tm_comp : forall t, comp_tm t.
Proof. exact (proj1 (proj2 traverse_comp)). Qed.
End Fusion.

Section Identity.
Local Definition identity (f : nat -> tm) := forall n, f n = var n.

Lemma up_sub_identity f : identity f -> forall m, identity (up_sub m f).
Proof.
  intros same m n. unfold up_sub.
  destruct (n <? m) eqn:bound; [reflexivity|].
  apply Nat.ltb_ge in bound. rewrite same.
  change (var (m + (n - m)) = var n). f_equal. lia.
Qed.

Local Definition id_ty A := forall f, identity f -> sub_ty f A = A.
Local Definition id_tm t := forall f, identity f -> sub f t = t.
Local Definition id_tel E := forall f, identity f -> sub_tel f E = E.
Local Definition id_sg P := forall f, identity f -> sub_sg f P = P.
Local Definition id_entry e := forall f, identity f -> sub_entry f e = e.
Local Definition id_value w := forall f, identity f -> sub_value f w = w.
Local Definition id_fam F := forall f, identity f -> sub_fam f F = F.
Local Definition id_motive M := forall f, identity f -> sub_motive f M = M.
Local Definition id_motive_value w := forall f, identity f -> sub_motive_value f w = w.

Lemma traverse_identity :
  (forall A, id_ty A) /\
  (forall t, id_tm t) /\
  (forall E, id_tel E) /\
  (forall P, id_sg P) /\
  (forall e, id_entry e) /\
  (forall w, id_value w) /\
  (forall F, id_fam F) /\
  (forall M, id_motive M) /\
  (forall w, id_motive_value w).

Proof.
  apply syntax_ind; unfold id_ty, id_tm, id_tel, id_sg, id_entry, id_value, id_fam, id_motive,
    id_motive_value; intros.
  all: unfold sub_ty, sub, sub_tel, sub_sg, sub_entry, sub_value, sub_fam, sub_motive, sub_motive_value; simpl;
    first [solve [apply H] | equal_fields]; try solve [eauto using up_sub_identity].
  all: try solve [match goal with all_terms : list_all tm _ _ |- _ =>
    induction all_terms as [|x ix xs tail ih]; cbn [map]; [reflexivity|];
    f_equal; [apply ix; eauto using up_sub_identity | exact ih]
  end].
  all: try solve [match goal with all_pairs : list_all (tm * tm) _ _ |- _ =>
    induction all_pairs as [|xy both xs tail ih]; [reflexivity|];
    destruct both as [x ix y iy]; cbn [map fst snd];
    f_equal; [f_equal; [apply ix | apply iy]; assumption | exact ih]
  end].
  match goal with all_entries : list_all entry _ _ |- _ =>
    induction all_entries as [|e ih es tail ih_tail]; [reflexivity|]
  end.
  f_equal; [apply ih, up_sub_identity; assumption | exact ih_tail].
Qed.

Lemma sub_ty_identity A f : identity f -> sub_ty f A = A.
Proof. exact (proj1 traverse_identity A f). Qed.

Lemma sub_tm_identity t f : identity f -> sub f t = t.
Proof. exact (proj1 (proj2 traverse_identity) t f). Qed.
End Identity.

Local Notation rename_var := (fun f n => var (f n)).
Local Notation subst_var := (fun f n => f n).

Local Lemma up_ren_comp m f g h : (forall n, g (f n) = h n) ->
  forall n, up_ren m g (up_ren m f n) = up_ren m h n.
Proof.
  intros comp n. unfold up_ren.
  destruct (n <? m) eqn:bound; [now rewrite ?bound|].
  assert (above : (m + f (n - m) <? m) = false) by (apply Nat.ltb_ge; lia).
  rewrite above. replace (m + f (n - m) - m) with (f (n - m)) by lia.
  now rewrite comp.
Qed.

Lemma ren_ren f g h : (forall n, g (f n) = h n) ->
  forall t, ren g (ren f t) = ren h t.
Proof.
  intros comp t. apply (traverse_tm_comp rename_var rename_var rename_var up_ren up_ren up_ren
    (fun f g h => forall n, g (f n) = h n)); [|exact up_ren_comp|exact comp].
  intros f' g' h' agree n. cbn [tr_tm]. now rewrite agree.
Qed.

Local Lemma up_ren_sub m f g h : (forall n, g (f n) = h n) ->
  forall n, up_sub m g (up_ren m f n) = up_sub m h n.
Proof.
  intros comp n. unfold up_ren, up_sub.
  destruct (n <? m) eqn:bound; [now rewrite ?bound|].
  assert (above : (m + f (n - m) <? m) = false) by (apply Nat.ltb_ge; lia).
  rewrite above. replace (m + f (n - m) - m) with (f (n - m)) by lia.
  now rewrite comp.
Qed.

Local Lemma ren_sub f g h : (forall n, g (f n) = h n) ->
  forall t, sub g (ren f t) = sub h t.
Proof.
  intros comp t. apply (traverse_tm_comp rename_var subst_var subst_var up_ren up_sub up_sub
    (fun f g h => forall n, g (f n) = h n)); [|exact up_ren_sub|exact comp].
  intros f' g' h' agree n. apply agree.
Qed.

Lemma ren_ty_as_sub f A : ren_ty f A = sub_ty (fun i => var (f i)) A.
Proof.
  transitivity (sub_ty var (ren_ty f A)).
  - symmetry. apply sub_ty_identity. intros i. reflexivity.
  - apply (traverse_ty_comp rename_var subst_var subst_var up_ren up_sub up_sub
      (fun f g h => forall n, g (f n) = h n)); [|exact up_ren_sub|reflexivity].
    intros f' g' h' agree n. apply agree.
Qed.

Lemma ren_value_as_sub f w :
  tr_value (nat -> nat) (fun f i => var (f i)) up_ren f w =
  sub_value (fun i => var (f i)) w.
Proof.
  transitivity (sub_value var (tr_value (nat -> nat) rename_var up_ren f w)).
  - symmetry. destruct traverse_identity as (_ & _ & _ & _ & _ & identity & _).
    now apply identity.
  - pose proof (traverse_comp rename_var subst_var subst_var up_ren up_sub up_sub
      (fun f g h => forall i, g (f i) = h i)
      (fun f g h same i => same i) up_ren_sub) as (_ & _ & _ & _ & _ & fusion & _).
    exact (fusion w f var (fun i => var (f i)) (fun i => eq_refl)).
Qed.

Lemma shift_lookup m g n : up_ren m g (m + n) = m + g n.
Proof.
  unfold up_ren. assert (above : (m + n <? m) = false) by (apply Nat.ltb_ge; lia).
  rewrite above. replace (m + n - m) with n by lia. reflexivity.
Qed.

Local Lemma up_sub_ren m f g h : (forall n, ren g (f n) = h n) ->
  forall n, ren (up_ren m g) (up_sub m f n) = up_sub m h n.
Proof.
  intros comp n. unfold up_sub.
  destruct (n <? m) eqn:bound.
  - cbn [ren tr_tm]. unfold up_ren. now rewrite bound.
  - rewrite <- comp. unfold wk.
    transitivity (ren (fun i => m + g i) (f (n - m))).
    + apply ren_ren, shift_lookup.
    + symmetry. apply ren_ren. reflexivity.
Qed.

Local Lemma sub_ren f g h : (forall n, ren g (f n) = h n) ->
  forall t, ren g (sub f t) = sub h t.
Proof.
  intros comp t. apply (traverse_tm_comp subst_var rename_var subst_var up_sub up_ren up_sub
    (fun f g h => forall n, ren g (f n) = h n)); [|exact up_sub_ren|exact comp].
  intros f' g' h' agree n. apply agree.
Qed.

Lemma up_sub_comp m f g h : (forall n, sub g (f n) = h n) ->
  forall n, sub (up_sub m g) (up_sub m f n) = up_sub m h n.
Proof.
  intros comp n. unfold up_sub at 2 3.
  destruct (n <? m) eqn:bound.
  - cbn [sub tr_tm]. unfold up_sub. now rewrite bound.
  - rewrite <- comp. unfold wk.
    transitivity (sub (fun i => wk m (g i)) (f (n - m))).
    + apply ren_sub. intros i. unfold up_sub.
      assert (above : (m + i <? m) = false) by (apply Nat.ltb_ge; lia).
      rewrite above. replace (m + i - m) with i by lia. reflexivity.
    + symmetry. apply sub_ren. reflexivity.
Qed.

Lemma sub_ty_comp A f g h : (forall n, sub g (f n) = h n) ->
  sub_ty g (sub_ty f A) = sub_ty h A.
Proof.
  intros comp.
  apply (traverse_ty_comp subst_var subst_var subst_var up_sub up_sub up_sub
    (fun f g h => forall n, sub g (f n) = h n)); [|exact up_sub_comp|exact comp].
  intros f' g' h' agree n. apply agree.
Qed.

Lemma sub_tm_comp t f g h : (forall n, sub g (f n) = h n) ->
  sub g (sub f t) = sub h t.
Proof.
  intros comp.
  apply (traverse_tm_comp subst_var subst_var subst_var up_sub up_sub up_sub
    (fun f g h => forall n, sub g (f n) = h n)); [|exact up_sub_comp|exact comp].
  intros f' g' h' agree n. apply agree.
Qed.

Lemma sub_args_identity s : sub_args var s = s.
Proof.
  induction s as [|t s IH]; [reflexivity|].
  unfold sub_args in *. cbn [map]. rewrite (sub_tm_identity t var (fun n => eq_refl)), IH; reflexivity.
Qed.

Lemma sub_args_comp s f g : sub_args g (sub_args f s) = sub_args (compose_sub f g) s.
Proof.
  unfold sub_args. rewrite map_map. apply map_ext. intros t. apply sub_tm_comp. reflexivity.
Qed.

Lemma sub_ctx_length f Γ : length (sub_ctx f Γ) = length Γ.
Proof. induction Γ as [|A Γ IH]; cbn [sub_ctx length]; now rewrite ?IH. Qed.

Lemma sub_ctx_identity Γ : sub_ctx var Γ = Γ.
Proof.
  induction Γ as [|A Γ IH]; [reflexivity|].
  cbn [sub_ctx]. rewrite IH. f_equal. apply sub_ty_identity, up_sub_identity. intros n. reflexivity.
Qed.

Lemma sub_ctx_comp Γ f g : sub_ctx g (sub_ctx f Γ) = sub_ctx (compose_sub f g) Γ.
Proof.
  induction Γ as [|A Γ IH]; [reflexivity|].
  cbn [sub_ctx]. rewrite sub_ctx_length, IH. f_equal. apply sub_ty_comp, up_sub_comp. reflexivity.
Qed.

(* A complete finite substitution is used only at indices in its domain. *)
Lemma at_compose_args s t n : n < length s ->
  at_ (compose_args s t) n = compose_sub (at_ s) (at_ t) n.
Proof.
  revert n. induction s as [|x s IH]; intros [|n] bound; cbn [length] in bound; try lia.
  - reflexivity.
  - apply IH. lia.
Qed.

Lemma at_ids n i : i < n -> at_ (ids n) i = var i.
Proof.
  assert (lookup : forall n start i d, i < n -> nth i (map var (seq start n)) d = var (start + i)).
  { intros len. induction len as [|len IH]; intros start [|j] d bound;
      cbn [seq map nth]; try solve [exfalso; lia].
    - f_equal; lia.
    - rewrite IH by lia. f_equal; lia. }
  apply (lookup n 0).
Qed.
