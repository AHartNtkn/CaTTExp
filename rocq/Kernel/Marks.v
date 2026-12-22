From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Weakening Subst GraySupport GrayMarks GrayMarksSubst Kernel.Rules.
Import ListNotations.

(* Mark lists are compared by what they grant: grpd_h grants every higher grade. *)
Definition mark_test (tag : mark) : mark -> bool :=
  match tag with inv => is_inv | ps_mark => is_ps | grpd h => grpd_le h end.
Definition granted ms i tag := has_mark (mark_test tag) ms i.
Definition marks_le (ms ns : marks) := forall i tag, In (i, tag) ms -> granted ns i tag = true.

Lemma mark_test_refl tag : mark_test tag tag = true.
Proof. destruct tag; try reflexivity. apply Nat.leb_refl. Qed.

Lemma mark_test_trans a b c :
  mark_test a b = true -> mark_test b c = true -> mark_test a c = true.
Proof.
  destruct a, b; cbn; try discriminate; destruct c; cbn; try discriminate; try trivial.
  rewrite !Nat.leb_le. lia.
Qed.

Lemma has_mark_at test ms i :
  has_mark test ms i = true <-> exists tag, In (i, tag) ms /\ test tag = true.
Proof.
  unfold has_mark. rewrite existsb_exists. split.
  - intros ([j tag] & present & checked).
    apply andb_true_iff in checked as [index checked].
    apply Nat.eqb_eq in index. subst j. now exists tag.
  - intros (tag & present & checked). exists (i, tag). split; [exact present|].
    now rewrite Nat.eqb_refl.
Qed.

Lemma granted_in ms i tag : In (i, tag) ms -> granted ms i tag = true.
Proof. intros present. apply has_mark_at. exists tag. now rewrite mark_test_refl. Qed.

Lemma granted_mono ms ns i tag :
  marks_le ms ns -> granted ms i tag = true -> granted ns i tag = true.
Proof.
  intros le yes. apply has_mark_at in yes as (stronger & present & test).
  apply le, has_mark_at in present as (given & present & test').
  apply has_mark_at. exists given. split; [exact present|].
  now apply (mark_test_trans tag stronger given).
Qed.

Lemma marks_le_refl ms : marks_le ms ms.
Proof. intros i tag. apply granted_in. Qed.

Lemma marks_le_nil ms : marks_le [] ms.
Proof. intros i tag []. Qed.

Lemma marks_le_app_both a b c d : marks_le a c -> marks_le b d -> marks_le (a ++ b) (c ++ d).
Proof.
  intros left right i tag present. unfold granted, has_mark. rewrite existsb_app.
  apply orb_true_iff. apply in_app_iff in present as [yes|yes];
    [left; exact (left i tag yes)|right; exact (right i tag yes)].
Qed.

Section Marks.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (rule_of : K -> Data K -> option (rule K)).
Local Notation head := (head rule_of).
Local Notation coherence_case := (coherence_case rule_of).
Local Notation operation_case := (operation_case rule_of).

Definition object_verdict ms (A : Ty K) base :=
  let i := jinv base || obj_rule sig ms (Some A) in
  {| jinv := i; jps := jps base || (i && dim_at_least_two sig (Some A)) |}.

(* coh and op say which case of the side condition holds *)
Definition coherence_marks (coh op : bool) ms (D : Ctx K) (B : Ty K) (judgments : list verdict) (s : Sub K) :=
  match B with
  | star => no_marks
  | arr A t u =>
      let ty := Some (subst_ty B s) in
      let top := top_chain (homs D) in
      let fs := factors sig ms (cells D) judgments (sub_terms sig s) (tl (objects D)) in
      let i := coh ||
               ((op && forallb (fun g => gray_inv (fs g)) top) || obj_rule sig ms ty) in
      let p := dim_at_least_two sig ty && ((op && forallb (fun g => gray_ps (fs g)) top) || i) in
      {| jinv := i; jps := p |}
  end.

Definition kernel_coherence ms (D : Ctx K) (B : Ty K) judgments s :=
  match B with
  | star => no_marks
  | arr A t u => coherence_marks (coherence_case D A t u) (operation_case D A t u) ms D B judgments s
  end.

(* The marks of the arguments, read as marks of the parameters. *)
Definition grades (ms : marks) (t : Tm K) : list mark :=
  match t with
  | var x => flat_map (fun '(y, tag) =>
      match tag with grpd h => if Nat.eqb x y then [grpd h] else [] | _ => [] end) ms
  | _ => []
  end.
Definition marks_at ms (vs : list verdict) (s : Sub K) i : list mark :=
  (if jinv (nth i vs no_marks) then [inv] else []) ++
  ((if jps (nth i vs no_marks) then [ps_mark] else []) ++ grades ms (sub_lookup K s i)).
Definition parameter_marks ms vs s (r : rule K) : marks :=
  filter (fun '(i, _) => Nat.ltb i (parameters r)) (arity_marks r) ++
  flat_map (fun i => map (pair i) (marks_at ms vs s i)) (seq 0 (parameters r)).

(* A premise context has the parameters' marks, and its own on the other entries. *)
Definition premise_marks p (env ms : marks) : marks :=
  env ++ filter (fun '(i, _) => Nat.leb p i) ms.

Fixpoint kernel_judge ms (G : Ctx K) (t : Tm K) {struct t} : verdict :=
  match t with
  | var x => judge sig ms G (var x)
  | cst k => no_marks
  | coh D B s => kernel_coherence ms D B (kernel_judges ms G s) s
  | former k ix s =>
      match head k ix with
      | Some r =>
          let env := parameter_marks ms (kernel_judges ms G s) s r in
          let lifted_inv :=
            is_lift r && forallb (fun h =>
              match h with
              | has_item D ns n _ _ true =>
                  jinv (judge_item (premise_marks (parameters r) env ns) D ix n)
              | _ => true
              end) (premises r) in
          object_verdict ms (subst_ty (result r) s)
            {| jinv := jinv (declared r) || lifted_inv; jps := jps (declared r) |}
      | None => no_marks
      end
  end
with kernel_judges ms G s {struct s} : list verdict :=
  match s with
  | sub_empty => []
  | sub_extend r t => kernel_judges ms G r ++ [kernel_judge ms G t]
  end
with judge_item ms D ix n {struct ix} : verdict :=
  match ix with
  | d_nil => no_marks
  | d_ctx _ _ rest => judge_item ms D rest n
  | d_ty _ rest => judge_item ms D rest n
  | d_sub _ rest => judge_item ms D rest n
  | d_tm t rest => match n with 0 => kernel_judge ms D t | S n => judge_item ms D rest n end
  end.

(* The marks of an application, given those of its arguments *)
Definition lifts_inv env ix (r : rule K) : bool :=
  is_lift r && forallb (fun h =>
    match h with
    | has_item D ns n _ _ true => jinv (judge_item (premise_marks (parameters r) env ns) D ix n)
    | _ => true
    end) (premises r).
Definition former_verdict ms ix s (r : rule K) vs :=
  object_verdict ms (subst_ty (result r) s)
    {| jinv := jinv (declared r) || lifts_inv (parameter_marks ms vs s r) ix r;
       jps := jps (declared r) |}.

Lemma judge_former ms G k ix s :
  kernel_judge ms G (former k ix s) =
  match head k ix with
  | Some r => former_verdict ms ix s r (kernel_judges ms G s)
  | None => no_marks
  end.
Proof. reflexivity. Qed.

Lemma judge_item_term ms D ix n t : item n ix = Some t ->
  judge_item ms D ix n = kernel_judge ms D t.
Proof.
  revert n. induction ix; intros n; cbn [item judge_item]; auto; [discriminate|].
  destruct n; [now intros [= ->]|apply IHix].
Qed.

Definition satisfies_mark ms G t tag : bool :=
  match tag with
  | inv => jinv (kernel_judge ms G t)
  | ps_mark => jps (kernel_judge ms G t)
  | grpd h => obj_grpd sig ms h t
  end.

Definition satisfies_marks ms G (s : Sub K) (ns : marks) : bool :=
  forallb (fun '(i, tag) =>
    Nat.ltb i (sub_len K s) && satisfies_mark ms G (sub_lookup K s i) tag) ns.

Lemma satisfied_at ms G s ns i tag :
  satisfies_marks ms G s ns = true -> In (i, tag) ns ->
  i < sub_len K s /\ satisfies_mark ms G (sub_lookup K s i) tag = true.
Proof.
  unfold satisfies_marks. rewrite forallb_forall. intros tested member.
  specialize (tested (i, tag) member). cbn beta iota in tested.
  now rewrite andb_true_iff, Nat.ltb_lt in tested.
Qed.

Lemma judges_length ms G s : length (kernel_judges ms G s) = sub_len K s.
Proof. induction s; [reflexivity|]. cbn [kernel_judges sub_len]. rewrite length_app, IHs. cbn. lia. Qed.

Lemma judges_nth ms G s i : i < sub_len K s ->
  nth i (kernel_judges ms G s) no_marks = kernel_judge ms G (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; cbn [sub_len]; [lia|]. intros bound.
  cbn [kernel_judges sub_lookup]. destruct (Nat.eqb i (sub_len K s)) eqn:last.
  - apply Nat.eqb_eq in last. subst i. rewrite app_nth2; rewrite judges_length; [|lia].
    now rewrite Nat.sub_diag.
  - apply Nat.eqb_neq in last. rewrite app_nth1 by (rewrite judges_length; lia). apply IH. lia.
Qed.

Lemma object_grade ms h (t : Tm K) :
  obj_grpd sig ms h t = true <-> exists x, t = var x /\ granted ms x (grpd h) = true.
Proof.
  destruct t; cbn [obj_grpd]; split; try discriminate;
    try (intros (x & [=] & yes)).
  - intros yes. eexists. split; [reflexivity|exact yes].
  - now subst.
Qed.

Lemma grade_in ms (t : Tm K) tag :
  In tag (grades ms t) <-> exists x h, t = var x /\ tag = grpd h /\ In (x, grpd h) ms.
Proof.
  split.
  - destruct t as [x| | |]; cbn [grades]; try contradiction.
    rewrite in_flat_map. intros ([y m] & present & chosen).
    destruct m as [| |h]; try contradiction.
    destruct (Nat.eqb x y) eqn:same; [|contradiction].
    apply Nat.eqb_eq in same. subst y. destruct chosen as [<-|[]]. now exists x, h.
  - intros (x & h & -> & -> & present). cbn [grades]. rewrite in_flat_map.
    exists (x, grpd h). split; [exact present|]. rewrite Nat.eqb_refl. now left.
Qed.

Definition obj_le ms ns (f : Tm K -> Tm K) :=
  forall h t, bool_implies (obj_grpd sig ms h t) (obj_grpd sig ns h (f t)).

Lemma verdict_le_refl v : verdict_le v v.
Proof. split; intros yes; exact yes. Qed.

Lemma verdict_trans u v w : verdict_le u v -> verdict_le v w -> verdict_le u w.
Proof. intros [a b] [c d]. split; intros yes; auto. Qed.

Lemma verdict_no_marks v : verdict_le no_marks v.
Proof. split; intros [=]. Qed.

Lemma nth_verdict xs ys i :
  Forall2 verdict_le xs ys -> verdict_le (nth i xs no_marks) (nth i ys no_marks).
Proof.
  intros related. revert i. induction related; intros [|i]; cbn [nth];
    try assumption; try apply IHrelated; apply verdict_le_refl.
Qed.

Lemma and_le a b c d : bool_implies a c -> bool_implies b d -> bool_implies (a && b) (c && d).
Proof. unfold bool_implies. rewrite !andb_true_iff. tauto. Qed.
Lemma or_le a b c d : bool_implies a c -> bool_implies b d -> bool_implies (a || b) (c || d).
Proof. unfold bool_implies. rewrite !orb_true_iff. tauto. Qed.
Lemma le_same a : bool_implies a a.
Proof. now intros yes. Qed.

Lemma object_verdict_le ms ns A B u v :
  dim K A = dim K B ->
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ns (Some B)) ->
  verdict_le u v -> verdict_le (object_verdict ms A u) (object_verdict ns B v).
Proof.
  intros dims object [invertible pseudo]. unfold verdict_le, object_verdict.
  cbn [jinv jps dim_at_least_two]. rewrite dims. split.
  - now apply or_le.
  - apply or_le; [exact pseudo|]. apply and_le; [now apply or_le|apply le_same].
Qed.

Lemma factors_le ms ns f cs outs tuple args xs ys :
  Forall2 verdict_le xs ys -> obj_le ms ns f ->
  Forall2 factor_le (factors sig ms cs xs args outs tuple)
    (factors sig ns cs ys (map f args) outs tuple).
Proof.
  intros judgments object_map. revert tuple.
  induction outs as [|o outs IH]; intros [|w ws]; simpl; try constructor.
  - split; [reflexivity|]. split; [now apply nth_verdict|].
    intros h. rewrite nth_error_map. destruct (nth_error args o); [apply object_map|discriminate].
  - apply IH.
Qed.

Lemma coherence_marks_le ms ns f coh coh' op op' D A t u A' t' u' r r' xs ys :
  bool_implies coh coh' -> bool_implies op op' -> dim K A = dim K A' ->
  Forall2 verdict_le xs ys -> sub_terms sig r' = map f (sub_terms sig r) -> obj_le ms ns f ->
  bool_implies (obj_rule sig ms (Some (subst_ty (arr A t u) r)))
    (obj_rule sig ns (Some (subst_ty (arr A' t' u') r'))) ->
  verdict_le (coherence_marks coh op ms D (arr A t u) xs r)
    (coherence_marks coh' op' ns D (arr A' t' u') ys r').
Proof.
  intros coh_le op_le same comparisons args object_map object_result.
  assert (related : forall g, Forall2 factor_le
    (factors sig ms (cells D) xs (sub_terms sig r) (tl (objects D)) g)
    (factors sig ns (cells D) ys (sub_terms sig r') (tl (objects D)) g)).
  { intros g. rewrite args. now apply factors_le. }
  assert (all_le : forall (p : list factor -> bool),
    (forall fs gs, Forall2 factor_le fs gs -> bool_implies (p fs) (p gs)) ->
    bool_implies
      (op && forallb (fun g => p (factors sig ms (cells D) xs
        (sub_terms sig r) (tl (objects D)) g)) (top_chain (homs D)))
      (op' && forallb (fun g => p (factors sig ns (cells D) ys
        (sub_terms sig r') (tl (objects D)) g)) (top_chain (homs D)))).
  { intros p mono. apply and_le; [exact op_le|].
    unfold bool_implies. rewrite !forallb_forall. intros valid g present.
    exact (mono _ _ (related g) (valid g present)). }
  pose proof (all_le _ gray_inv_mono) as inv_le.
  pose proof (all_le _ gray_ps_mono) as ps_le.
  assert (dims : dim_at_least_two sig (Some (subst_ty (arr A t u) r)) =
    dim_at_least_two sig (Some (subst_ty (arr A' t' u') r'))).
  { cbn [dim_at_least_two]. rewrite !(subst_dim sig). cbn [dim]. now rewrite same. }
  unfold verdict_le. cbn [coherence_marks jinv jps]. rewrite <- dims.
  split; repeat first [exact inv_le|exact ps_le|exact object_result|exact coh_le|apply le_same|apply or_le|apply and_le].
Qed.

Lemma coherence_le ms ns f D B r r' xs ys :
  Forall2 verdict_le xs ys -> sub_terms sig r' = map f (sub_terms sig r) -> obj_le ms ns f ->
  bool_implies (obj_rule sig ms (Some (subst_ty B r))) (obj_rule sig ns (Some (subst_ty B r'))) ->
  verdict_le (kernel_coherence ms D B xs r) (kernel_coherence ns D B ys r').
Proof.
  destruct B as [|A t u]; [intros; apply verdict_le_refl|].
  intros. apply (coherence_marks_le ms ns f); try assumption; try apply le_same. reflexivity.
Qed.

Lemma premise_marks_le p env env' ms :
  marks_le env env' -> marks_le (premise_marks p env ms) (premise_marks p env' ms).
Proof. intros le. apply marks_le_app_both; [exact le|apply marks_le_refl]. Qed.

Lemma parameter_marks_le ms ns f vs ws s s' r :
  Forall2 verdict_le vs ws ->
  (forall i, i < parameters r -> sub_lookup K s' i = f (sub_lookup K s i)) -> obj_le ms ns f ->
  marks_le (parameter_marks ms vs s r) (parameter_marks ns ws s' r).
Proof.
  intros related same objects_le. apply marks_le_app_both; [apply marks_le_refl|].
  intros i tag present. apply in_flat_map in present as (j & range & present).
  apply in_map_iff in present as (m & [= -> ->] & present).
  destruct (nth_verdict vs ws i related) as [invertible pseudo].
  assert (given : exists m, In m (marks_at ns ws s' i) /\ mark_test tag m = true).
  { unfold marks_at in *. rewrite !in_app_iff in present.
    destruct present as [here|[here|here]].
    - destruct (jinv (nth i vs no_marks)) eqn:old; [|contradiction]. destruct here as [<-|[]].
      exists inv. rewrite (invertible eq_refl). split; [now left|reflexivity].
    - destruct (jps (nth i vs no_marks)) eqn:old; [|contradiction]. destruct here as [<-|[]].
      exists ps_mark. rewrite (pseudo eq_refl). split; [|reflexivity].
      apply in_app_iff. right. now left.
    - apply grade_in in here as (x & h & at_x & -> & present).
      assert (graded : obj_grpd sig ms h (sub_lookup K s i) = true).
      { rewrite at_x. exact (granted_in ms x (grpd h) present). }
      apply objects_le in graded. rewrite <- same in graded by (apply in_seq in range; lia).
      apply object_grade in graded as (y & at_y & graded).
      apply has_mark_at in graded as (m & present' & test).
      destruct m as [| |k]; try discriminate. exists (grpd k). split; [|exact test].
      rewrite !in_app_iff. right. right. apply grade_in. now exists y, k. }
  destruct given as (m & chosen & test). apply has_mark_at. exists m. split; [|exact test].
  apply in_flat_map. exists i. split; [exact range|]. now apply in_map.
Qed.

Lemma object_rule_mono ms ns A : marks_le ms ns ->
  bool_implies (obj_rule sig ms (Some A)) (obj_rule sig ns (Some A)).
Proof.
  intros le. cbn [obj_rule]. destruct (endpoints A) as [[t u]|]; [|discriminate].
  apply and_le; [|apply le_same].
  intros yes. apply object_grade in yes as (x & -> & yes).
  exact (granted_mono ms ns x (grpd _) le yes).
Qed.

Lemma object_mono ms ns : marks_le ms ns -> obj_le ms ns (fun t => t).
Proof.
  intros le h t yes. apply object_grade in yes as (x & -> & yes).
  exact (granted_mono ms ns x (grpd h) le yes).
Qed.

(* No induction on typing is needed for monotonicity: it holds for raw terms. *)
Theorem judge_mono :
  (forall A : Ty K, True) /\
  (forall t ms ns G, marks_le ms ns -> verdict_le (kernel_judge ms G t) (kernel_judge ns G t)) /\
  (forall G : Ctx K, True) /\
  (forall s ms ns G, marks_le ms ns ->
    Forall2 verdict_le (kernel_judges ms G s) (kernel_judges ns G s)) /\
  (forall ix n ms ns D, marks_le ms ns ->
    verdict_le (judge_item ms D ix n) (judge_item ns D ix n)).
Proof.
  apply syntax_data_ind; try (intros; exact I).
  - intros i ms ns G le. cbn [kernel_judge judge].
    assert (yes : bool_implies (has_mark is_inv ms i || obj_rule sig ms (lookup G i))
      (has_mark is_inv ns i || obj_rule sig ns (lookup G i))).
    { apply or_le; [exact (granted_mono ms ns i inv le)|].
      destruct (lookup G i); [now apply object_rule_mono|discriminate]. }
    split; [exact yes|]. cbn [jps].
    apply or_le; [exact (granted_mono ms ns i ps_mark le)|]. apply and_le; [exact yes|apply le_same].
  - intros D _ B _ s sh ms ns G le. cbn [kernel_judge].
    apply (coherence_le ms ns (fun t => t)).
    + now apply sh.
    + now rewrite map_id.
    + now apply object_mono.
    + now apply object_rule_mono.
  - intros. apply verdict_le_refl.
  - intros k ix ih s sh ms ns G le. rewrite !judge_former.
    destruct (head k ix) as [r|] eqn:found; [|apply verdict_le_refl].
    apply object_verdict_le; [reflexivity|now apply object_rule_mono|].
    split; [cbn [jinv]|apply le_same].
    apply or_le; [apply le_same|]. apply and_le; [apply le_same|].
    unfold bool_implies. rewrite !forallb_forall. intros all h present.
    specialize (all h present). destruct h as [| | | |E ks n A tags []]; try exact all.
    refine (proj1 (ih _ _ _ _ _) all).
    apply premise_marks_le.
    apply (parameter_marks_le ms ns (fun t => t));
      [now apply sh|reflexivity|now apply object_mono].
  - intros. constructor.
  - intros s sh t th ms ns G le. cbn [kernel_judges]. apply Forall2_app; [now apply sh|].
    constructor; [now apply th|constructor].
  - intros. apply verdict_le_refl.
  - intros D _ gs rest ih n ms ns E le. now apply ih.
  - intros A _ rest ih n ms ns E le. now apply ih.
  - intros t th rest ih [|n] ms ns E le; [now apply th|now apply ih].
  - intros s _ rest ih n ms ns E le. now apply ih.
Qed.

End Marks.
