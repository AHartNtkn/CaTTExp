(* Contraction commutes with injecting ordinary heads into a registry. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Cells
  Core.Contract Core.Side Core.UniverseDeclarations Core.UniverseProgramRelabel
  Core.OrdinaryHeadRelabel.
From CaTTExp Require PasteOrder.
Import ListNotations.
Local Abbreviation label := (@ordinary_head_in declaration_name).
Local Abbreviation rctx := (relabel_ctx label).
Local Abbreviation rty := (relabel_ty label).
Local Abbreviation rtm := (relabel_tm label).
Local Abbreviation rsub := (relabel_sub label).
Local Abbreviation rc := (@rule Empty_set).
Local Abbreviation rc' := (@rule declaration_name).

Local Lemma dim_relabel A : dim (rty A) = dim A.
Proof. induction A; cbn [relabel_ty dim]; congruence. Qed.
Local Lemma ids_relabel n : rsub (ids n) = ids n.
Proof. induction n; cbn [ids relabel_sub relabel_tm]; congruence. Qed.
Local Lemma fold_ctx_relabel As D :
  rctx (fold_left extend As D) = fold_left extend (map rty As) (rctx D).
Proof. revert D. induction As; intros D; cbn; auto. Qed.
Local Lemma fold_sub_relabel ts s :
  rsub (fold_left sub_extend ts s) = fold_left sub_extend (map rtm ts) (rsub s).
Proof. revert s. induction ts; intros s; cbn; auto. Qed.
Local Lemma map_vars_relabel xs : map rtm (map var xs) = map var xs.
Proof. induction xs; cbn; congruence. Qed.
Local Lemma arguments_relabel ts : rsub (arguments ts) = arguments (map rtm ts).
Proof. apply fold_sub_relabel. Qed.
Local Lemma context_relabel As : rctx (context As) = context (map rty As).
Proof. apply fold_ctx_relabel. Qed.
Local Lemma stars_relabel n :
  map rty (repeat (star : Ty (head Empty_set)) n) = repeat star n.
Proof. induction n; cbn; congruence. Qed.
Local Definition mapped (x : Ctx (head Empty_set) * Ty (head Empty_set) * Sub (head Empty_set)) :=
  let '(P, G, s) := x in (rctx P, rty G, rsub s).
Local Lemma sphere_relabel mid A : sphere_at mid (rty A) = mapped (sphere_at mid A).
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [reflexivity|..].
  - cbn [relabel_ty sphere_at].
    destruct mid; [destruct B; [destruct t|..]|];
      try match goal with |- context [sphere_at ?m (rty ?X)] =>
        rewrite (IH m); destruct (sphere_at m X) as [[P G] s] end;
      cbn [mapped relabel_ctx relabel_ty relabel_tm relabel_sub sphere_at];
      try (now rewrite ?relabel_len, ?relabel_sub_len, ?ids_relabel, ?fold_ctx_relabel, ?stars_relabel).
    change ((fold_left extend (repeat star (S (sub_len (rsub s)))) empty,
      arrg star (former (label h) (relabel_data label d) (ids (sub_len (rsub s))))
        (var (sub_len (rsub s))) g, sub_extend (rsub s) (rtm u)) =
      (rctx (fold_left extend (repeat star (S (sub_len s))) empty),
        arrg star (former (label h) (relabel_data label d) (rsub (ids (sub_len s))))
          (var (sub_len s)) g, sub_extend (rsub s) (rtm u))).
    now rewrite relabel_sub_len, ids_relabel, fold_ctx_relabel, stars_relabel.
  - cbn [relabel_ty sphere_at]. rewrite IH.
    destruct (sphere_at mid B) as [[P G] s]. cbn [mapped relabel_ctx relabel_ty relabel_tm relabel_sub sphere_at].
    now rewrite relabel_len.
Qed.
Local Lemma poles_relabel A : poles (rty A) = rctx (poles A).
Proof. unfold poles. rewrite sphere_relabel. now destruct (sphere_at false A) as [[? ?] ?]. Qed.
Local Lemma generic_relabel A : generic (rty A) = rty (generic A).
Proof. unfold generic. rewrite sphere_relabel. now destruct (sphere_at false A) as [[? ?] ?]. Qed.
Local Lemma boundary_relabel A : boundary (rty A) = rsub (boundary A).
Proof. unfold boundary. rewrite sphere_relabel. now destruct (sphere_at false A) as [[? ?] ?]. Qed.

Local Lemma variables_relabel :
  (forall t, tm_vars (rtm t) = tm_vars t) /\
  (forall s, sub_vars (rsub s) = sub_vars s).
Proof.
  pose proof (syntax_ind (head Empty_set) (fun _ => True)
    (fun t => tm_vars (rtm t) = tm_vars t)
    (fun s => sub_vars (rsub s) = sub_vars s)) as all.
  assert (both : (forall A : Ty (head Empty_set), True) /\
    (forall t, tm_vars (rtm t) = tm_vars t) /\
    (forall s, sub_vars (rsub s) = sub_vars s)).
  { apply all.
    - exact I.
    - intros. exact I.
    - intros. exact I.
    - intros. reflexivity.
    - intros D A s IH. exact IH.
    - intros k ix s IH. exact IH.
    - reflexivity.
    - intros s IH t It.
      change (sub_vars (rsub s) ++ tm_vars (rtm t) = sub_vars s ++ tm_vars t).
      now rewrite IH, It. }
  exact (proj2 both).
Qed.
Local Lemma ty_vars_relabel A : ty_vars (rty A) = ty_vars A.
Proof. induction A; cbn [ty_vars relabel_ty]; rewrite ?(proj1 variables_relabel); congruence. Qed.
Local Lemma level_relabel D c : level (rctx D) c = level D c.
Proof. unfold level. rewrite relabel_lookup. destruct (lookup D c); cbn; auto using dim_relabel. Qed.
Local Lemma entry_relabel D c : Contract.entry (rctx D) c = rty (Contract.entry D c).
Proof. unfold Contract.entry. rewrite relabel_lookup. now destruct (lookup D c). Qed.
Local Lemma is_left_relabel s c : is_left (rsub s) c = is_left s c.
Proof. unfold is_left. rewrite <- relabel_sub_lookup. now destruct (sub_lookup s c). Qed.
Local Lemma to_go_relabel mark D s c : to_go mark (rctx D) (rsub s) c = to_go mark D s c.
Proof.
  unfold to_go. rewrite is_left_relabel, relabel_lookup.
  destruct (lookup D c) as [[| |]|]; reflexivity.
Qed.
Local Lemma highest_relabel D cs : highest (rctx D) cs = highest D cs.
Proof. induction cs as [|c cs IH]; cbn [highest]; [reflexivity|].
  rewrite IH. destruct (highest D cs); now rewrite ?level_relabel.
Qed.
Local Lemma next_relabel mark D s : next mark (rctx D) (rsub s) = next mark D s.
Proof.
  unfold next. rewrite relabel_len, highest_relabel. f_equal.
  apply filter_ext, to_go_relabel.
Qed.
Local Lemma gone_end_relabel mark a b :
  gone_end mark (rtm a) (rtm b) =
    option_map (fun '(y,t) => (y, rtm t)) (gone_end mark a b).
Proof. destruct a, b; cbn [relabel_tm gone_end]; try reflexivity.
  now destruct (if eqb (mark n) (mark n0) then n <? n0 else mark n).
Qed.
Local Lemma set_var_relabel n y u : rsub (set_var n y u) = set_var n y (rtm u).
Proof.
  unfold set_var. rewrite arguments_relabel, map_map. f_equal.
  apply map_ext. intros i. now destruct (i =? y).
Qed.
Local Lemma put_relabel n y c u r : rsub (put n y c u r) = put n y c (rtm u) (rtm r).
Proof.
  unfold put. rewrite arguments_relabel, map_map. f_equal.
  apply map_ext. intros i. now destruct (i =? c), (i =? y).
Qed.

Local Abbreviation cv := (proj1 (relabel_substitution label)).
Local Abbreviation comp_relabel := (proj2 (proj2 (relabel_substitution label))).
Local Definition reflects (r : Ty (head Empty_set) -> Tm (head Empty_set) -> Tm (head Empty_set))
  (r' : Ty (head declaration_name) -> Tm (head declaration_name) -> Tm (head declaration_name)) :=
  forall B u, rtm (r B u) = r' (rty B) (rtm u).
Local Lemma step_relabel r r' : reflects r r' ->
  forall n y c B u, rsub (step r n y c B u) = step r' n y c (rty B) (rtm u).
Proof. intros natural. intros. unfold step. now rewrite put_relabel, natural, cv, set_var_relabel. Qed.
Local Lemma take_relabel r r' : reflects r r' -> forall mark D s c,
  take r' mark (rctx D) (rsub s) c = option_map rsub (take r mark D s c).
Proof.
  intros natural mark D s c. unfold take. rewrite entry_relabel, <- cv.
  destruct (subst_ty (Contract.entry D c) s) as [| |B a b]; cbn [relabel_ty]; try reflexivity.
  rewrite gone_end_relabel.
  destruct (gone_end mark a b) as [[y u]|]; cbn [option_map]; [|reflexivity].
  change ((if is_in y (tm_vars (rtm u)) || is_in c (ty_vars (rty (eqv B a b)))
    then None else Some (compose (rsub s) (step r' (len (rctx D)) y c (rty B) (rtm u)))) =
    option_map rsub (if is_in y (tm_vars u) || is_in c (ty_vars (eqv B a b))
      then None else Some (compose s (step r (len D) y c B u)))).
  rewrite (proj1 variables_relabel), ty_vars_relabel, relabel_len.
  destruct (_ || _); cbn [option_map]; [reflexivity|].
  now rewrite comp_relabel, (step_relabel r r' natural).
Qed.
Local Lemma reduce_relabel r r' : reflects r r' -> forall mark fuel D s,
  reduce r' mark fuel (rctx D) (rsub s) = option_map rsub (reduce r mark fuel D s).
Proof.
  intros natural mark fuel. induction fuel; intros D s; cbn [reduce]; rewrite next_relabel;
    destruct (next mark D s) as [c|]; try reflexivity.
  rewrite (take_relabel r r' natural).
  destruct (take r mark D s c); cbn [option_map]; [apply IHfuel|reflexivity].
Qed.
Local Definition mapped_cone (x : Ctx (head Empty_set) * Sub (head Empty_set) * Sub (head Empty_set)) :=
  let '(G,k,l) := x in (rctx G, rsub k, rsub l).
Local Lemma contract_relabel r r' : reflects r r' -> forall mark D,
  contract r' mark (rctx D) = option_map mapped_cone (contract r mark D).
Proof.
  intros natural mark D. unfold contract.
  rewrite relabel_len, <- ids_relabel, (reduce_relabel r r' natural).
  destruct (reduce r mark (len D) D (ids (len D))) as [s|]; [|reflexivity].
  cbn [option_map mapped_cone]. unfold left_over. rewrite relabel_len.
  assert (filters : filter (is_left (rsub s)) (seq 0 (len D)) = filter (is_left s) (seq 0 (len D))).
  { apply filter_ext, is_left_relabel. }
  rewrite filters. remember (filter (is_left s) (seq 0 (len D))) as xs.
  assert (renaming : rsub (arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))) =
    arguments (map (fun i => var (index_in i xs)) (seq 0 (len D)))).
  { rewrite arguments_relabel, map_map. apply f_equal, map_ext. reflexivity. }
  rewrite context_relabel, map_map, comp_relabel, renaming.
  rewrite (arguments_relabel (map var xs)), map_vars_relabel.
  do 4 f_equal. apply map_ext. intros x.
  now rewrite cv, entry_relabel, comp_relabel, renaming.
Qed.

Local Lemma pure_relabel :
  (forall A, pure_ty (rty A) = pure_ty A) /\
  (forall t, pure_tm (rtm t) = pure_tm t) /\
  (forall D, pure_ctx (rctx D) = pure_ctx D) /\
  (forall s, pure_sub (rsub s) = pure_sub s).
Proof.
  assert (all : (forall A, pure_ty (rty A) = pure_ty A) /\
    (forall t, pure_tm (rtm t) = pure_tm t) /\
    (forall D, pure_ctx (rctx D) = pure_ctx D) /\
    (forall s, pure_sub (rsub s) = pure_sub s) /\
    (forall ix : Data (head Empty_set), True)).
  { apply syntax_data_ind.
    - reflexivity.
    - intros B IB t It u Iu [|g]; [|reflexivity].
      change (pure_ty (rty B) && (pure_tm (rtm t) && pure_tm (rtm u)) =
        pure_ty B && (pure_tm t && pure_tm u)). now rewrite IB, It, Iu.
    - reflexivity.
    - reflexivity.
    - intros D _ A _ s Is. exact Is.
    - reflexivity.
    - reflexivity.
    - intros D ID A IA.
      change (pure_ctx (rctx D) && pure_ty (rty A) = pure_ctx D && pure_ty A).
      now rewrite ID, IA.
    - reflexivity.
    - intros s Is t It.
      change (pure_sub (rsub s) && pure_tm (rtm t) = pure_sub s && pure_tm t).
      now rewrite Is, It.
    - exact I.
    - intros. exact I.
    - intros. exact I.
    - intros. exact I.
    - intros. exact I. }
  intuition.
Qed.
Local Lemma reordering_relabel l keep : reordering (rsub l) (rsub keep) = rsub (reordering l keep).
Proof.
  unfold reordering. rewrite !(proj2 variables_relabel), arguments_relabel, map_map.
  now apply f_equal, map_ext.
Qed.
Local Lemma arranged_relabel G k l :
  arranged (rctx G, rsub k, rsub l) = mapped_cone (arranged (G,k,l)).
Proof.
  unfold arranged, is_pasting.
  rewrite (proj1 (proj2 (proj2 (plain_relabel label)))),
    (proj1 (proj2 (proj2 pure_relabel))).
  destruct (_ || _); [reflexivity|].
  set (cs := PasteOrder.canonical no_name (plain_ctx G)).
  assert (index_args : arguments (map (sub_lookup (rsub l)) cs) =
    rsub (arguments (map (sub_lookup l) cs))).
  { rewrite arguments_relabel, map_map. apply f_equal, map_ext. intros i. symmetry. apply relabel_sub_lookup. }
  rewrite index_args, reordering_relabel. cbn [mapped_cone].
  rewrite !comp_relabel, context_relabel, map_map, !(proj2 variables_relabel).
  apply f_equal2; [|reflexivity]. apply f_equal2; [|reflexivity].
  apply f_equal, map_ext. intros y. rewrite relabel_lookup.
  destruct (lookup G (index_in y (sub_vars l))); cbn [option_map]; [now rewrite cv|reflexivity].
Qed.
Local Lemma coherence_relabel r r' : reflects r r' -> forall D A s,
  rtm (coherence rc r D A s) = coherence rc' r' (rctx D) (rty A) (rsub s).
Proof.
  intros natural D A s. unfold coherence.
  rewrite (contract_relabel r r' natural).
  destruct (contract r all D) as [[[G k] l]|]; cbn [option_map mapped_cone]; [|reflexivity].
  rewrite arranged_relabel. destruct (arranged (G,k,l)) as [[G0 k0] keep].
  lazymatch goal with |- _ = ?rhs =>
  change (former (rc' plain_name)
    (index (rctx D) (rty A) (rctx G0) (rty (subst_ty A k0)) (rsub keep)) (rsub s) = rhs) end.
  now rewrite cv.
Qed.
Local Lemma refl_at_relabel n : reflects (refl_at rc n) (refl_at rc' n).
Proof.
  induction n as [|n IH]; intros A u; [reflexivity|].
  cbn [refl_at]. rewrite (coherence_relabel _ _ IH).
  rewrite poles_relabel, generic_relabel, boundary_relabel, relabel_len. reflexivity.
Qed.
Lemma refl_relabel : reflects (refl_ rc) (refl_ rc').
Proof. intros A u. unfold refl_. rewrite dim_relabel. apply refl_at_relabel. Qed.

Lemma ordinary_coh_relabel D A s : rtm (coh_ rc D A s) = coh_ rc' (rctx D) (rty A) (rsub s).
Proof. apply coherence_relabel, refl_relabel. Qed.
Lemma ordinary_contraction_relabel mark D :
  contraction rc' mark (rctx D) = option_map mapped_cone (contraction rc mark D).
Proof. apply contract_relabel, refl_relabel. Qed.
Lemma ordinary_full_contraction_relabel D :
  full_contraction rc' (rctx D) = option_map mapped_cone (full_contraction rc D).
Proof.
  unfold full_contraction. rewrite ordinary_contraction_relabel.
  destruct (contraction rc all D) as [[[G k] l]|]; cbn [option_map mapped_cone]; [apply f_equal, arranged_relabel|reflexivity].
Qed.

Lemma ordinary_arrow_of_relabel B a b c :
  rtm (arrow_of rc B a b c) = arrow_of rc' (rty B) (rtm a) (rtm b) (rtm c).
Proof.
  unfold arrow_of. rewrite ordinary_coh_relabel.
  rewrite poles_relabel, generic_relabel, boundary_relabel, relabel_len. reflexivity.
Qed.
Local Lemma then_relabel A x y z p q :
  rtm (then_ A x y z p q) = then_ (rty A) (rtm x) (rtm y) (rtm z) (rtm p) (rtm q).
Proof.
  unfold then_, then_ctx. rewrite poles_relabel, generic_relabel, boundary_relabel, relabel_len.
  reflexivity.
Qed.
Local Lemma unit_relabel A x : rtm (unit_ A x) = unit_ (rty A) (rtm x).
Proof. unfold unit_. rewrite poles_relabel, generic_relabel, boundary_relabel, relabel_len. reflexivity. Qed.
Lemma ordinary_inverse_context_relabel A : rctx (inverse_ctx A) = inverse_ctx (rty A).
Proof.
  unfold inverse_ctx, data_ctx. rewrite poles_relabel, relabel_len.
  cbn [relabel_ctx relabel_ty].
  fold (relabel_tm label).
  rewrite !then_relabel, !unit_relabel. reflexivity.
Qed.
Print Assumptions ordinary_full_contraction_relabel.
Print Assumptions ordinary_arrow_of_relabel.
