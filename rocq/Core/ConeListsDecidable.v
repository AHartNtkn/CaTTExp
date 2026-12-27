(* The rows of cones of operations on a list (Core/ConeLists.v) fall in the rank of
   Core/RuleDecidable.v. The heads of a row stand in the order form, then the generic maps
   and the lift, then its cells, (unit) and (unit-β), all at the same signature. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.ConeLists Core.CheckerComplete Core.RuleDecidable.
Import ListNotations.

Definition cl_bonus (b : cl_name) : nat := match b with
  | cl_form _ => 0 | cl_gen _ _ | cl_lift _ _ => 1 | cl_cell _ _ _ => 2 | cl_unit _ _ => 3 | cl_unit_beta _ _ => 4 end.

Section Fall.
Context {K : Type} (mm : mm_name -> K) (view : K -> option mm_name) (cell : coh_name -> K) (cl : cl_name -> K) (bonus : K -> nat) (cap : nat) (weight : K -> Data K -> nat -> nat -> nat).
Hypothesis flat : forall n, bonus (mm (mm_list n)) = 0.
Hypothesis flat_nil : bonus (mm mm_nil) = 0.
Hypothesis plain_low : bonus (cell plain_name) = 0.
Hypothesis order : forall b, bonus (cl b) = cl_bonus b.
Hypothesis room : 1 <= cap.
(* These heads count nothing more of their index. *)
Hypothesis none_cell : forall c ix a b, weight (cell c) ix a b = 0.
Hypothesis none_mm : forall m ix a b, weight (mm m) ix a b = 0.
Hypothesis none_cl : forall c ix a b, weight (cl c) ix a b = 0.
Local Abbreviation tm := (h_tm bonus cap weight). Local Abbreviation ty := (h_ty bonus cap weight).
Local Abbreviation cx := (h_ctx bonus cap weight). Local Abbreviation su := (h_sub bonus cap weight).
Local Notation below n := (Forall (fun t => tm t <= n)).

Lemma below_vars n l : below n (map (@var K) l).
Proof. apply forall_map. intros i. apply Nat.le_0_l. Qed.
Lemma sl_low n ts : below n ts -> su (sl ts) <= n.
Proof. exact (h_arguments bonus cap weight n ts). Qed.
Lemma fold_low n As : forall G, cx G <= n -> Forall (fun A => ty A <= n) As -> cx (fold_left extend As G) <= n.
Proof.
  induction As as [|A As IH]; intros G l a; [exact l|]. inversion a; subst. cbn [fold_left]. apply IH; [|assumption].
  change (Nat.max (cx G) (ty A) <= n). lia.
Qed.
Lemma stars_low m : forall n G, cx G <= n -> cx (fold_left extend (repeat star m) G) <= n.
Proof. intros n G l. apply fold_low; [exact l|]. induction m; cbn [repeat]; constructor; [apply Nat.le_0_l|assumption]. Qed.
Lemma lst_low n ts : 1 <= n -> below n ts -> tm (lst mm ts) <= n.
Proof.
  intros o all. destruct ts as [|t [|u ts]].
  - change (Nat.max (bonus (mm mm_nil) + S (weight (mm mm_nil) d_nil 0 0)) 0 <= n). rewrite flat_nil, none_mm. lia.
  - now inversion all.
  - change (Nat.max (bonus (mm (mm_list (length (t :: u :: ts) - 2))) + S (weight (mm (mm_list (length (t :: u :: ts) - 2))) d_nil 0 0)) (su (sl (t :: u :: ts))) <= n). rewrite flat, none_mm. pose proof (sl_low n _ all). lia.
Qed.
Lemma arr_low n A t u g : ty A <= n -> tm t <= n -> tm u <= n -> ty (arrg A t u g) <= n.
Proof. intros. change (Nat.max (ty A) (Nat.max (tm t) (tm u)) <= n). lia. Qed.
Lemma eqv_low_ n A t u : ty A <= n -> tm t <= n -> tm u <= n -> ty (eqv A t u) <= n.
Proof. exact (arr_low n A t u 0). Qed.
Lemma take_low q E : cx (take q E) <= cx E.
Proof. induction E as [|E IH A]; [destruct q; apply le_n|]. cbn [take]. destruct (Nat.leb _ _); [apply le_n|]. change (cx (take q E) <= Nat.max (cx E) (ty A)). lia. Qed.
Lemma lookup_low E i A : lookup E i = Some A -> ty A <= cx E.
Proof.
  induction E as [|E IH B]; cbn [lookup]; [discriminate|]. change (cx (extend E B)) with (Nat.max (cx E) (ty B)).
  destruct (Nat.eqb i (len E)); [intros [= <-]; lia|]. intros e. specialize (IH e). lia.
Qed.

(* The parts of an operation come from the signature. *)
Lemma terms_low s : below (su s) (terms_of s).
Proof.
  induction s as [|s IH t]; cbn [terms_of]; [constructor|]. change (su (sub_extend s t)) with (Nat.max (su s) (tm t)). apply Forall_app. split; [|constructor; [lia|constructor]].
  revert IH. apply Forall_impl. intros u l. lia.
Qed.
Lemma items_low S : below (tm S) (items view S).
Proof.
  assert (one : below (tm S) [S]) by (constructor; [apply le_n|constructor]).
  destruct S as [i|D A s|k [] s]; try exact one. unfold items. destruct (view k) as [[]|]; try exact one;
    (generalize (terms_low s); apply Forall_impl; intros u l; change (tm (former k d_nil s)) with (Nat.max (bonus k + S (weight k d_nil 0 0)) (su s)); lia).
Qed.
Lemma split_low n q ts : below n ts -> forall l r, split_at q ts = Some (l, r) -> below n l /\ below n r.
Proof.
  induction 1 as [|t ts here all IH]; cbn [split_at]; [discriminate|]. intros l r. destruct (ConeLists.is_var q t).
  - destruct (existsb _ _); [discriminate|]. intros [= <- <-]. split; [constructor|]. assumption.
  - destruct (uses_from q t); [discriminate|]. destruct (split_at q ts) as [[l0 r0]|]; [|discriminate]. intros [= <- <-]. destruct (IH _ _ eq_refl). split; [now constructor|assumption].
Qed.
Definition op_low n (o : list (Tm K) * list (Tm K) * Tm K) : Prop := let '(l, r, T) := o in below n l /\ below n r /\ tm T <= n.
Lemma op_parts_low q A o : op_parts view q A = Some o -> op_low (ty A) o.
Proof.
  destruct A as [|[| |] t u [|]|]; try discriminate. cbn [op_parts]. destruct (uses_from q u); [discriminate|]. destruct (split_at q (items view t)) as [[l r]|] eqn:e; [|discriminate].
  intros [= <-]. change (ty (arr star t u)) with (Nat.max 0 (Nat.max (tm t) (tm u))).
  assert (all : below (Nat.max 0 (Nat.max (tm t) (tm u))) (items view t)) by (generalize (items_low t); apply Forall_impl; intros x h; lia).
  destruct (split_low _ q _ all l r e). split; [assumption|split; [assumption|lia]].
Qed.
Lemma all_some_low {X Y} (P : Y -> Prop) (f : X -> option Y) xs : (forall x y, f x = Some y -> P y) -> forall ys, all_some_l (map f xs) = Some ys -> Forall P ys.
Proof.
  intros h. induction xs as [|x xs IH]; cbn [map all_some_l]; [intros ys [= <-]; constructor|]. intros ys. destruct (f x) eqn:e; [|discriminate].
  destruct (all_some_l _) as [zs|]; [|discriminate]. intros [= <-]. constructor; [eauto|now apply IH].
Qed.
Lemma ops_low q E ops : cl_ops view q E = Some ops -> Forall (op_low (cx E)) ops.
Proof.
  unfold cl_ops. destruct (_ && _); [|discriminate]. apply all_some_low. intros j [[l r] T] e. destruct (lookup E j) as [A|] eqn:here; [|discriminate].
  apply op_parts_low in e as (a & b & c). apply lookup_low in here. repeat split; [revert a|revert b|lia]; apply Forall_impl; intros x h; lia.
Qed.
Lemma op_at_low n q E ops j o : cl_ops view q E = Some ops -> nth_error ops j = Some o -> cx E <= n -> op_low n o.
Proof.
  intros e here l. pose proof (proj1 (Forall_forall _ _) (ops_low q E ops e) o (nth_error_In _ _ here)) as h. destruct o as [[a b] T]. destruct h as (x & y & z).
  repeat split; [revert x|revert y|lia]; apply Forall_impl; intros t g; lia.
Qed.
Lemma lift_ctx_low n q E m ops : 1 <= n -> cx E <= n -> cl_ops view q E = Some ops -> cx (lift_ctx mm q E m ops) <= n.
Proof.
  intros o l e. unfold lift_ctx. apply fold_low; [apply stars_low; pose proof (take_low q E); lia|].
  apply Forall_map. generalize (ops_low q E ops e). apply Forall_impl. intros [[a b] T] (x & y & z).
  apply arr_low; [apply Nat.le_0_l| |lia]. apply lst_low; [exact o|]. repeat (apply Forall_app; split); [revert x|apply below_vars|revert y]; apply Forall_impl; intros t g; lia.
Qed.

(* υ_d after a list: the coherence over a tree of dimension 1 *)
Lemma objlist_low vs : tm (objlist mm vs) <= 1.
Proof.
  unfold objlist. destruct vs as [|v [|w vs]]; simpl; rewrite ?flat, ?flat_nil, ?none_mm; [lia|lia|].
  unfold sub_of. enough (e : forall l, su (sub_rev l) = 0) by (rewrite e; lia). induction l as [|x l IH]; simpl; [reflexivity|]. now rewrite IH.
Qed.
Lemma hom_low vs z : ty (hom mm vs z) <= 1.
Proof. apply arr_low; [apply Nat.le_0_l|apply objlist_low|apply Nat.le_0_l]. Qed.
Lemma dims_stars m : forall G, dims (K := K) (fold_left extend (repeat star m) G) = dims G.
Proof. induction m as [|m IH]; intros G; cbn [repeat fold_left]; [reflexivity|]. rewrite IH. cbn [dims dim]. lia. Qed.
Lemma after_low n m ws l r U T f g : cap + 2 <= n -> below n ws -> below n l -> below n r -> tm U <= n -> tm T <= n -> tm f <= n -> tm g <= n ->
  tm (after mm cell m ws l r U T f g) <= n.
Proof.
  intros o a1 a2 a3 a4 a5 a6 a7. unfold after, coh_.
  assert (s : su (sl (l ++ ws ++ [U] ++ r ++ [T; f; g])) <= n) by (apply sl_low; repeat (apply Forall_app; split); auto).
  assert (d : dims (tree mm m l r) <= 1) by (unfold tree; cbn [fold_left dims]; rewrite dims_stars; cbn; lia).
  assert (h : cx (tree mm m l r) <= 1) by (unfold tree; apply fold_low; [apply stars_low, Nat.le_0_l|apply Forall_cons; [apply hom_low|apply Forall_cons; [apply hom_low|apply Forall_nil]]]).
  assert (q : calm_ctx bonus cap weight (tree mm m l r)) by (unfold tree; cbn [fold_left]; repeat apply calm_extend; try (now apply low_calm); apply calm_stars).
  eapply Nat.le_trans; [apply (h_coherence cell bonus cap weight plain_low none_cell _ _ _ _ (cap + 1) q)|]; [|lia|pose proof (hom_low (seq 0 (length l + m) ++ seq (S (length l + m)) (length r)) (length l + m + length r + 1)) as z; unfold tree_ty; lia|lia|lia].
  intros B u c l1 l2 l3. eapply Nat.le_trans; [now apply refl_height|]. lia.
Qed.

Theorem cones_fall b ix r : cl_rows mm view cell cl b ix = Some r -> falls_at bonus cap weight (cl b) ix r.
Proof.
  destruct (high_is bonus cap weight) as (h1 & _ & h3 & _). unfold falls_at, high_premise. rewrite h1, h3.
  destruct ix as [|E [|] rest| | |]; try discriminate.
  set (R := S (Nat.max (cx E) (cap + dims E))).
  assert (forms : forall b s n, cl_bonus b + R <= n -> su s <= n -> tm (at_ cl b E s) <= n).
  { intros b0 s n x y. change (Nat.max (bonus (cl b0) + S (Nat.max (Nat.max (Nat.max (cx E) 0) (cap + dims E)) (weight (cl b0) (d_ctx E [] d_nil) (cx E) (Nat.max (cx E) 0)))) (su s) <= n). rewrite order, none_cl. unfold R in x. lia. }
  assert (vars : forall n m, su (ids m) <= n) by (intros n m; rewrite h_ids; apply Nat.le_0_l).
  assert (e0 : cx E < R /\ cap < R) by (unfold R; lia). destruct e0 as [e0 e1].
  assert (app3 : forall n l u r, below n l -> below n u -> below n r -> below n (l ++ u ++ r)) by (intros; repeat (apply Forall_app; split); assumption).
  assert (one : forall n u, tm u <= n -> below n [u]) by (intros; constructor; [assumption|constructor]).
  assert (up : forall q ops j l r T n, cl_ops view q E = Some ops -> nth_error ops j = Some (l, r, T) -> R <= n -> below n l /\ below n r /\ tm T <= n)
    by (intros q ops j l r0 T n e here x; exact (op_at_low n q E ops j (l, r0, T) e here ltac:(lia))).
  (* The types of υ_d ∘ ⟪L⃗, f, R⃗⟫ ≡ σ_d *)
  assert (cells : forall q m ops j l r T f p n, cl_ops view q E = Some ops -> nth_error ops j = Some (l, r, T) -> S R <= n -> tm f <= n ->
    let ws := map var (seq q m) in ty (eqv (arr star (lst mm (l ++ ws ++ r)) T) (after mm cell m ws l r (at_ cl (cl_form q) E (ids q)) T f (at_ cl (cl_gen q j) E (ids q))) (var p)) <= n).
  { intros q m ops j l r0 T f p n e here x y ws. assert (a0 : below n ws) by apply below_vars. destruct (up q ops j l r0 T n e here ltac:(lia)) as (a1 & a2 & a3).
    apply eqv_low_; [apply arr_low; [apply Nat.le_0_l|apply lst_low; [lia|]; now apply app3|exact a3]| |apply Nat.le_0_l].
    apply after_low; [lia|exact a0|exact a1|exact a2|apply forms; [cbn [cl_bonus]; lia|auto]|exact a3|exact y|apply forms; [cbn [cl_bonus]; lia|auto]]. }
  destruct rest as [| |C [| | | |]| |]; try discriminate; cbn [cl_rows].
  - change (rank bonus cap weight (cl b) (d_ctx E [] d_nil)) with (bonus (cl b) + S (Nat.max (Nat.max (Nat.max (cx E) 0) (cap + dims E)) (weight (cl b) (d_ctx E [] d_nil) (cx E) (Nat.max (cx E) 0)))). rewrite order, none_cl, !Nat.max_0_r. fold R.
    destruct b as [q|q j|q m|q m j|q m|q m]; try discriminate; destruct (cl_ops view q E) as [ops|] eqn:e; try discriminate.
    + intros [= <-]. cbn [arity result premises cl_bonus]. pose proof (take_low q E). repeat split; [lia|apply Nat.lt_0_succ|]. apply Forall_cons; [rewrite h3; lia|constructor].
    + destruct (nth_error ops j) as [[[l r0] T]|] eqn:here; [|discriminate]. intros [= <-]. cbn [arity result premises cl_bonus]. pose proof (take_low q E).
      destruct (up q ops j l r0 T R e here (le_n _)) as (a1 & a2 & a3). split; [lia|split; [|apply Forall_cons; [rewrite h3; lia|constructor]]].
      apply le_n_S. apply arr_low; [apply Nat.le_0_l|apply lst_low; [lia|]; apply (app3 R l [at_ cl (cl_form q) E (ids q)] r0); [exact a1|apply one, forms; [apply le_n|auto]|exact a2]|exact a3].
    + intros [= <-]. cbn [arity result premises cl_bonus]. pose proof (lift_ctx_low R q E m ops ltac:(lia) ltac:(lia) e). split; [lia|split; [|apply Forall_cons; [rewrite h3; lia|constructor]]].
      apply le_n_S. apply arr_low; [apply Nat.le_0_l|apply lst_low; [lia|apply below_vars]|apply forms; auto].
    + destruct (nth_error ops j) as [[[l r0] T]|] eqn:here; [|discriminate]. intros [= <-]. cbn [arity result premises cl_bonus]. pose proof (lift_ctx_low R q E m ops ltac:(lia) ltac:(lia) e).
      split; [lia|split; [|apply Forall_cons; [rewrite h3; lia|constructor]]]. apply le_n_S. apply (cells q m ops j l r0 T); auto.
  - set (R' := S (Nat.max (Nat.max (cx E) (Nat.max (ty C) 0)) (cap + dims E))). assert (r1 : R <= R' /\ ty C < R') by (unfold R, R'; lia). destruct r1 as [r1 r2].
    assert (e0' : forall b, rank bonus cap weight (cl b) (d_ctx E [] (d_ty C d_nil)) = bonus (cl b) + R') by (intros b'; unfold rank; rewrite none_cl, Nat.max_0_r; reflexivity). rewrite e0'. rewrite order.
    destruct b as [q|q j|q m|q m j|q m|q m]; try discriminate; destruct (cl_ops view q E) as [ops|] eqn:e; try discriminate;
      match goal with |- context [is_ty ?u C] => set (ucx := u) end;
      match goal with |- context [subst_ty C ?s] => set (lsub := s) end;
      (assert (u1 : cx ucx <= S R) by (unfold ucx; apply fold_low; [change (Nat.max (cx (lift_ctx mm q E m ops)) (ty (arr star (lst mm (map var (seq q m))) (at_ cl (cl_form q) E (ids q)))) <= S R);
           apply Nat.max_lub; [apply lift_ctx_low; [lia|lia|exact e]|apply arr_low; [apply Nat.le_0_l|apply lst_low; [lia|apply below_vars]|apply forms; [cbn [cl_bonus]; lia|auto]]]
         |apply forall_map; intros j; destruct (nth_error ops j) as [[[l r0] T]|] eqn:here; [apply (cells q m ops j l r0 T); auto; apply Nat.le_0_l|apply Nat.le_0_l]]));
      (assert (u2 : su lsub <= S (S R)) by (unfold lsub; apply sl_low, app3; [apply below_vars|apply one; apply forms; [cbn [cl_bonus]; lia|auto]|apply forall_map; intros j; apply forms; [cbn [cl_bonus]; lia|auto]]));
      pose proof (proj1 (h_subst bonus cap weight) C lsub) as u3; pose proof (lift_ctx_low R q E m ops ltac:(lia) ltac:(lia) e) as u4;
      intros [= <-]; cbn [arity result premises cl_bonus];
      (split; [|split; [|repeat apply Forall_cons; [| |constructor]; rewrite ?h1, ?h3; lia]]).
    + change (Nat.max (cx ucx) (ty (subst_ty C lsub)) < 3 + R'). lia.
    + lia.
    + change (Nat.max (cx (lift_ctx mm q E m ops)) (ty (subst_ty C lsub)) < 4 + R'). lia.
    + apply le_n_S. apply eqv_low_; [lia| |apply Nat.le_0_l].
      change (Nat.max (rank bonus cap weight (cl (cl_unit q m)) (d_ctx E [] (d_ty C d_nil))) (Nat.max (su lsub) 0) <= 3 + R'). rewrite e0', order. cbn [cl_bonus]. lia.
Qed.
End Fall.
