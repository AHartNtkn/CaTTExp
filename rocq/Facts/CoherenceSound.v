(* Soundness of the checker for operation-free coherence, from evaluation to cell search. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CellChecks CheckerLists ContractionChecks GeneratorChecks
  PastingChecks Substitution TreeChecks.
Import ListNotations.

(* Reflection for operation-free syntax. *)

Local Lemma forallb_reflect_list {A} (f : A -> bool) (P : A -> Prop) xs :
  list_all A (fun x => f x = true <-> P x) xs ->
  forallb f xs = true <-> Forall P xs.
Proof.
  induction 1 as [|x head xs tail IH]; cbn [forallb].
  - split; [intros _; constructor | reflexivity].
  - rewrite andb_true_iff, head, IH.
    split; [intros [ok_x ok_xs]; now constructor | inversion 1; now split].
Qed.

Local Lemma free_checks_reflect :
  (forall A, free_ty A = true <-> operation_free_ty A) /\
  (forall t, free_tm t = true <-> operation_free t) /\
  (forall E : tel, True) /\ (forall P : sg, True) /\
  (forall e : entry, True) /\ (forall w : value, True) /\ (forall F : family, True) /\
  (forall M : contraction_motive, True) /\ (forall w : motive_value, True).
Proof.
  apply syntax_ind; intros; cbn [free_ty free_tm]; try exact I;
    try solve [split; [intros _; constructor | reflexivity]];
    try solve [split; [discriminate | inversion 1]].
  - rewrite andb_true_iff, (forallb_reflect_list _ _ _ H), H0.
    split; [intros [inputs output]; now constructor | inversion 1; now split].
  - rewrite !andb_true_iff, H, H0, H1.
    split; [intros [[base left] right]; now constructor | inversion 1; now repeat split].
  - rewrite !andb_true_iff, (forallb_reflect_list _ _ _ H), H0,
      (forallb_reflect_list _ _ _ H1).
    split; [intros [[context type] args]; now constructor | inversion 1; now repeat split].
Qed.

Lemma free_ty_reflect A : free_ty A = true <-> operation_free_ty A.
Proof. apply free_checks_reflect. Qed.

Lemma free_tm_reflect t : free_tm t = true <-> operation_free t.
Proof. apply free_checks_reflect. Qed.

(* Evaluation and unique-cell search. *)

Lemma pasting_b_sound D xs : pasting_b D xs = true -> pasting D xs.
Proof. apply is_pasting_sound. Qed.

Local Lemma evaluated_argument {A} (get : nat -> option A) n x :
  x < n -> forallb (fun o => match o with Some _ => true | None => false end)
      (map get (seq 0 n)) = true ->
  exists v, get x = Some v /\ nth x (map get (seq 0 n)) None = Some v.
Proof.
  intros bound checked.
  assert (listed : In (get x) (map get (seq 0 n))) by (apply in_map, in_seq; lia).
  rewrite forallb_forall in checked. specialize (checked _ listed).
  rewrite (@nth_indep _ _ _ None (get 0)) by now rewrite length_map, length_seq.
  rewrite map_nth, seq_nth by exact bound. cbn [Nat.add].
  destruct (get x) as [v|]; [now exists v|discriminate].
Qed.

Local Lemma eval_one_sound fuel :
  (forall D xs t z, NoDup xs -> pasting D xs -> eval fuel D xs t = Some z -> value_of D xs t z) /\
  (forall D xs A z, NoDup xs -> pasting D xs -> one fuel D xs A = Some z -> the_cell D xs A z).
Proof.
  induction fuel as [|fuel [eval_smaller one_smaller]].
  - split; discriminate.
  - split.
    + intros D xs t z fresh planar. destruct t as [x|Θ A s| | | | | | | |]; cbn [eval]; try discriminate.
      * destruct (mem x xs) eqn:occurs; [|discriminate].
        apply mem_true_iff in occurs.
        destruct (D x) as [|Us W|k g A t u] eqn:declaration.
        { intros [= <-]. now apply value_ob. }
        all: lazymatch goal with
          | |- (if all_to_b ?A then _ else _) = _ -> _ =>
              destruct (all_to_b A) eqn:directed; [|discriminate]
          end.
        all: lazymatch goal with
          | |- context [base_of (view ?A)] =>
              destruct (base_of (view A)) as [[inputs target]|] eqn:base; [|discriminate]
          end.
        all: destruct target as [Y| | | | | | | | |]; try discriminate.
        all: destruct (names inputs) as [ins|] eqn:decoded; [|discriminate].
        all: destruct (mem Y xs && forallb (fun X => mem X xs) ins) eqn:scoped; [|discriminate].
        all: intros [= <-]; apply names_sound in decoded; subst inputs;
          apply andb_true_iff in scoped as [output children]; eapply value_var with (Y := Y);
          [exact occurs| |now apply mem_true_iff|now rewrite declaration|rewrite declaration; now apply all_to_b_sound].
        all: rewrite Forall_forall; rewrite forallb_forall in children;
          intros X input; apply mem_true_iff, children, input.
      * destruct (contract Θ) as [st|] eqn:contracted; [|discriminate].
        destruct (pasting_b (now Θ st) (rest st)) eqn:pasted; [|discriminate].
        destruct (one fuel (now Θ st) (rest st) (sub_ty (kappa st) A)) as [chain|] eqn:accepted; [|discriminate].
        set (get := fun x => if mem x (rest st) then eval fuel D xs (nth x s (var 0)) else Some []).
        set (values := map get (seq 0 (length Θ))).
        destruct (forallb (fun o => match o with Some _ => true | None => false end) values) eqn:values_ok;
          [|discriminate].
        intros [= <-].
        assert (pasted_ctx : pasting (now Θ st) (rest st)) by now apply pasting_b_sound.
        eapply value_coh with (st := st) (z := chain).
        -- split; [now apply contract_sound|exact pasted_ctx].
        -- apply one_smaller; [now apply (contract_rest_nodup Θ)|exact pasted_ctx|exact accepted].
        -- intros x inside.
           pose proof (contract_rest_in_range Θ st contracted x inside) as bound.
           destruct (evaluated_argument get (length Θ) x bound values_ok) as [v [evaluated indexed]].
           change (nth x values None = Some v) in indexed. rewrite indexed.
           unfold get in evaluated. apply mem_true_iff in inside. rewrite inside in evaluated.
           now apply eval_smaller.
    + intros D xs A z fresh planar. destruct A as [|inputs T|k g A t u]; cbn [one]; try discriminate.
      * destruct T as [Z| | | | | | | | |]; try discriminate.
        destruct (names inputs) as [Xs|] eqn:decoded; [|discriminate].
        apply names_sound in decoded. subst inputs.
        intro accepted. apply one_map. now apply find_map_sound.
      * destruct (eval fuel D xs t) as [a|] eqn:t_value; [|discriminate].
        destruct (eval fuel D xs u) as [b|] eqn:u_value; [|discriminate].
        apply eval_smaller in t_value, u_value; try assumption.
        destruct k.
        -- destruct (base_of (view A)) as [[inputs target]|] eqn:base; [|discriminate].
           destruct target as [Z| | | | | | | | |]; try discriminate.
           destruct (names inputs) as [Xs|] eqn:decoded; [|discriminate].
           apply names_sound in decoded. subst inputs. intro accepted.
           eapply one_cell; [exact base|exact t_value|exact u_value|now apply find_cell_sound].
        -- destruct (perm a b) eqn:same; [|discriminate].
           intros [= <-]. eapply one_eq; [exact t_value|exact u_value|now apply perm_sound].
Qed.

Lemma eval_sound fuel D xs t z :
  NoDup xs -> pasting D xs -> eval fuel D xs t = Some z -> value_of D xs t z.
Proof. exact (proj1 (eval_one_sound fuel) D xs t z). Qed.

Lemma one_sound fuel D xs A z :
  NoDup xs -> pasting D xs -> one fuel D xs A = Some z -> the_cell D xs A z.
Proof. exact (proj2 (eval_one_sound fuel) D xs A z). Qed.

(* Soundness of the coherence check. *)

Theorem coherent_b_sound_with_one fuel
    (one_sound : forall D xs A z, NoDup xs -> pasting D xs -> one fuel D xs A = Some z -> the_cell D xs A z)
    Θ A : coherent_b fuel Θ A = true -> coherent Θ A.
Proof.
  unfold coherent_b, coherent. rewrite !andb_true_iff.
  intros [[[nonstar context] type] search].
  split; [intros ->; discriminate |].
  split.
  - apply Forall_forall. rewrite forallb_forall in context.
    intros B inside. now apply free_ty_reflect, context.
  - split; [now apply free_ty_reflect |].
    destruct (contract Θ) as [st|] eqn:contracted; [|discriminate].
    cbn zeta in search. apply andb_true_iff in search as [tree search].
    apply pasting_b_sound in tree.
    destruct (one fuel (now Θ st) (rest st) (sub_ty (kappa st) A)) as [z|] eqn:cell;
      [|discriminate].
    exists st. split.
    + split; [now apply contract_sound | exact tree].
    + exists z. apply one_sound; [now apply (contract_rest_nodup Θ) | exact tree | exact cell].
Qed.

Theorem coherent_b_sound fuel Θ A : coherent_b fuel Θ A = true -> coherent Θ A.
Proof.
  apply coherent_b_sound_with_one, one_sound.
Qed.
