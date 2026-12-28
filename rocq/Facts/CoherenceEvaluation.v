(* Sound evaluation of terms and types in the coherence checker. *)
From CaTTExp.Checker Require Import Decide.
From CaTTExp.Facts Require Import CheckerLists Equality ContractionChecks PastingChecks GeneratorChecks.
Import ListNotations.

Lemma pasting_b_sound D xs : pasting_b D xs = true -> pasting D xs.
Proof. apply is_pasting_sound. Qed.

Lemma names_sound Xs ns : names Xs = Some ns -> Xs = map var ns.
Proof.
  revert ns. induction Xs as [|X Xs IH]; intros ns; cbn [names].
  - intros [= <-]. reflexivity.
  - destruct X as [x| | | | | | | | |]; try discriminate.
    destruct (names Xs) as [ys|]; [|discriminate].
    intros [= <-]. cbn [map]. now rewrite (IH ys eq_refl).
Qed.

Lemma all_to_b_sound A : all_to_b A = true -> all_to A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [all_to_b all_to].
  - discriminate.
  - exact (fun _ => I).
  - rewrite andb_true_iff, eqk_eq. intros [kind body]. split; [exact kind|now apply IH].
Qed.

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

Section Evaluation.
Context (find_map_sound : forall D xs Xs Z z,
  NoDup xs -> pasting D xs -> find_map D xs Xs Z = Some z ->
  exactly_one (is_map D xs Xs Z) z).
Context (find_cell_sound : forall D xs g Xs Z n a b z,
  NoDup xs -> pasting D xs -> find_cell D xs g Xs Z (S n) a b = Some z ->
  exactly_one (is_cell D xs g Xs Z (S n) a b) z).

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

End Evaluation.
