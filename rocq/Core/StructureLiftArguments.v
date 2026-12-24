(* Use typing of a telescope to type its canonical lift substitution.
   Each appended argument uses an ordinary former over the original signature. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Desc.
Import ListNotations.

Section IdentityFormerSubstitution.
Context {K : Type} (T : table K) (E : Ctx K).
Local Abbreviation same := (same_name K T).
Local Abbreviation identity := (ids (len E)).

Fixpoint check_identity_former_extension n (s : Sub K) (G : Ctx K) : bool :=
  match n with
  | 0 => eqb_sub K same s identity && eqb_ctx K same G E
  | S previous =>
    match s, G with
    | sub_extend r (former k ix args), extend D A =>
      if check_identity_former_extension previous r D then
        match term_rows K T k ix with
        | Some {| premises := [is_ctx premise]; arity := input; result := B |} =>
          eqb_ctx K same premise E && eqb_ctx K same input E &&
          eqb_sub K same args identity && eqb_ty K same B (subst_ty A r)
        | _ => false
        end
      else false
    | _, _ => false
    end
  end.

Lemma check_identity_former_extension_sound n s G :
  ok_ctx K T E -> ok_ctx K T G ->
  check_identity_former_extension n s G = true ->
  ok_sub K T E s G.
Proof.
  intros signature. assert (identity_ok : ok_sub K T E identity E) by (apply ids_into; auto).
  pose proof (eqb_sound K same (same_name_sound K T)) as [eq_ty [_ [eq_ctx [eq_sub _]]]].
  revert G s.
  induction n as [|n IH]; intros G s target checked.
  - cbn [check_identity_former_extension] in checked.
    apply andb_true_iff in checked as [->%eq_sub ->%eq_ctx]. exact identity_ok.
  - destruct s as [|s [j|D B args|k ix args]]; try discriminate.
    destruct G as [|G A]; try discriminate.
    cbn [check_identity_former_extension] in checked.
    destruct (check_identity_former_extension n s G) eqn:prefix; try discriminate.
    destruct (term_rows K T k ix) as [[given input final]|] eqn:row; try discriminate.
    destruct given as [|[premise| | |] [|another rest]]; try discriminate.
    apply andb_true_iff in checked as [checked same_result].
    apply andb_true_iff in checked as [checked same_args].
    apply andb_true_iff in checked as [same_premise same_input].
    apply eq_ctx in same_premise, same_input. apply eq_sub in same_args. apply eq_ty in same_result.
    subst premise input args final.
    inversion target as [|D B prefix_ctx entry_ty]; subst D B.
    pose proof (IH G s prefix_ctx prefix) as extension.
    apply ok_snoc; [exact extension|].
    pose proof (ty_subst K T _ _ _ extension (ctx_scope K T _ prefix_ctx) _ entry_ty)
      as result_ok.
    rewrite <- (proj1 (subst_ids (len E)) (subst_ty A s)) at 1.
    eapply ok_former with (r := {| premises := [is_ctx E]; arity := E; result := subst_ty A s |}).
    + exact row.
    + constructor; [now constructor|constructor; [now constructor|constructor]].
    + exact identity_ok.
Qed.
End IdentityFormerSubstitution.

Print Assumptions check_identity_former_extension_sound.
