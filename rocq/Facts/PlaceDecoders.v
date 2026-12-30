From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import Equality.

Lemma comma_args_sound flip P g N X Q a x :
  comma_args flip P = Some (g, N, X, Q, a, x) ->
  P = comma_ob_sg flip g N X Q a x.
Proof.
  unfold comma_args.
  destruct (entries P) as [|e1 es]; [discriminate|].
  destruct e1 as [| | |A r| | | | | | |]; try discriminate.
  destruct A as [| |k h A u v]; try discriminate.
  destruct k; try discriminate.
  destruct A as [|Ws R|]; try discriminate.
  destruct es as [|e2 es]; [discriminate|].
  destruct e2 as [| | |B s| | | | | | |]; try discriminate.
  destruct B as [|Ys L'|]; try discriminate.
  destruct es as [|e3 es]; [discriminate|].
  destruct e3 as [| | |D t| | | | | | |]; try discriminate.
  destruct D as [|Xs L|]; try discriminate.
  destruct es as [|e4 es]; [discriminate|].
  destruct e4; try discriminate.
  destruct es; try discriminate.
  destruct flip;
    match goal with
    | |- (if ?test then _ else _) = _ -> _ =>
        destruct test eqn:same; [|discriminate]
    end;
    intro H; injection H as <- <- <- <- <- <-; now apply eqsg_eq.
Qed.

Local Lemma star_comma_at_sound P X r flip F G args :
  star_comma_at P X r flip F G = Some args ->
  let '(flip, N, F, x, M, G) := args in P = star_comma_sg flip N X F x M G r.
Proof.
  unfold star_comma_at.
  destruct F as [sourceN u N F| |]; try discriminate.
  destruct u; try discriminate.
  destruct G as [sourceM v M G| |]; try discriminate.
  cbn beta iota zeta.
  match goal with
  | |- (if ?test then _ else _) = _ -> _ =>
      destruct test eqn:same; [|discriminate]
  end.
  intro H. injection H as <-. now apply eqsg_eq.
Qed.

Lemma star_comma_args_sound P X flip N F x M G :
  star_comma_args P X = Some (flip, N, F, x, M, G) ->
  exists r, P = star_comma_sg flip N X F x M G r.
Proof.
  unfold star_comma_args.
  destruct (entries P) as [|e1 es]; [discriminate|].
  destruct e1 as [| | | | | | |k U V r bs| | |]; try discriminate.
  destruct k; try discriminate.
  destruct bs; try discriminate.
  destruct es as [|e2 es]; [discriminate|].
  destruct e2; try discriminate.
  destruct es as [|e3 es]; [discriminate|].
  destruct e3; try discriminate.
  destruct es as [|e4 es]; [discriminate|].
  destruct e4; try discriminate.
  destruct es; try discriminate.
  destruct (star_comma_at P X r false U V) as [args|] eqn:H.
  - intro E. injection E as ->. exists r. exact (star_comma_at_sound _ _ _ _ _ _ _ H).
  - intro E. exists r. exact (star_comma_at_sound _ _ _ _ _ _ _ E).
Qed.

Lemma els_sound hid i F : In (i, F) (els hid) -> el_of hid i = Some F.
Proof.
  unfold els. intros H. apply in_flat_map in H as (j & _ & H).
  destruct (el_of hid j) as [G|] eqn:el; [|contradiction].
  destruct H as [H|[]]. injection H as <- <-. exact el.
Qed.

Lemma el_total_is_variable hid i F :
  el_of hid i = Some F -> exists j, fam_total F = var j.
Proof.
  unfold el_of. destruct (locate hid i) as [[[[later e] older] slot]|]; [|discriminate].
  destruct later as [|companion later]; [discriminate|].
  destruct companion; try discriminate.
  - destruct later as [|companion later]; [discriminate|].
    destruct companion; try discriminate. destruct e; try discriminate.
    intros [= <-]. now eexists.
  - destruct e; try discriminate. intros [= <-]. now eexists.
Qed.
