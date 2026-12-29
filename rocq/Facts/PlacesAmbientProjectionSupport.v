(* Some projection shapes display the object and base in the terms that
   remain after an ambient substitution. *)
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PlacesAmbientOrdinaryComma SourceSubstitution
  StructureSourceWeakening Substitution.

Local Definition coherence_args t := match t with coh _ _ args => args | _ => [] end.

Lemma ambient_coherence_argument k t a :
  over_ctx k t -> In a (coherence_args t) -> over_ctx k a.
Proof.
  intros [u <-] member. destruct u; try contradiction.
  change (In a (map (wk k) s)) in member. apply in_map_iff in member.
  destruct member as (x & <- & _). now exists x.
Qed.

Lemma ambient_identity_object k X : over_ctx k (id_ob X) -> over_ctx k X.
Proof.
  intro ambient. apply (ambient_coherence_argument _ _ _ ambient). now left.
Qed.

Lemma ambient_composite_support k X Y Z p q :
  over_ctx k (thenm X Y Z p q) -> over_ctx k X /\ over_ctx k Z.
Proof.
  intro ambient. split.
  - apply (ambient_coherence_argument _ _ X ambient). change (In X [q; p; X; Z; Y]). now do 2 right; left.
  - apply (ambient_coherence_argument _ _ Z ambient). change (In Z [q; p; X; Z; Y]). now do 3 right; left.
Qed.

Local Definition ambient_retraction k j := var (k + (j - k)).

Local Lemma ambient_retraction_iff k t : over_ctx k t <-> sub (ambient_retraction k) t = t.
Proof.
  split.
  - apply PlacesAmbientOrdinaryComma.sub_over_ctx_unchanged.
    intros j above. unfold ambient_retraction. now replace (k + (j - k)) with j by lia.
  - intro same. exists (sub (fun j => var (j - k)) t).
    transitivity (sub (ambient_retraction k) t); [|exact same].
    rewrite wk_as_sub. apply sub_tm_comp. intro j. reflexivity.
Qed.

Local Definition pull_base t :=
  match t with
  | gen P _ =>
    match nth_error (entries P) 1 with
    | Some (field (maps [_] S_) _) => Some (unwk 2 S_)
    | _ => None
    end
  | _ => None
  end.

Local Lemma pull_displayed_base E S_ X p u j : pull_base (gen (pull_sg E S_ X p u) j) = Some S_.
Proof. change (Some (unwk 2 (wk 2 S_)) = Some S_). now rewrite unwk_wk. Qed.

Lemma ambient_pull_source k E S_ X p u j :
  over_ctx k (gen (pull_sg E S_ X p u) j) -> over_ctx k S_.
Proof.
  rewrite !ambient_retraction_iff. intro same.
  rewrite subst_pull_part in same. apply (f_equal pull_base) in same.
  now rewrite !pull_displayed_base in same; injection same.
Qed.

Lemma ambient_generated_index_support k P i j :
  over_ctx k (gen P i) -> over_ctx k (gen P j).
Proof.
  intros [u same]. destruct u; try discriminate same.
  assert (signature : wk_sg k S = P).
  { now injection same. }
  exists (gen S j). change (gen (wk_sg k S) j = gen P j). now rewrite signature.
Qed.

Lemma ambient_generated_over_core_support k P Z i :
  over_core Z (entries P) -> over_ctx k (gen P i) -> over_ctx k (core Z).
Proof.
  intros over [u same]. destruct u; try discriminate same.
  assert (signature : wk_sg k S = P).
  { now injection same. }
  subst P. destruct (StructureSourceWeakening.project_weakened_core _ _ _ over) as [base _].
  exists (core (unwk k Z)). now rewrite StructureSourceWeakening.core_weakening, base.
Qed.

Lemma ambient_lift_support k P args i a :
  In a args -> over_ctx k (lft P args i) -> over_ctx k (gen P 0) /\ over_ctx k a.
Proof.
  intros member [u same]. destruct u; try discriminate same.
  assert (signature : wk_sg k S = P) by now injection same.
  assert (arguments : map (wk k) s = args) by now injection same.
  split.
  - exists (gen S 0). change (gen (wk_sg k S) 0 = gen P 0). now rewrite signature.
  - rewrite <- arguments in member. apply in_map_iff in member.
    destruct member as (x & <- & _). now exists x.
Qed.
