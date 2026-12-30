(* The object projected by each of these builders occurs in its source syntax. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import DiskProjectionSubstitution PlacesAmbientComma
  PlacesAmbientOrdinaryComma SliceProjectionSteps SourceSubstitution Substitution.
From CaTTExp.Facts Require Import RelativePlacementSupport.
Import ListNotations.

Lemma observed_comma_arguments f flip g N X P n x j :
  observed_term f (gen (comma_ob_sg flip g N X P n x) j) ->
  observed_term f N /\ observed_term f X /\ observed_term f P /\ observed_term f n /\ observed_term f x.
Proof.
  unfold observed_term. rewrite comma_gen_substitution. intro same.
  pose proof (f_equal (fun t => match t with gen Q _ => Q | _ => top_sg end) same) as signatures.
  apply comma_ob_sg_same_orientation in signatures. exact (Logic.proj2 signatures).
Qed.

Local Definition tensor_inputs P :=
  match entries P with
  | field (maps [A; B] _) _ :: _ => [unwk 1 A; unwk 1 B]
  | _ => []
  end.

Local Lemma tensor_inputs_exact A B :
  tensor_inputs (tensor_sg A B) = [A; B].
Proof. change ([unwk 1 (wk 1 A); unwk 1 (wk 1 B)] = [A; B]). now rewrite !unwk_wk. Qed.

Lemma observed_tensor_arguments f A B :
  observed_term f (tensor A B) -> observed_term f A /\ observed_term f B.
Proof.
  unfold tensor. rewrite observed_generated_signature. unfold observed_signature.
  rewrite tensor_signature_substitution. intro same. apply (f_equal tensor_inputs) in same.
  rewrite !tensor_inputs_exact in same. injection same as A_eq B_eq. now split.
Qed.

Lemma observed_disk_argument f flip S k :
  observed_term f (with_disk flip S k) -> observed_term f S.
Proof.
  unfold with_disk. destruct flip; intro observed; apply observed_tensor_arguments in observed;
    [exact (Logic.proj2 observed)|exact (Logic.proj1 observed)].
Qed.

Lemma observed_disk_list_argument f flip S k :
  Forall (observed_term f) (on_disk flip S k) -> observed_term f S.
Proof.
  destruct flip; unfold on_disk; intro observed;
    [exact (Forall_inv (Forall_inv_tail observed))|exact (Forall_inv observed)].
Qed.

Local Definition comma_object_legs P :=
  match entries P with
  | _ :: field (maps [_] B) _ :: field (maps [_] A) _ :: _ => [unwk 1 A; unwk 2 B]
  | _ => []
  end.

Local Lemma star_comma_object_legs flip N X F x M G r :
  comma_object_legs (star_comma_sg flip N X F x M G r) =
    if flip then [X; N] else [N; X].
Proof.
  destruct flip.
  - change ([unwk 1 (wk 1 X); unwk 2 (wk 2 N)] = [X; N]). now rewrite !unwk_wk.
  - change ([unwk 1 (wk 1 N); unwk 2 (wk 2 X)] = [N; X]). now rewrite !unwk_wk.
Qed.

Lemma observed_star_comma_objects f flip N X F x M G r j :
  observed_term f (gen (star_comma_sg flip N X F x M G r) j) ->
  observed_term f N /\ observed_term f X.
Proof.
  rewrite observed_generated_signature. unfold observed_signature.
  rewrite star_comma_sg_ambient_substitution. intro same.
  apply (f_equal comma_object_legs) in same. rewrite !star_comma_object_legs in same.
  destruct flip; injection same as first second; now split.
Qed.

Local Definition comma_families (flip : bool) (P : sg) :=
  match entries P with
  | star_cell _ (pulled _ _ _ F) (pulled _ _ _ G) _ _ :: _ =>
      if flip then (G,F) else (F,G)
  | _ => (Fam Cart Before [], Fam Cart Before [])
  end.

Local Lemma star_comma_families flip N X F x M G r :
  comma_families flip (star_comma_sg flip N X F x M G r) = (wk_fam 3 F, wk_fam 3 G).
Proof. now destruct flip. Qed.

Lemma observed_star_comma_families f flip N X F x M G r i :
  observed_term f (gen (star_comma_sg flip N X F x M G r) i) ->
  observed_family f F /\ observed_family f G.
Proof.
  rewrite observed_generated_signature. unfold observed_signature, observed_family.
  rewrite star_comma_sg_ambient_substitution. intro same.
  apply (f_equal (comma_families flip)) in same.
  rewrite !star_comma_families in same. injection same as first second.
  split; now apply (observed_weakened_family_injective 3).
Qed.
