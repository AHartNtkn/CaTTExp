(* Substitute closed bodies for declaration fields. The ordinary former rows
   are transported by the kernel's unfolding theorem. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Kernel Core.Maps Core.Subst
  Core.Definitions Core.Pure Core.GrpdNatural Core.UniverseDeclarations Core.UniverseAvailability
  Core.MultimapDecidable.
From CaTTExp Require Core.Fill.
Import ListNotations.

Local Abbreviation K := (head declaration_name).

Section Replace.
Context (older newer : registry) (body : nat -> nat -> Tm K).

Local Abbreviation source := (declaration_table older).
Local Abbreviation target := (declaration_table newer).

Definition declaration_bodies : @definitions K := fun k =>
  match k with
  | defined (declaration_field n j) =>
      option_map (fun A => {| def_arity := empty; def_result := A; def_body := body n j |})
        (field_type older n j)
  | defined (fill_name_at f) =>
      let source_row := Fill.fill_row f in
      let G := relabel_ctx include_fill (arity source_row) in
      Some {| def_arity := G; def_result := relabel_ty include_fill (result source_row);
              def_body := former k d_nil (ids (len G)) |}
  | _ => None
  end.

Definition declaration_body_map := unfold ordinary_table declaration_bodies.
Local Abbreviation translation := declaration_body_map.
Local Abbreviation with_bodies := (with_definitions ordinary_table declaration_bodies).
Local Definition natural : Definitions.natural ordinary_table :=
  kernel_is_natural declaration_eqb declaration_eqb_sound declaration_eqb_refl.

Hypothesis bodies_typed : forall n j A, field_type older n j = Some A ->
  ok_tm K target empty (body n j) (map_ty translation A).

Local Lemma bodies_separate : separate ordinary_table declaration_bodies.
Proof.
  split.
  - intros [| | | | | | |k] ix r; try reflexivity. discriminate.
  - intros [| | | | | | |k] replacement; try discriminate.
    destruct k as [f|n j]; cbn [declaration_bodies].
    + intros found.
      apply (f_equal (option_map (@def_body K))) in found.
      cbn [option_map def_body] in found. injection found as translated.
      now rewrite <- translated.
    + destruct (field_type older n j) as [A|] eqn:entry_found; cbn [option_map]; [|discriminate].
      intros found.
      apply (f_equal (option_map (@def_body K))) in found.
      cbn [option_map def_body] in found. injection found as translated.
      rewrite <- translated.
      pose proof (ok_candidate K target _ _ _ (bodies_typed n j A entry_found)) as typed.
      destruct (body n j); [discriminate|reflexivity|reflexivity].
Qed.

Local Lemma source_rows k ix r :
  term_rows K source k ix = Some r -> term_rows K with_bodies k ix = Some r.
Proof.
  destruct k as [| | | | | | |k]; try exact (fun h => h).
  destruct k as [f|n j], ix; try discriminate.
  - exact (fun h => h).
  - cbn [term_rows declaration_table declaration_rows with_definitions declaration_bodies].
    now destruct (field_type older n j).
Qed.

Local Definition source_premises :=
  more_all source with_bodies source_rows (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl.
Local Definition source_terms :=
  more_tm source with_bodies source_rows (fun _ => eq_refl) (fun _ _ _ _ => eq_refl) eq_refl.

Local Lemma ordinary_rows k ix r :
  term_rows K ordinary_table k ix = Some r -> term_rows K target k ix = Some r.
Proof. destruct k; try exact (fun h => h). discriminate. Qed.

Local Lemma typed_fill_alias f :
  let k := defined (fill_name_at f) in
  let source_row := Fill.fill_row f in
  let A := relabel_ty include_fill (result source_row) in
  let P := relabel_ctx include_fill (arity source_row) in
  ok_all K target (given (map_row translation {| premises := []; arity := P; result := A |})) ->
  ok_tm K target (map_ctx translation P)
    (former k d_nil (ids (len P))) (map_ty translation A).
Proof.
  intros k source_row P_result P mapped.
  assert (row_fixed : map_row translation {| premises := []; arity := P; result := P_result |} =
    {| premises := []; arity := P; result := P_result |}).
  { destruct f; vm_compute; reflexivity. }
  rewrite row_fixed in mapped.
  assert (found : term_rows K target k d_nil =
    Some {| premises := []; arity := P; result := P_result |}) by reflexivity.
  destruct (itself_ok target _ _ _ found mapped) as [t [image typed]].
  unfold itself in image. rewrite found in image. injection image as <-.
  change (ok_tm K target (arity {| premises := []; arity := P; result := P_result |})
    (former k d_nil (ids (len P))) (result {| premises := []; arity := P; result := P_result |})) in typed.
  change (ok_tm K target (arity (map_row translation {| premises := []; arity := P; result := P_result |}))
    (former k d_nil (ids (len P))) (result (map_row translation
      {| premises := []; arity := P; result := P_result |}))).
  now rewrite row_fixed.
Qed.

Local Lemma ordinary_image k ix r :
  declaration_bodies k = None ->
  term_rows K ordinary_table k ix = Some r ->
  ok_all K with_bodies (given r) ->
  ok_all K target (map (map_premise translation) (given r)) ->
  { t & (tm_image translation k ix (map_data translation ix) = Some (len (arity r), t)) *
        ok_tm K target (map_ctx translation (arity r)) t (map_ty translation (result r)) }%type.
Proof.
  intros opaque found prior mapped.
  pose proof (rows_natural ordinary_table natural declaration_bodies bodies_separate _ _ _ found prior) as after.
  rewrite map_given in mapped.
  pose proof (ordinary_rows _ _ _ after) as target_found.
  destruct (itself_ok target _ _ _ target_found mapped) as [t [image typed]].
  exists t. split; [|exact typed].
  cbn [tm_image declaration_body_map unfold]. rewrite opaque.
  change (itself ordinary_table k (map_data translation ix) = Some (len (arity r), t)).
  unfold itself in image |- *. rewrite target_found in image.
  change (term_rows K ordinary_table k (map_data translation ix) =
    Some (map_row translation r)) in after.
  rewrite after.
  change (Some (len (map_ctx translation (arity r)),
    former k (map_data translation ix) (ids (len (map_ctx translation (arity r))))) =
    Some (len (arity r), t)).
  cbn [arity map_row] in image. now rewrite map_len in image.
Qed.

Local Lemma declaration_image k ix r :
  term_rows K source k ix = Some r ->
  ok_all K source (given r) ->
  ok_all K target (map (map_premise translation) (given r)) ->
  { t & (tm_image translation k ix (map_data translation ix) = Some (len (arity r), t)) *
        ok_tm K target (map_ctx translation (arity r)) t (map_ty translation (result r)) }%type.
Proof.
  intros found prior mapped.
  destruct k as [| | | | | | |k];
    try solve [eapply ordinary_image; [reflexivity|exact found|exact (source_premises _ prior)|exact mapped]].
  destruct k as [f|n j], ix; try discriminate.
  - set (fill := Fill.fill_row f).
    set (G := relabel_ctx include_fill (arity fill)).
    set (A := relabel_ty include_fill (result fill)).
    change (Some {| premises := []; arity := G; result := A |} = Some r) in found.
    injection found as <-.
    exists (former (defined (fill_name_at f)) d_nil (ids (len G))).
    split; [reflexivity|].
    exact (typed_fill_alias f mapped).
  - cbn [term_rows declaration_table declaration_rows] in found.
    destruct (field_type older n j) as [A|] eqn:entry_found; [|discriminate].
    injection found as <-. exists (body n j). split.
    + cbn [tm_image declaration_body_map unfold declaration_bodies]. now rewrite entry_found.
    + exact (bodies_typed n j A entry_found).
Qed.

Local Definition declaration_coherences :=
  straight_coherences translation (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) source target
    (fun D pc ps => eq_trans (pasting_natural ordinary_table natural declaration_bodies D pc) ps)
    (fun D A t u pc pt side => eq_trans (f_equal2 orb
      (proj1 (side_natural ordinary_table natural declaration_bodies D A t u pc pt))
      (proj2 (side_natural ordinary_table natural declaration_bodies D A t u pc pt))) side).

Local Lemma declaration_gaps G A g :
  ok_ty K source G A -> gap_ok (width K source) A (S g) = true ->
  gap_ok (width K target) (map_ty translation A) (S g) = true.
Proof.
  intros d. destruct A as [|B t u [|g']|B t u]; cbn [gap_ok]; try discriminate;
    (destruct B as [|B' t' u' [|g'']|B' t' u']; [|intros e; exact e..]);
    cbn [width declaration_table map_ty directed directed_gap reverse unfold gap_ok];
    intros e; apply Nat.leb_le in e; apply Nat.leb_le; (eapply Nat.le_trans; [exact e|]);
    apply (width_natural ordinary_table natural declaration_bodies bodies_separate G);
    inversion d; subst; now apply source_terms.
Qed.

Definition declaration_body_substitution_tm :=
  map_ok_tm translation source target declaration_coherences declaration_gaps declaration_image.
Definition declaration_body_substitution_ty :=
  map_ok_ty translation source target declaration_coherences declaration_gaps declaration_image.
Definition declaration_body_substitution_sub :=
  map_ok_sub translation source target declaration_coherences declaration_gaps declaration_image.
Definition declaration_body_substitution_ctx :=
  map_ok_ctx translation source target declaration_coherences declaration_gaps declaration_image.
End Replace.

Print Assumptions declaration_body_substitution_ctx.
Print Assumptions declaration_body_substitution_ty.
Print Assumptions declaration_body_substitution_tm.
Print Assumptions declaration_body_substitution_sub.

Lemma declaration_body_entry older body n j A :
  field_type older n j = Some A ->
  tm_in 0 (body n j) = true ->
  map_tm (declaration_body_map older body) (entry n j) = body n j.
Proof.
  intros found scope.
  cbn [entry map_tm map_data map_sub declaration_body_map tm_image unfold declaration_bodies].
  rewrite found. cbn [option_map def_arity def_body len put_tm sub_len Nat.eqb].
  rewrite scope.
  exact (proj1 (proj2 (subst_ids 0)) (body n j)).
Qed.

Print Assumptions declaration_body_entry.

(* The checker name guard follows from the same guard on the supplied bodies. *)
Section Availability.
Context (older newer : registry) (body : nat -> nat -> Tm K).
Context (names : forall n j A, field_type older n j = Some A ->
  available_tm newer (body n j) = true).
Local Abbreviation translation := (declaration_body_map older body).

Local Lemma available_ids n : available_sub newer (ids n) = true.
Proof. induction n; cbn [ids available_sub available_tm]; now rewrite ?IHn. Qed.

Local Lemma available_ordinary_image k ix n t :
  available newer k = true -> available_data newer ix = true ->
  itself ordinary_table k ix = Some (n, t) -> available_tm newer t = true.
Proof.
  intros available_k available_ix. unfold itself.
  destruct (term_rows K ordinary_table k ix); [|discriminate].
  intros [= _ <-]. cbn [available_tm]. now rewrite available_k, available_ix, available_ids.
Qed.

Local Lemma available_body_image k ix mapped n t :
  available_data newer mapped = true ->
  tm_image translation k ix mapped = Some (n, t) ->
  available_tm newer t = true.
Proof.
  intros data_names.
  destruct k as [| | | | | | |k];
    try (eapply available_ordinary_image; [reflexivity|exact data_names]).
  destruct k as [f|d j]; cbn [tm_image declaration_body_map unfold declaration_bodies].
  - intros [= _ <-]. cbn [available_tm available available_data].
    first [reflexivity | now rewrite available_ids].
  - destruct (field_type older d j) as [A|] eqn:found; cbn [option_map]; [|discriminate].
    intros [= _ <-]. exact (names d j A found).
Qed.

Local Lemma available_put_tm image args :
  (forall n t, image = Some (n, t) -> available_tm newer t = true) ->
  available_sub newer args = true ->
  available_tm newer (put_tm image args) = true.
Proof.
  intros images arguments. destruct image as [[n t]|]; cbn [put_tm]; [|reflexivity].
  destruct (Nat.eqb (sub_len args) n && tm_in n t); [|reflexivity].
  apply (proj1 (proj2 (available_substitution newer))); [now apply (images n)|exact arguments].
Qed.

Theorem declaration_body_availability :
  (forall A, available_ty newer (map_ty translation A) = true) /\
  (forall t, available_tm newer (map_tm translation t) = true) /\
  (forall G, available_ctx newer (map_ctx translation G) = true) /\
  (forall s, available_sub newer (map_sub translation s) = true) /\
  (forall ix, available_data newer (map_data translation ix) = true).
Proof.
  apply syntax_data_ind; intros;
    repeat match goal with
    | |- context [arrg _ _ _ ?g] => is_var g; destruct g
    end;
    cbn [map_ty map_tm map_ctx map_sub map_data available_ty available_tm available_ctx available_sub
      available_data directed directed_eqv directed_gap declaration_body_map coh_image unfold reverse];
    try (apply available_put_tm; [intros; eapply available_body_image; eassumption|assumption]);
    repeat (apply andb_true_intro; split); solve [assumption | reflexivity].
Qed.
End Availability.

Print Assumptions declaration_body_availability.
