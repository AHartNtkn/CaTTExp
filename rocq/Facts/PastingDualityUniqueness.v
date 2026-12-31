(* Defs 23–24, coherence uniqueness on the kernel's chain predicates. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain CoherenceValueRenaming PastingOrder
  PastingDuality PastingDualityGenerators PastingMirrorCells RenamingSyntax
  SimultaneousWhiskValueVariables.
From CaTTExp.FreeStructure Require Import GlobeComplex.
Import ListNotations.

Local Fixpoint valid_declaration_gaps A :=
  match A with
  | cell _ g B _ _ => g <= declaration_arity B /\ valid_declaration_gaps B
  | _ => True
  end.

Local Lemma globular_declaration_gaps D g Xs Y P :
  globular D g (maps Xs Y) P -> g <= length Xs ->
  forall c, In c (globe_vars P) -> valid_declaration_gaps (D c).
Proof.
  assert (ind :
    (forall A P', globular D g A P' -> declaration_arity A = length Xs ->
      valid_declaration_gaps A -> g <= length Xs ->
      forall c, In c (globe_vars P') -> valid_declaration_gaps (D c)) /\
    (forall A x Ps, globulars D g A x Ps -> D x = A -> declaration_arity A = length Xs ->
      valid_declaration_gaps A -> g <= length Xs ->
      forall c, In c (globe_vars (Glob x Ps)) -> valid_declaration_gaps (D c))).
  { apply (local_globular_mutind D g).
    - intros A x Ps type _ tail width valid bounded c present.
      exact (tail type width valid bounded c present).
    - intros A x type _ valid _ c [<-|[]]. now rewrite type.
    - intros A x Q y Ps _ inner type_y _ tail type_x width valid bound c present.
      apply local_faces_cons in present as [<-|[present|present]].
      + now rewrite type_x.
      + apply inner; [now rewrite PastingDuality.declaration_arity_cell| |exact bound|exact present].
        cbn [valid_declaration_gaps]. rewrite width. now split.
      + exact (tail type_y width valid bound c present). }
  intros typed bound. exact (Logic.proj1 ind _ _ typed eq_refl I bound).
Qed.

Local Lemma pasting_declaration_gaps D names :
  pasting D names -> forall c, In c names -> valid_declaration_gaps (D c).
Proof.
  intros (T & typed & names_exact) c present.
  apply (Permutation_in c (Permutation_sym names_exact)) in present.
  destruct (planar_declaration_site D T c typed present)
    as [object | (P & g & Y & Ts & vertex & globe & occurs & _)].
  - now rewrite object.
  - destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T _ typed vertex)
      as [typed_vertex _].
    inversion typed_vertex as [|? ? ? ? _ bound _ _]; subst.
    eapply globular_declaration_gaps; [exact globe|now rewrite length_map|exact occurs].
Qed.

Local Lemma orient_inputs_twice {A} sym (xs : list A) :
  orient_inputs sym (orient_inputs sym xs) = xs.
Proof. destruct sym; cbn [orient_inputs]; [reflexivity|apply rev_involutive]. Qed.

Local Lemma orient_arity sym A :
  declaration_arity (orient_declaration sym A) = declaration_arity A.
Proof.
  unfold declaration_arity, inputs. rewrite PastingDualityGenerators.orient_declaration_base.
  destruct (base_of (view A)) as [[xs y]|]; [|reflexivity].
  destruct sym; cbn [option_map fst orient_inputs]; [reflexivity|apply length_rev].
Qed.

Local Lemma orient_type_twice sym A :
  valid_declaration_gaps A ->
  orient_declaration sym (orient_declaration sym A) = A.
Proof.
  induction A as [|xs y|k g A IH x y]; intros valid.
  - reflexivity.
  - cbn [orient_declaration]. now rewrite orient_inputs_twice.
  - destruct valid as [bound valid].
    assert (gap : orient_gap sym (declaration_arity A)
       (orient_gap sym (declaration_arity A) g) = g) by (destruct sym; cbn [orient_gap]; lia).
    assert (object : A = star \/ A <> star) by (destruct A; [now left|now right|now right]).
    destruct object as [->|based].
    + cbn [orient_declaration]. now rewrite gap.
    + assert (oriented_based : orient_declaration sym A <> star).
      { destruct A as [|Xs Z|q h B t u]; try contradiction.
        - discriminate.
        - cbn [orient_declaration]. destruct B; cbn [levels].
          + discriminate.
          + destruct (exchange_faces sym 0); discriminate.
          + destruct (exchange_faces sym (S (levels B))); discriminate. }
      rewrite (PastingDuality.orient_declaration_cell sym k g A x y) by exact based.
      rewrite PastingDuality.orient_declaration_cell by exact oriented_based.
      rewrite orient_arity, PastingDualityGenerators.orient_declaration_levels, IH, gap by exact valid.
      now destruct (exchange_faces sym (levels A)).
Qed.

Local Lemma orient_lookup_twice sym D names :
  pasting D names -> forall c, In c names ->
  orient_lookup sym (orient_lookup sym D) c = D c.
Proof. intros typed c inside. apply orient_type_twice. eapply pasting_declaration_gaps; eassumption. Qed.

Local Lemma map_pointwise_id {A} (f : A -> A) :
  (forall x, f x = x) -> forall xs, map f xs = xs.
Proof. intros fixed xs. induction xs; cbn [map]; [reflexivity|now rewrite fixed, IHxs]. Qed.

Local Lemma rename_generator_id G : rename_generator (fun c => c) G = G.
Proof.
  induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
  cbn [rename_generator]. f_equal.
  induction IH as [|G Gs head _ tail]; cbn [map]; [reflexivity|now rewrite head, tail].
Qed.

Local Lemma orient_generator_twice sym G :
  orient_generator sym (orient_generator sym G) = G.
Proof.
  destruct sym.
  - now rewrite !PastingDualityGenerators.total_dual_generator.
  - induction G as [X|c Gs IH] using CoherenceDomain.gcell_ind_nested; [reflexivity|].
    cbn [orient_generator orient_inputs].
    rewrite map_rev, rev_involutive, map_map. f_equal.
    induction IH as [|G Gs head _ tail]; cbn [map]; [reflexivity|now rewrite head, tail].
Qed.

Local Lemma orient_chain_twice sym z :
  map (orient_generator sym) (map (orient_generator sym) z) = z.
Proof. rewrite map_map. apply map_pointwise_id, orient_generator_twice. Qed.

Local Lemma identical_map_lookup D E names ins Z z :
  (forall c, In c names -> E c = D c) ->
  is_map D names ins Z z -> is_map E names ins Z z.
Proof.
  intros agrees typed.
  pose proof (CoherenceValueRenaming.rename_is_map D E names (fun c => c)
    ltac:(intros c inside; rewrite ren_ty_id; now apply agrees) _ _ _ typed) as renamed.
  now rewrite !map_id, map_pointwise_id in renamed by apply rename_generator_id.
Qed.

Local Lemma identical_cell_lookup D E names g ins Z n a b z :
  (forall c, In c names -> E c = D c) ->
  is_cell D names g ins Z n a b z -> is_cell E names g ins Z n a b z.
Proof.
  intros agrees typed.
  pose proof (CoherenceValueRenaming.rename_is_cell D E names (fun c => c)
    ltac:(intros c inside; rewrite ren_ty_id; now apply agrees) _ _ _ _ _ _ _ typed) as renamed.
  now rewrite !map_id, !map_pointwise_id in renamed by apply rename_generator_id.
Qed.

Theorem orient_unique_map sym D names ins Z z :
  pasting D names ->
  exactly_one (is_map D names ins Z) z ->
  exactly_one (is_map (orient_lookup sym D) names (orient_inputs sym ins) Z)
    (map (orient_generator sym) z).
Proof.
  intros typed [exists_z unique]. split; [now apply orient_map|].
  intros other formed.
  pose proof (orient_map sym _ _ _ _ _ formed) as turned_back.
  rewrite orient_inputs_twice in turned_back.
  apply (identical_map_lookup _ D) in turned_back.
  - specialize (unique _ turned_back). apply (Permutation_map (orient_generator sym)) in unique.
    now rewrite orient_chain_twice in unique.
  - intros c inside. symmetry. exact (orient_lookup_twice sym D names typed c inside).
Qed.

Definition orient_cell_endpoint sym n (a b : list gcell) :=
  map (orient_generator sym)
    (if match sym with TotalDual => true | Mirror => Nat.even n end then b else a).

Local Lemma orient_endpoint_twice sym n a b :
  orient_cell_endpoint sym n (orient_cell_endpoint sym n a b) (orient_cell_endpoint sym n b a) = a.
Proof.
  unfold orient_cell_endpoint.
  destruct (match sym with TotalDual => true | Mirror => Nat.even n end);
    apply orient_chain_twice.
Qed.

Local Lemma orient_chain_candidate sym D names g ins Z n a b z :
  is_cell D names g ins Z n a b z ->
  is_cell (orient_lookup sym D) names (orient_gap sym (length ins) g)
    (orient_inputs sym ins) Z n
    (orient_cell_endpoint sym n a b) (orient_cell_endpoint sym n b a)
    (map (orient_generator sym) z).
Proof.
  destruct sym.
  - unfold orient_cell_endpoint. cbn [orient_gap orient_inputs].
    rewrite !map_pointwise_id by apply PastingDualityGenerators.total_dual_generator.
    apply dual_cell.
  - exact (mirror_cell D names g ins Z n a b z).
Qed.

Local Lemma orient_gap_twice {A} sym (xs : list A) g :
  g <= length xs ->
  orient_gap sym (length (orient_inputs sym xs)) (orient_gap sym (length xs) g) = g.
Proof.
  intros bounded. destruct sym; cbn [orient_inputs orient_gap]; [reflexivity|].
  rewrite length_rev. lia.
Qed.

Theorem orient_unique_cell sym D names g ins Z n a b z :
  pasting D names -> g <= length ins ->
  exactly_one (is_cell D names g ins Z n a b) z ->
  exactly_one (is_cell (orient_lookup sym D) names (orient_gap sym (length ins) g)
    (orient_inputs sym ins) Z n (orient_cell_endpoint sym n a b) (orient_cell_endpoint sym n b a))
    (map (orient_generator sym) z).
Proof.
  intros typed bound [exists_z unique]. split; [now apply orient_chain_candidate|].
  intros other formed.
  pose proof (orient_chain_candidate sym _ _ _ _ _ _ _ _ _ formed) as turned_back.
  rewrite orient_gap_twice, orient_inputs_twice, !orient_endpoint_twice in turned_back by exact bound.
  apply (identical_cell_lookup _ D) in turned_back.
  - specialize (unique _ turned_back). apply (Permutation_map (orient_generator sym)) in unique.
    now rewrite orient_chain_twice in unique.
  - intros c inside. symmetry. exact (orient_lookup_twice sym D names typed c inside).
Qed.
