(* Defs 23–24, Thms 15–16. The action on named planar pastings, used
   by the coherence rule after contraction. Their declaration types
   have variables at every face and at every input and output. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
From CaTTExp.Facts Require Import ContractionIdentity PastingRenaming RenamingSyntax.
Import ListNotations.

Inductive pasting_symmetry := TotalDual | Mirror.

Definition orient_inputs {A : Type} (sym : pasting_symmetry) (xs : list A) : list A :=
  match sym with TotalDual => xs | Mirror => rev xs end.

Definition orient_gap sym arity gap :=
  match sym with TotalDual => gap | Mirror => arity - gap end.

(* The exponent is the degree of the base of the cell type. The new
   dimension inside its target object is one greater. *)
Definition exchange_faces sym degree :=
  match sym with TotalDual => true | Mirror => Nat.odd degree end.

Definition declaration_arity A := length (inputs (view A)).

Fixpoint orient_declaration sym A :=
  match A with
  | star => star
  | maps xs y => maps (orient_inputs sym xs) y
  | cell k g B t u =>
      let g' := orient_gap sym (declaration_arity B) g in
      let B' := orient_declaration sym B in
      match B with
      | star => cell k g' B' t u
      | _ =>
          if exchange_faces sym (levels B)
          then cell k g' B' u t
          else cell k g' B' t u
      end
  end.

Fixpoint path_end (x : nat) (Ps : list (globe * nat)) :=
  match Ps with [] => x | (_, y) :: tail => path_end y tail end.

Fixpoint reverse_globe_path (x : nat) (Ps : list (globe * nat)) :=
  match Ps with
  | [] => []
  | (P, y) :: tail => reverse_globe_path y tail ++ [(P, x)]
  end.

Definition orient_globe_path sym degree x Ps :=
  if exchange_faces sym degree
  then Glob (path_end x Ps) (reverse_globe_path x Ps)
  else Glob x Ps.

Fixpoint orient_globe sym degree P :=
  match P with
  | Glob x Ps =>
      orient_globe_path sym degree x
        (map (fun Py => (orient_globe sym (S degree) (fst Py), snd Py)) Ps)
  end.

Fixpoint orient_pasting sym T :=
  match T with
  | Edge X => Edge X
  | Vertex P g Y Ts =>
      Vertex (orient_globe sym 0 P) (orient_gap sym (length Ts) g) Y
        (orient_inputs sym (map (orient_pasting sym) Ts))
  end.

Local Lemma path_end_map f x Ps :
  path_end x (map (fun Py => (f (fst Py), snd Py)) Ps) = path_end x Ps.
Proof.
  revert x. induction Ps as [|[P y] Ps IH]; intros; cbn; auto.
Qed.

Local Lemma path_end_snoc x Ps P y :
  path_end x (Ps ++ [(P, y)]) = y.
Proof.
  revert x. induction Ps as [|[Q z] Ps IH]; intro x; cbn; auto.
Qed.

Local Lemma reverse_path_end x Ps :
  path_end (path_end x Ps) (reverse_globe_path x Ps) = x.
Proof. destruct Ps as [|[P y] Ps]; [reflexivity|apply path_end_snoc]. Qed.

Local Lemma declaration_arity_cell k g A x y :
  declaration_arity (cell k g A x y) = declaration_arity A.
Proof. unfold declaration_arity. cbn [view]. destruct (view A). reflexivity. Qed.

Local Lemma orient_declaration_cell sym k g A x y :
  A <> star ->
  orient_declaration sym (cell k g A x y) =
  cell k (orient_gap sym (declaration_arity A) g) (orient_declaration sym A)
    (if exchange_faces sym (levels A) then y else x)
    (if exchange_faces sym (levels A) then x else y).
Proof.
  destruct A; try contradiction; cbn; destruct (exchange_faces sym _); reflexivity.
Qed.

Local Lemma path_typed_append D g A x Ps y P z :
  globulars D g A x Ps ->
  y = path_end x Ps ->
  globular D g (cell To g A (var y) (var z)) P ->
  D z = A ->
  globulars D g A x (Ps ++ [(P, z)]).
Proof.
  intros typed. induction typed; cbn; intros -> last finish.
  - econstructor; eauto. constructor.
  - econstructor; eauto.
Qed.

Local Lemma oriented_globe_typing D sym g :
  let E := fun x => orient_declaration sym (D x) in
  (forall A P, globular D g A P -> A <> star ->
    globular E (orient_gap sym (declaration_arity A) g)
      (orient_declaration sym A) (orient_globe sym (levels A) P)) /\
  (forall A x Ps, globulars D g A x Ps -> A <> star ->
    let A' := orient_declaration sym A in
    let g' := orient_gap sym (declaration_arity A) g in
    let mapped := map (fun Py => (orient_globe sym (S (levels A)) (fst Py), snd Py)) Ps in
    D x = A ->
    if exchange_faces sym (levels A)
    then D (path_end x Ps) = A /\
         globulars E g' A' (path_end x Ps) (reverse_globe_path x mapped)
    else globulars E g' A' x mapped).
Proof.
  cbv zeta. apply (local_globular_mutind D g).
  - intros A x Ps start _ tail nonobject.
    specialize (tail nonobject start).
    cbn [orient_globe]. unfold orient_globe_path. rewrite path_end_map.
    destruct (exchange_faces sym (levels A)).
    + destruct tail as [finish tail]. constructor; [now rewrite finish|exact tail].
    + constructor; [now rewrite start|exact tail].
  - intros A x nonobject start. cbn.
    destruct (exchange_faces sym (levels A)); [split|]; auto using ps_nil.
  - intros A x P y Ps _ inner y_type _ tail nonobject start.
    specialize (inner ltac:(discriminate)).
    rewrite orient_declaration_cell in inner by exact nonobject.
    rewrite declaration_arity_cell in inner. cbn [levels] in inner.
    specialize (tail nonobject y_type). cbv zeta in *.
    cbn [path_end map fst snd reverse_globe_path].
    destruct (exchange_faces sym (levels A)).
    + destruct tail as [finish typed_tail]. split; [exact finish|].
      eapply path_typed_append; [exact typed_tail| |exact inner|now rewrite start].
      rewrite <- (path_end_map (orient_globe sym (S (levels A))) y Ps).
      symmetry. apply reverse_path_end.
    + econstructor; [exact inner|now rewrite y_type|exact tail].
Qed.

Local Lemma globe_vars_snoc x Ps P y :
  globe_vars (Glob x (Ps ++ [(P, y)])) =
  globe_vars (Glob x Ps) ++ globe_vars P ++ [y].
Proof.
  revert x. induction Ps as [|[Q z] Ps IH]; intro x; [reflexivity|].
  change (x :: globe_vars Q ++ globe_vars (Glob z (Ps ++ [(P, y)])) =
          (x :: globe_vars Q ++ globe_vars (Glob z Ps)) ++ globe_vars P ++ [y]).
  rewrite IH. cbn [app]. now rewrite <- app_assoc.
Qed.

Local Lemma reverse_globe_vars x Ps :
  Permutation (globe_vars (Glob (path_end x Ps) (reverse_globe_path x Ps)))
    (globe_vars (Glob x Ps)).
Proof.
  revert x. induction Ps as [|[P y] Ps IH]; intro x; [reflexivity|].
  cbn [path_end reverse_globe_path]. rewrite globe_vars_snoc, (IH y).
  change (Permutation (globe_vars (Glob y Ps) ++ globe_vars P ++ [x])
    (x :: globe_vars P ++ globe_vars (Glob y Ps))).
  rewrite app_assoc. etransitivity; [symmetry; apply Permutation_cons_append|].
  apply perm_skip, Permutation_app_comm.
Qed.

Theorem orient_globe_vars sym degree P :
  Permutation (globe_vars (orient_globe sym degree P)) (globe_vars P).
Proof.
  revert degree P. fix IH 2. intros degree [x Ps].
  cbn [orient_globe]. unfold orient_globe_path.
  transitivity
    (globe_vars (Glob x (map (fun Py => (orient_globe sym (S degree) (fst Py), snd Py)) Ps))).
  - destruct (exchange_faces sym degree); [apply reverse_globe_vars|reflexivity].
  - revert x. induction Ps as [|[P y] Ps rest]; intro x; [reflexivity|].
    change (Permutation
      (x :: globe_vars (orient_globe sym (S degree) P) ++
        globe_vars (Glob y (map (fun Py => (orient_globe sym (S degree) (fst Py), snd Py)) Ps)))
      (x :: globe_vars P ++ globe_vars (Glob y Ps))).
    apply perm_skip, Permutation_app; [apply IH|apply rest].
Qed.

Theorem orient_pasting_root sym T : root (orient_pasting sym T) = root T.
Proof. destruct T; reflexivity. Qed.

Local Lemma orient_pasting_roots sym Ts :
  map (fun T => var (root T)) (orient_inputs sym (map (orient_pasting sym) Ts)) =
  orient_inputs sym (map (fun T => var (root T)) Ts).
Proof.
  assert (roots : map (fun T => var (root T)) (map (orient_pasting sym) Ts) =
                  map (fun T => var (root T)) Ts).
  { rewrite map_map. apply map_ext. intro T. now rewrite orient_pasting_root. }
  destruct sym; cbn [orient_inputs]; [exact roots|now rewrite map_rev, roots].
Qed.

Theorem orient_planar sym D T :
  planar D T -> planar (fun x => orient_declaration sym (D x)) (orient_pasting sym T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - intros typed. inversion typed as [? type|]; subst. constructor. now rewrite type.
  - intros typed. inversion typed as [|? ? ? ? output gap globe children]; subst.
    cbn [orient_pasting]. constructor.
    + now rewrite output.
    + destruct sym; cbn [orient_gap orient_inputs]; rewrite ?length_rev, length_map; lia.
    + pose proof (Logic.proj1 (oriented_globe_typing D sym g) _ _ globe ltac:(discriminate))
        as oriented.
      cbn [orient_declaration levels] in oriented.
      unfold declaration_arity in oriented. cbn [view inputs base_of] in oriented.
      rewrite length_map in oriented. now rewrite orient_pasting_roots.
    + assert (oriented : Forall (planar (fun x => orient_declaration sym (D x)))
                          (map (orient_pasting sym) Ts)).
      { apply Forall_map. rewrite Forall_forall in *. intros T inside.
        apply IH, children; exact inside. }
      destruct sym; cbn [orient_inputs]; [exact oriented|now apply Forall_rev].
Qed.

Local Lemma flat_map_reverse_permutation {A B} (f : A -> list B) xs :
  Permutation (flat_map f (rev xs)) (flat_map f xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [rev]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
  etransitivity; [apply Permutation_app_comm|now apply Permutation_app_head].
Qed.

Theorem orient_pasting_vars sym T :
  Permutation (tree_vars (orient_pasting sym T)) (tree_vars T).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind; [reflexivity|].
  cbn [orient_pasting tree_vars].
  apply perm_skip, Permutation_app; [apply orient_globe_vars|].
  transitivity (flat_map tree_vars (map (orient_pasting sym) Ts)).
  - destruct sym; cbn [orient_inputs]; [reflexivity|apply flat_map_reverse_permutation].
  - induction IH as [|T Ts head _ IH]; cbn [map flat_map]; [reflexivity|].
    now apply Permutation_app.
Qed.

Theorem orient_pasting_judgment sym D names :
  pasting D names -> pasting (fun x => orient_declaration sym (D x)) names.
Proof.
  intros [T [typed support]]. exists (orient_pasting sym T). split.
  - now apply orient_planar.
  - etransitivity; [apply orient_pasting_vars|exact support].
Qed.

Definition orient_word_item sym item :=
  match item with
  | word_input X => word_input X
  | word_vertex T => word_vertex (orient_pasting sym T)
  end.

Local Lemma concat_reverse {A} (words : list (list A)) :
  concat (rev (map (@rev A) words)) = rev (concat words).
Proof.
  induction words as [|word words IH]; [reflexivity|].
  cbn [map rev concat]. rewrite concat_app, IH, rev_app_distr.
  cbn [concat]. now rewrite app_nil_r.
Qed.

Local Lemma orient_word_insert {A} sym g (middle : A) words :
  g <= length words ->
  let oriented := orient_inputs sym (map (orient_inputs sym) words) in
  let g' := orient_gap sym (length words) g in
  concat (firstn g' oriented) ++ middle :: concat (skipn g' oriented) =
  orient_inputs sym (concat (firstn g words) ++ middle :: concat (skipn g words)).
Proof.
  intros gap. destruct sym; cbn [orient_gap orient_inputs].
  - change (map (orient_inputs TotalDual) words) with (map (fun xs : list A => xs) words).
    now rewrite map_id.
  - rewrite firstn_rev, skipn_rev, length_map.
    replace (length words - (length words - g)) with g by lia.
    rewrite firstn_map, skipn_map. unfold orient_inputs.
    rewrite !concat_reverse, rev_app_distr.
    cbn [rev]. now rewrite <- app_assoc.
Qed.

(* The vertex factor stays between the same sets of child factors.
   The mirror reverses their order and moves them to the other side. *)
Theorem orient_pasting_word sym D T :
  planar D T ->
  input_word (orient_pasting sym T) =
  orient_inputs sym (map (orient_word_item sym) (input_word T)).
Proof.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - intros _. destruct sym; reflexivity.
  - intros typed. inversion typed as [|? ? ? ? output gap globe children]; subst.
    assert (words : map (fun U => input_word (orient_pasting sym U)) Ts =
      map (fun U => orient_inputs sym (map (orient_word_item sym) (input_word U))) Ts).
    { apply map_ext_in. rewrite Forall_forall in IH, children.
      intros U inside. now apply IH, children. }
    cbn [orient_pasting input_word].
    rewrite map_app. cbn [map orient_word_item].
    rewrite !concat_map, <- !firstn_map, <- !skipn_map.
    assert (mapped :
      map input_word (orient_inputs sym (map (orient_pasting sym) Ts)) =
      orient_inputs sym (map (orient_inputs sym)
        (map (map (orient_word_item sym)) (map input_word Ts)))).
    { replace (map (orient_inputs sym) _) with
        (map (fun U => orient_inputs sym (map (orient_word_item sym) (input_word U))) Ts)
        by now rewrite !map_map.
      rewrite <- words.
      destruct sym; cbn [orient_inputs]; [now rewrite map_map|now rewrite map_rev, map_map]. }
    rewrite mapped.
    set (words' := map (map (orient_word_item sym)) (map input_word Ts)).
    assert (count : length words' = length Ts) by (unfold words'; now rewrite !length_map).
    assert (bound : g <= length words') by now rewrite count.
    pose proof (orient_word_insert sym g
      (word_vertex (orient_pasting sym (Vertex P g Y Ts))) words' bound) as reflected.
    now rewrite count in reflected.
Qed.

Local Lemma traversal_orient_declaration V at_var up f sym A :
  let traversed := tr_ty V at_var up f A in
  declaration_arity traversed = declaration_arity A /\
  levels traversed = levels A /\
  orient_declaration sym traversed = tr_ty V at_var up f (orient_declaration sym A).
Proof.
  induction A as [|xs y|k g A [arity [degree orientation]] x y].
  - repeat split.
  - cbn [tr_ty orient_declaration]. unfold declaration_arity.
    cbn [view inputs base_of levels]. rewrite length_map. repeat split.
    destruct sym; cbn [orient_inputs]; [reflexivity|now rewrite map_rev].
  - cbn [tr_ty levels]. rewrite !declaration_arity_cell, arity, degree.
    split; [reflexivity|]. split; [reflexivity|].
    cbn [orient_declaration]. rewrite arity, orientation, degree.
    destruct A; cbn [tr_ty]; [reflexivity| |];
      destruct (exchange_faces sym _); reflexivity.
Qed.

(* This is the name-renaming law for declaration heads. In particular,
   the action can be read either before or after weakening the lookup. *)
Theorem orient_declaration_renaming sym rho A :
  orient_declaration sym (ren_ty rho A) = ren_ty rho (orient_declaration sym A).
Proof.
  apply (Logic.proj2 (Logic.proj2 (traversal_orient_declaration _ _ _ rho sym A))).
Qed.

Theorem orient_context_pasting sym C :
  pasting (tyat C) (seq 0 (length C)) ->
  let oriented := map (orient_declaration sym) C in
  pasting (tyat oriented) (seq 0 (length oriented)).
Proof.
  intros typed. cbv zeta. rewrite length_map.
  pose proof (orient_pasting_judgment sym _ _ typed) as turned.
  rewrite <- (map_id (seq 0 (length C))).
  eapply pasting_rename_on; [exact turned|].
  intros x inside. cbn beta.
  rewrite ren_ty_id.
  unfold tyat. rewrite nth_error_map.
  destruct (nth_error C x) as [A|]; [|reflexivity].
  unfold wk_ty. symmetry. apply orient_declaration_renaming.
Qed.

Theorem orient_equality_free_contraction sym C st :
  Forall (fun A => ~ is_eq A) C ->
  ct C st ->
  ct (map (orient_declaration sym) C) st.
Proof.
  intros no_equalities contracted.
  apply equality_free_contraction in contracted; [|exact no_equalities].
  destruct contracted as [-> pasted]. apply equality_free_contraction.
  - apply Forall_map. eapply Forall_impl; [|exact no_equalities].
    intros A no_eq. destruct A as [|xs y|[|] g A x y]; try exact no_eq.
    + destruct A; cbn [orient_declaration levels is_eq]; try exact no_eq.
      * destruct (exchange_faces sym 0); exact no_eq.
      * destruct (exchange_faces sym (S (levels A))); exact no_eq.
    + contradiction (no_eq I).
  - rewrite length_map. split; [reflexivity|].
    pose proof (orient_context_pasting sym _ pasted) as oriented.
    cbv zeta in oriented. now rewrite length_map in oriented.
Qed.
