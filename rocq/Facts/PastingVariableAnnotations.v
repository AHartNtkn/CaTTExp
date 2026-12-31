(* The declarations of a named planar pasting have variable annotations. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import GlobeComplex PlanarPieces.
From CaTTExp.Facts Require Import PastingDuality PastingOrder
  SimultaneousWhiskValueVariables.
Import ListNotations.

Fixpoint variable_annotation A : Prop :=
  match A with
  | star => True
  | maps Xs Z => exists names Y, Xs = map var names /\ Z = var Y
  | cell _ g B (var _) (var _) => g <= declaration_arity B /\ variable_annotation B
  | cell _ _ _ _ _ => False
  end.

Local Lemma globular_variable_annotations D g :
  (forall A P, globular D g A P -> variable_annotation A -> g <= declaration_arity A ->
    forall c, In c (globe_vars P) -> variable_annotation (D c)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A ->
    variable_annotation A -> g <= declaration_arity A ->
    forall c, In c (globe_vars (Glob x Ps)) -> variable_annotation (D c)).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ tail. now apply tail.
  - intros A x type annotated _ c [<-|[]]. now rewrite type.
  - intros A x Q y Ps _ inner type_y _ tail type_x annotated bound c present.
    apply local_faces_cons in present as [<-|[present|present]].
    + now rewrite type_x.
    + apply inner; [now split|now rewrite PastingDuality.declaration_arity_cell|exact present].
    + exact (tail type_y annotated bound c present).
Qed.

Theorem pasting_lookup_variable_annotations D names :
  pasting D names -> forall c, In c names -> variable_annotation (D c).
Proof.
  intros (T & typed & names_exact) c present.
  apply (Permutation_in c (Permutation_sym names_exact)) in present.
  destruct (planar_declaration_site D T c typed present)
    as [object | (P & g & Y & Ts & vertex & globe & occurs & _)].
  - now rewrite object.
  - destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T _ typed vertex) as [typed_vertex _].
    inversion typed_vertex as [|? ? ? ? _ bound _ _]; subst.
    eapply (Logic.proj1 (globular_variable_annotations D g)); [exact globe| | |exact occurs].
    + exists (map root Ts), Y. now rewrite map_map.
    + unfold declaration_arity. cbn [view inputs base_of]. now rewrite length_map.
Qed.

Local Lemma renamed_var_only rho t x : ren rho t = var x -> exists y, t = var y.
Proof. destruct t; try discriminate. now exists n. Qed.

Local Lemma variable_annotation_unrenamed rho A :
  variable_annotation (ren_ty rho A) -> variable_annotation A.
Proof.
  induction A as [|xs y|k g B IH t u]; [tauto| |].
  - intros annotated. change (variable_annotation (maps (map (ren rho) xs) (ren rho y))) in annotated.
    destruct annotated as (xs' & y' & left & right).
    destruct (renamed_var_only rho _ _ right) as (y0 & ->).
    assert (var_inputs : exists xs0, xs = map var xs0).
    { revert xs' left. induction xs as [|t ts tail]; intros [|x xs'] left; try discriminate.
      - now exists [].
      - injection left as first rest. destruct (renamed_var_only rho _ _ first) as (a & ->).
        destruct (tail xs' rest) as (as0 & ->). now exists (a :: as0). }
    destruct var_inputs as [xs0 ->]. now exists xs0, y0.
  - change (variable_annotation (cell k g (ren_ty rho B) (ren rho t) (ren rho u)) ->
      variable_annotation (cell k g B t u)).
    destruct t, u; try contradiction. intros [bound annotated]. split; [|now apply IH].
    pose proof (Logic.proj1 (PastingDuality.traversal_orient_declaration _ (fun f n => var (f n)) up_ren rho Mirror B)) as same.
    change (declaration_arity (ren_ty rho B) = declaration_arity B) in same.
    now rewrite same in bound.
Qed.

Theorem pasting_context_variable_annotations C :
  pasting (tyat C) (seq 0 (length C)) -> Forall variable_annotation C.
Proof.
  intros pasted. apply Forall_forall. intros A present.
  apply In_nth_error in present as (c & found).
  assert (in_names : In c (seq 0 (length C))).
  { apply in_seq. split; [lia|]. apply nth_error_Some. now rewrite found. }
  pose proof (pasting_lookup_variable_annotations _ _ pasted _ in_names) as annotated.
  unfold tyat in annotated. rewrite found in annotated.
  now apply (variable_annotation_unrenamed (Nat.add (S c))).
Qed.

Lemma variable_annotation_operation_free A :
  variable_annotation A -> operation_free_ty A.
Proof.
  induction A as [|Xs Y|k g B IH t u]; [constructor| |].
  - intros (xs & y & -> & ->). constructor; [|constructor].
    induction xs; constructor; [constructor|assumption].
  - destruct t, u; try contradiction. intros [_ annotated].
    constructor; [now apply IH|constructor|constructor].
Qed.
