From Stdlib Require Import Bool.Bool.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst.

Section Sealing.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (closed : forall k, scoped_ty 0 (const_ty sig k)).

(* The application checker reads the arity and result from the interface.
   A previously checked body supplies a conservative interpretation. *)
Record head_interface := {
  arity : Ctx K;
  result : Ty K;
  arity_marks : marks;
  result_marks : verdict
}.

Record sealed (interface : head_interface) := {
  body : Tm K;
  body_typed : wf_tm sig side (arity interface) body (result interface);
  body_marked : verdict_le (result_marks interface)
    (judge sig (arity_marks interface) (arity interface) body)
}.

Definition apply_head_type G (head : head_interface) s : option (Ty K) :=
  if check_ctx sig side G && check_sub sig side G s (arity head)
  then Some (subst_ty (result head) s)
  else None.

Definition unfold_head head (definition : sealed head) s : Tm K :=
  subst_tm K (body head definition) s.

Theorem unfold_head_typed G head (definition : sealed head) s A :
  apply_head_type G head s = Some A ->
  wf_tm sig side G (unfold_head head definition s) A.
Proof.
  unfold apply_head_type.
  destruct (check_ctx sig side G && check_sub sig side G s (arity head))
    eqn:checked; [|discriminate].
  apply andb_true_iff in checked as [ctx sub].
  intros found. injection found as <-.
  exact (substitute_tm sig side closed _ _ _ (body_typed head definition) G s
    (check_sub_sound sig side G s (arity head) (check_ctx_sound sig side G ctx) sub)).
Qed.

Theorem unfold_head_marks G head (definition : sealed head) s ms :
  wf_sub sig side G s (arity head) ->
  respects sig (arity_marks head) ms G s ->
  verdict_le (result_marks head) (judge sig ms G (unfold_head head definition s)).
Proof.
  intros typed resp.
  pose proof (judge_substitution sig side closed (arity_marks head) ms G s resp
    _ _ _ (body_typed head definition) typed) as preserved.
  destruct (body_marked head definition) as [decl_inv decl_ps].
  destruct preserved as [inv_kept ps_kept].
  split; intro declared.
  - exact (inv_kept (decl_inv declared)).
  - exact (ps_kept (decl_ps declared)).
Qed.

End Sealing.

From Stdlib Require Import FSets.FMapPositive FSets.FMapFacts Structures.OrderedTypeEx.

Module HeadFacts := WFacts_fun Positive_as_OT PositiveMap.

Section NamedSeals.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (closed : forall k, scoped_ty 0 (const_ty sig k)).

Definition sealed_entry := { interface : head_interface sig & sealed sig side interface }.
Definition sealed_table := PositiveMap.t sealed_entry.
Definition public_heads (definitions : sealed_table) : PositiveMap.t (head_interface sig) :=
  PositiveMap.map (@projT1 _ _) definitions.

Definition check_named_head (interfaces : PositiveMap.t (head_interface sig)) name G s :=
  match PositiveMap.find name interfaces with
  | Some interface => apply_head_type sig side G interface s
  | None => None
  end.

Theorem check_named_head_conservative definitions name G s A :
  check_named_head (public_heads definitions) name G s = Some A ->
  { interface : head_interface sig & { implementation : sealed sig side interface &
    ((PositiveMap.find name definitions = Some (existT _ interface implementation)) *
     wf_tm sig side G (unfold_head sig side interface implementation s) A)%type } }.
Proof.
  assert (public_entry : PositiveMap.find name (public_heads definitions) =
    option_map (fun e : sealed_entry => projT1 e) (PositiveMap.find name definitions)).
  { unfold public_heads. apply HeadFacts.map_o. }
  intros accepted. unfold check_named_head in accepted. rewrite public_entry in accepted.
  destruct (PositiveMap.find name definitions) as [[interface implementation]|] eqn:found.
  - cbn in accepted. exists interface, implementation. split; [reflexivity|].
    exact (unfold_head_typed sig side closed G interface implementation s A accepted).
  - discriminate accepted.
Qed.

End NamedSeals.

From Stdlib Require Import Arith.PeanoNat Lists.List Lia.

Lemma object_mark_monotone sig ms h k t :
  h <= k -> obj_grpd sig ms h t = true -> obj_grpd sig ms k t = true.
Proof.
  destruct t as [v|D A s|c|c D annotations A s]; try discriminate.
  unfold obj_grpd, has_mark. intros degree.
  rewrite !existsb_exists. intros ([x m] & present & check).
  exists (x, m). split; [exact present|].
  cbn in *. apply andb_true_iff in check as [same allowed].
  rewrite same. destruct m; simpl in *; try discriminate.
  - apply Nat.leb_le in allowed. apply Nat.leb_le. lia.
  - apply andb_true_iff in allowed as [positive enough].
    apply Nat.ltb_lt in positive. apply Nat.leb_le in enough.
    apply andb_true_iff. split; [apply Nat.ltb_lt|apply Nat.leb_le]; lia.
Qed.

Section MarkedHead.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool).
Context (closed : forall k, scoped_ty 0 (const_ty sig k)).

Definition check_arity_marks (G : Ctx K) (s : Sub K) (ambient required : marks) : bool :=
  forallb (fun '(i, m) =>
    let t := sub_lookup K s i in
    match m with
    | inv => jinv (judge sig ambient G t)
    | ps_mark => jps (judge sig ambient G t)
    | grpd h => obj_grpd sig ambient h t
    | trunc n => obj_grpd sig ambient (Nat.max 1 (n - 1)) t
    end) required.

Lemma arity_marks_sound G s ambient required :
  check_arity_marks G s ambient required = true -> respects sig required ambient G s.
Proof.
  unfold check_arity_marks. rewrite forallb_forall. intros checked.
  constructor; unfold bool_implies, has_mark.
  - intros i found. apply existsb_exists in found as ([x m] & present & found).
    apply andb_true_iff in found as [index tag]. apply Nat.eqb_eq in index. subst x.
    destruct m; try discriminate. exact (checked _ present).
  - intros i found. apply existsb_exists in found as ([x m] & present & found).
    apply andb_true_iff in found as [index tag]. apply Nat.eqb_eq in index. subst x.
    destruct m; try discriminate. exact (checked _ present).
  - intros i h found. cbn [obj_grpd] in found. unfold has_mark in found.
    apply existsb_exists in found as ([x m] & present & found).
    apply andb_true_iff in found as [index tag]. apply Nat.eqb_eq in index. subst x.
    destruct m as [| |floor|offset]; try discriminate.
    + apply (object_mark_monotone sig ambient floor h); [now apply Nat.leb_le|exact (checked _ present)].
    + cbn [grpd_le] in tag. apply andb_true_iff in tag as [positive enough].
      apply Nat.ltb_lt in positive. apply Nat.leb_le in enough.
      eapply object_mark_monotone; [|exact (checked _ present)]. lia.
Qed.

Definition check_marked_head G ambient (interface : head_interface sig) s : option (Ty K * verdict) :=
  if check_arity_marks G s ambient (arity_marks sig interface) then
    option_map (fun A => (A, result_marks sig interface)) (apply_head_type sig side G interface s)
  else None.

Theorem check_marked_head_conservative G ambient interface (implementation : sealed sig side interface) s A v :
  check_marked_head G ambient interface s = Some (A, v) ->
  (wf_tm sig side G (unfold_head sig side interface implementation s) A *
   verdict_le v (judge sig ambient G (unfold_head sig side interface implementation s)))%type.
Proof.
  unfold check_marked_head.
  destruct (check_arity_marks G s ambient (arity_marks sig interface)) eqn:marks_ok; [|discriminate].
  destruct (apply_head_type sig side G interface s) as [B|] eqn:typed; [|discriminate].
  intros found. injection found as <- <-. split.
  - exact (unfold_head_typed sig side closed G interface implementation s B typed).
  - apply (unfold_head_marks sig side closed).
    + unfold apply_head_type in typed.
      destruct (check_ctx sig side G && check_sub sig side G s (arity sig interface))
        eqn:checks; [|discriminate].
      apply andb_true_iff in checks as [ctx sub].
      exact (check_sub_sound sig side G s (arity sig interface) (check_ctx_sound sig side G ctx) sub).
    + now apply arity_marks_sound.
Qed.

End MarkedHead.
