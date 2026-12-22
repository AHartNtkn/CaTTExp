From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos FSets.FMapPositive Lia.
From CaTTExp Require Import TypingWith CheckWith Subst Weakening GraySupport GrayMarks GrayMarksSubst
  CoreOperations DesArity DesHeads.
Import ListNotations.

Inductive kernel_name := primitive (name : des_name) | sealed_name (name : BinNums.positive).

Definition kernel_name_eqb a b :=
  match a, b with
  | primitive a, primitive b => des_eqb a b
  | sealed_name a, sealed_name b => Pos.eqb a b
  | _, _ => false
  end.

Lemma kernel_name_eqb_sound a b : kernel_name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [kernel_name_eqb]; try discriminate; intros equal; f_equal.
  - now apply des_eqb_sound.
  - now apply Pos.eqb_eq.
Qed.

Lemma kernel_name_eqb_refl a : kernel_name_eqb a a = true.
Proof. destruct a; [apply des_eqb_refl|apply Pos.eqb_refl]. Qed.

Definition kernel_symbols : Signature :=
  {| constants := kernel_name; eqb_const := kernel_name_eqb;
     eqb_const_sound := kernel_name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Section Translation.
Context {K L : Type} (name : K -> L).

Fixpoint map_operation_ty (A : Ty K) : Ty L :=
  match A with
  | star => star
  | arr B t u => arr (map_operation_ty B) (map_operation_tm t) (map_operation_tm u)
  end
with map_operation_tm (t : Tm K) : Tm L :=
  match t with
  | var i => var i
  | cst k => cst (name k)
  | coh D A s => coh (map_operation_ctx D) (map_operation_ty A) (map_operation_sub s)
  | operation k D ns A s =>
      operation (name k) (map_operation_ctx D) ns (map_operation_ty A) (map_operation_sub s)
  end
with map_operation_ctx (D : Ctx K) : Ctx L :=
  match D with
  | empty => empty
  | extend D A => extend (map_operation_ctx D) (map_operation_ty A)
  end
with map_operation_sub (s : Sub K) : Sub L :=
  match s with
  | sub_empty => sub_empty
  | sub_extend r t => sub_extend (map_operation_sub r) (map_operation_tm t)
  end.

Lemma map_operation_len D : len (map_operation_ctx D) = len D.
Proof. induction D; cbn [map_operation_ctx len]; congruence. Qed.

Lemma map_operation_lookup D i :
  lookup (map_operation_ctx D) i = option_map map_operation_ty (lookup D i).
Proof.
  induction D as [|D IH A]; [reflexivity|].
  cbn [map_operation_ctx lookup]. rewrite map_operation_len.
  now destruct (Nat.eqb i (len D)).
Qed.

Lemma map_operation_scope n :
  (forall A, scoped_ty n A -> scoped_ty n (map_operation_ty A)) /\
  (forall t, scoped_tm n t -> scoped_tm n (map_operation_tm t)) /\
  (forall D : Ctx K, True) /\
  (forall s, scoped_sub n s -> scoped_sub n (map_operation_sub s)).
Proof.
  apply syntax_ind;
    cbn [scoped_ty scoped_tm scoped_sub map_operation_ty map_operation_tm
      map_operation_ctx map_operation_sub]; intros;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; eauto.
Qed.

End Translation.

Lemma generic_disk_type_scope {K} n bound :
  n + n <= bound -> scoped_ty bound (disk_ty (K:=K) n).
Proof.
  induction n as [|n IH]; intros enough; cbn [disk_ty scoped_ty scoped_tm]; [exact I|].
  split; [apply IH; lia|]. split; lia.
Qed.

Lemma disk_entry_scope {K} n i (A : Ty K) : lookup (disk n) i = Some A -> scoped_ty i A.
Proof.
  revert i A. induction n as [|n IH]; intros i A found.
  - cbn [disk lookup len] in found.
    destruct (Nat.eqb i 0); [now injection found as <-|discriminate].
  - cbn [disk lookup len] in found. rewrite disk_len in found.
    destruct (Nat.eqb i (S (S (n + n)))) eqn:top.
    + injection found as <-. apply Nat.eqb_eq in top. subst i.
      cbn [disk_ty scoped_ty scoped_tm]. split; [apply generic_disk_type_scope; lia|].
      split; lia.
    + destruct (Nat.eqb i (S (n + n))) eqn:next.
      * injection found as <-. apply Nat.eqb_eq in next. subst i.
        apply generic_disk_type_scope. lia.
      * exact (IH i A found).
Qed.

Definition kernel_des_interface (p : des_name) : operation_interface kernel_name.
Proof.
  refine {| operation_arity := map_operation_ctx primitive (des_arity p);
            operation_parameters := des_parameters p;
            operation_result := map_operation_ty primitive (des_result p);
            operation_verdict := des_verdict p |}.
  - rewrite map_operation_len. apply (proj1 (map_operation_scope primitive _)), des_result_closed.
  - intros i A. rewrite map_operation_lookup.
    destruct (lookup (des_arity p) i) as [B|] eqn:found; [|discriminate].
    intros same. injection same as <-.
    apply (proj1 (map_operation_scope primitive i)).
    exact (disk_entry_scope (S (des_dimension p)) i B found).
Defined.

Record kernel_seal := {
  seal_interface : operation_interface kernel_name;
  seal_expansion : Tm kernel_name;
  seal_shape : Tm kernel_name
}.

Definition kernel_seals := PositiveMap.t kernel_seal.
Definition no_seals : kernel_seals := PositiveMap.empty _.

Definition kernel_heads (seals : kernel_seals) name :=
  match name with
  | primitive p => Some (kernel_des_interface p)
  | sealed_name name => option_map seal_interface (PositiveMap.find name seals)
  end.

Definition apply_kernel (name : kernel_name) (interface : operation_interface kernel_name) args :=
  operation name (operation_arity interface) (operation_parameters interface)
    (operation_result interface) args.

Definition apply_kernel_des p :=
  apply_kernel (primitive p) (kernel_des_interface p).

Section Shape.
Context (seals : kernel_seals).
Local Notation K := kernel_name.

Fixpoint kernel_shape_ty (A : Ty K) : option (Ty K) :=
  match A with
  | star => Some star
  | arr B t u =>
      match kernel_shape_ty B, kernel_shape_tm t, kernel_shape_tm u with
      | Some B', Some t', Some u' => Some (arr B' t' u')
      | _, _, _ => None
      end
  end
with kernel_shape_tm (t : Tm K) : option (Tm K) :=
  match t with
  | var i => Some (var i)
  | cst _ => None
  | coh D A r =>
      match kernel_shape_ctx D, kernel_shape_ty A, kernel_shape_sub r with
      | Some D', Some A', Some r' => Some (coh D' A' r')
      | _, _, _ => None
      end
  | operation name _ _ _ r =>
      match kernel_shape_sub r with
      | Some r' =>
          match name with
          | primitive p =>
              if Nat.ltb (des_top p) (sub_len K r')
              then Some (sub_lookup K r' (des_top p)) else None
          | sealed_name key =>
              option_map (fun def => subst_tm K (seal_shape def) r') (PositiveMap.find key seals)
          end
      | None => None
      end
  end
with kernel_shape_ctx (G : Ctx K) : option (Ctx K) :=
  match G with
  | empty => Some empty
  | extend G A =>
      match kernel_shape_ctx G, kernel_shape_ty A with
      | Some G', Some A' => Some (extend G' A')
      | _, _ => None
      end
  end
with kernel_shape_sub (s : Sub K) : option (Sub K) :=
  match s with
  | sub_empty => Some sub_empty
  | sub_extend r t =>
      match kernel_shape_sub r, kernel_shape_tm t with
      | Some r', Some t' => Some (sub_extend r' t')
      | _, _ => None
      end
  end.

Definition kernel_shape_side
    (side : Ctx K -> Ty K -> Tm K -> Tm K -> bool) D A t u :=
  match kernel_shape_ctx D, kernel_shape_ty A, kernel_shape_tm t, kernel_shape_tm u with
  | Some D', Some A', Some t', Some u' => side D' A' t' u'
  | _, _, _, _ => false
  end.

Definition kernel_coherence := kernel_shape_side gray_coherence.
Definition kernel_operation := kernel_shape_side gray_operation.

End Shape.

Definition infer_kernel seals :=
  infer_marked kernel_symbols (kernel_heads seals) (kernel_coherence seals) (kernel_operation seals).
Definition judge_kernel seals :=
  marked_judge kernel_symbols (kernel_heads seals) (kernel_coherence seals) (kernel_operation seals).
Definition kernel_typed seals :=
  marked_tm kernel_symbols (kernel_heads seals) (kernel_coherence seals) (kernel_operation seals).
Definition infer_kernel_sound seals :=
  infer_marked_sound kernel_symbols (kernel_heads seals) (kernel_coherence seals) (kernel_operation seals).

Section Unfolding.
Context (seals : kernel_seals).
Local Notation K := kernel_name.

Fixpoint unfold_kernel_ty (A : Ty K) : Ty K :=
  match A with
  | star => star
  | arr B t u => arr (unfold_kernel_ty B) (unfold_kernel_tm t) (unfold_kernel_tm u)
  end
with unfold_kernel_tm (t : Tm K) : Tm K :=
  match t with
  | var i => var i
  | cst k => cst k
  | coh D A r => coh (unfold_kernel_ctx D) (unfold_kernel_ty A) (unfold_kernel_sub r)
  | operation name D ns A r =>
      let args := unfold_kernel_sub r in
      let keep := operation name (unfold_kernel_ctx D) ns (unfold_kernel_ty A) args in
      match name with
      | primitive _ => keep
      | sealed_name key =>
          match PositiveMap.find key seals with
          | Some entry => subst_tm K (seal_expansion entry) args
          | None => keep
          end
      end
  end
with unfold_kernel_ctx (G : Ctx K) : Ctx K :=
  match G with
  | empty => empty
  | extend G A => extend (unfold_kernel_ctx G) (unfold_kernel_ty A)
  end
with unfold_kernel_sub (s : Sub K) : Sub K :=
  match s with
  | sub_empty => sub_empty
  | sub_extend r t => sub_extend (unfold_kernel_sub r) (unfold_kernel_tm t)
  end.

End Unfolding.

Definition includes_verdict actual expected :=
  (negb (jinv expected) || jinv actual) && (negb (jps expected) || jps actual).

Lemma includes_verdict_sound actual expected :
  includes_verdict actual expected = true -> verdict_le expected actual.
Proof.
  unfold includes_verdict, verdict_le, bool_implies. rewrite andb_true_iff.
  intros [invertible pseudo]. split; intros flag; now rewrite flag in *.
Qed.

Definition seal_body_ok seals G ns body A expected :=
  type_matches kernel_symbols (infer_kernel seals ns G body) A &&
  includes_verdict (judge_kernel seals ns G body) expected.

Definition register_seal (seals : kernel_seals) key interface body : option kernel_seals :=
  let D := operation_arity interface in
  let ns := operation_parameters interface in
  let A := operation_result interface in
  let expanded := unfold_kernel_tm seals body in
  let expected := operation_verdict interface in
  match PositiveMap.find key seals, kernel_shape_tm seals body, kernel_shape_tm no_seals expanded with
  | None, Some shape, Some expanded_shape =>
      if seal_body_ok seals D ns body A expected &&
         seal_body_ok no_seals (unfold_kernel_ctx seals D) ns expanded (unfold_kernel_ty seals A) expected &&
         eqb_tm kernel_name kernel_name_eqb shape expanded_shape
      then Some (PositiveMap.add key
        {| seal_interface := interface; seal_expansion := expanded; seal_shape := shape |} seals)
      else None
  | _, _, _ => None
  end.

Theorem register_seal_checks seals key interface body next :
  register_seal seals key interface body = Some next ->
  (seal_body_ok seals (operation_arity interface) (operation_parameters interface)
     body (operation_result interface) (operation_verdict interface) = true /\
   seal_body_ok no_seals (unfold_kernel_ctx seals (operation_arity interface))
     (operation_parameters interface) (unfold_kernel_tm seals body)
     (unfold_kernel_ty seals (operation_result interface)) (operation_verdict interface) = true).
Proof.
  unfold register_seal.
  destruct (PositiveMap.find key seals), (kernel_shape_tm seals body),
    (kernel_shape_tm no_seals (unfold_kernel_tm seals body)); try discriminate.
  destruct (seal_body_ok _ _ _ _ _ _ && seal_body_ok _ _ _ _ _ _ &&
            eqb_tm kernel_name kernel_name_eqb t t0) eqn:accepted; [|discriminate].
  intros _. rewrite !andb_true_iff in accepted. exact (proj1 accepted).
Qed.

Theorem register_seal_typed seals key interface body next :
  register_seal seals key interface body = Some next ->
  kernel_typed seals (operation_parameters interface) (operation_arity interface) body
    (operation_result interface).
Proof.
  intros accepted. apply register_seal_checks in accepted as [accepted _].
  apply andb_true_iff in accepted as [typed _].
  apply type_matches_sound in typed. now apply infer_kernel_sound.
Qed.

Theorem register_seal_marks seals key interface body next :
  register_seal seals key interface body = Some next ->
  verdict_le (operation_verdict interface)
    (judge_kernel seals (operation_parameters interface) (operation_arity interface) body).
Proof.
  intros accepted. apply register_seal_checks in accepted as [accepted _].
  apply andb_true_iff in accepted as [_ marked]. now apply includes_verdict_sound.
Qed.

Theorem register_seal_expansion_typed seals key interface body next :
  register_seal seals key interface body = Some next ->
  (kernel_typed no_seals (operation_parameters interface) (unfold_kernel_ctx seals (operation_arity interface))
    (unfold_kernel_tm seals body) (unfold_kernel_ty seals (operation_result interface)) *
   verdict_le (operation_verdict interface)
     (judge_kernel no_seals (operation_parameters interface) (unfold_kernel_ctx seals (operation_arity interface))
       (unfold_kernel_tm seals body)))%type.
Proof.
  intros accepted. apply register_seal_checks in accepted as [_ expanded].
  apply andb_true_iff in expanded as [typed marked]. split.
  - apply type_matches_sound in typed. now apply infer_kernel_sound.
  - now apply includes_verdict_sound.
Qed.

Definition check_kernel_expansion seals ms G t A :=
  let expanded := unfold_kernel_tm seals t in
  let G' := unfold_kernel_ctx seals G in
  type_matches kernel_symbols (infer_kernel seals ms G t) A &&
  (type_matches kernel_symbols (infer_kernel no_seals ms G' expanded) (unfold_kernel_ty seals A) &&
   includes_verdict (judge_kernel no_seals ms G' expanded) (judge_kernel seals ms G t)).

Theorem check_kernel_expansion_sound seals ms G t A :
  check_kernel_expansion seals ms G t A = true ->
  (kernel_typed seals ms G t A *
   kernel_typed no_seals ms (unfold_kernel_ctx seals G)
     (unfold_kernel_tm seals t) (unfold_kernel_ty seals A) *
   (includes_verdict (judge_kernel no_seals ms (unfold_kernel_ctx seals G) (unfold_kernel_tm seals t))
      (judge_kernel seals ms G t) = true))%type.
Proof.
  unfold check_kernel_expansion. intros verified.
  rewrite !andb_true_iff in verified. destruct verified as [original [expanded marks_ok]].
  apply type_matches_sound in original, expanded.
  split; [split; now apply infer_kernel_sound|exact marks_ok].
Qed.
