(* The order of declarations orients the differential in lambda. *)
From Stdlib Require Import ZArith.BinInt.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import ComplexOrder DeclarationOrder DirectedComplex GlobeComplex.
Open Scope Z_scope.

Local Definition ordered_globe D g A names :=
  forall c, In c names -> D c = A \/
    exists B a b, D c = cell To g B (var a) (var b) /\
      occurs_after names a c /\ occurs_after names c b.

Lemma globular_declaration_order D g :
  (forall A P, globular D g A P -> ordered_globe D g A (globe_vars P)) /\
  (forall A x Ps, globulars D g A x Ps -> D x = A -> ordered_globe D g A (globe_vars (Glob x Ps))).
Proof.
  apply (local_globular_mutind D g).
  - intros A x Ps type _ IH. now apply IH.
  - intros A x type c [<-|[]]. now left.
  - intros A x P y Ps _ inside ty_y _ tail ty_x c occurs.
    apply local_faces_cons in occurs as [->|[occurs|occurs]].
    + now left.
    + right. destruct (inside c occurs) as [type|(B & a & b & type & lo & hi)].
      * exists A, x, y. split; [exact type|].
        destruct (in_split _ _ occurs) as (pre & post & inside_c).
        change (occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) x c /\
          occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) c y).
        rewrite inside_c. split.
        -- exists [], pre, (post ++ globe_vars (Glob y Ps)). cbn [app].
           now rewrite <- app_assoc.
        -- destruct (globe_vars (Glob y Ps)) as [|y' suffix] eqn:rest.
           ++ discriminate.
           ++ assert (y' = y) by now injection rest. subst y'.
              exists (x :: pre), post, suffix. cbn [app]. now rewrite <- app_assoc.
      * exists B, a, b. split; [exact type|].
        change (occurs_after ([x] ++ globe_vars P ++ globe_vars (Glob y Ps)) a c /\
          occurs_after ([x] ++ globe_vars P ++ globe_vars (Glob y Ps)) c b).
        split; now apply occurs_after_app.
    + destruct (tail ty_y c occurs) as [type|(B & a & b & type & lo & hi)]; [now left|].
      right. exists B, a, b. split; [exact type|].
      change (occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) a c /\
        occurs_after (x :: globe_vars P ++ globe_vars (Glob y Ps)) c b).
      replace (x :: globe_vars P ++ globe_vars (Glob y Ps)) with
        ((x :: globe_vars P) ++ globe_vars (Glob y Ps) ++ []) by now rewrite app_nil_r.
      split; now apply occurs_after_app.
Qed.

Section LambdaOrder.
Context (D : look) (g : nat) (A : ty) (P : globe)
  (shape : globular D g A P) (distinct : NoDup (globe_vars P)).
Local Abbreviation K := (lambda_complex D A P g shape).

Theorem lambda_boundary_terms_ordered : ordered_boundary_terms K.
Proof.
  exists (fun a b : dc_basis K =>
    (declaration_rank (globe_vars P) (basis_name b) <
     declaration_rank (globe_vars P) (basis_name a))%nat).
  split; [intros a; apply Nat.lt_irrefl|].
  split; [intros a b c ab bc; exact (Nat.lt_trans _ _ _ bc ab)|].
  intros a b k member.
  destruct (Nat.eq_dec (dc_degree a) 0) as [zero|positive].
  { rewrite (boundary_degree_zero K a zero) in member. contradiction. }
  destruct (globe_boundary_faces D A P g shape a ltac:(change (globe_degree D A P a <> 0%nat) in positive; lia))
    as (B & src & dst & type & _ & _ & _ & _ & boundary).
  destruct (proj1 (globular_declaration_order D g) _ _ shape _ (basis_present _ a))
    as [base|(B' & source & target & declared & lo & hi)].
  { exfalso. apply positive. change (globe_degree D A P a = 0%nat). unfold globe_degree.
    now rewrite base, Nat.sub_diag. }
  rewrite type in declared. injection declared as eqType eqSrc eqDst. subst B' source target.
  cbn [dc_boundary lambda_complex] in member.
  rewrite boundary in member.
  destruct member as [same|[same|[]]]; injection same as label scalar; subst b k.
  - split; [lia|]. intros _. now apply declaration_rank_after.
  - split; [|lia]. intros _. now apply declaration_rank_after.
Qed.

Theorem lambda_strongly_loop_free :
  strongly_loop_free K (lambda_basis_eq_dec D A P g shape).
Proof. apply ordered_terms_strongly_loop_free, lambda_boundary_terms_ordered. Qed.

Lemma lambda_faces_distinct a s t :
  dc_boundary (d := K) a = [(t, 1); (s, -1)] -> s <> t.
Proof.
  intros faces same. subst s.
  destruct lambda_boundary_terms_ordered as (R & irrefl & trans & oriented).
  assert (source_term : In (t, -1) (dc_boundary a)) by (rewrite faces; now right; left).
  assert (target_term : In (t, 1) (dc_boundary a)) by (rewrite faces; now left).
  assert (source : R t a) by (apply (proj1 (oriented a t (-1) source_term)); lia).
  assert (target : R a t) by (apply (proj2 (oriented a t 1 target_term)); lia).
  apply (irrefl t). now apply (trans t a t).
Qed.

End LambdaOrder.
