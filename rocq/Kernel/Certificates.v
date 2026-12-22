(* R6: certificates of evidence for the kernel's [evidence] parameter.

   Design: notes/rocq-evidence-substitution.md, and the agreement with the
   kernel's owner recorded in ledger S86. A certificate is an ordered list of
   rows. A row says that its subject has a mark (inv or ps), by one step of
   evidence of spec §3.7 whose premises are judged by the kernel with the
   rows that come after it in the list. So the list grows at its head, each
   row is checked against an evidence-free judgment plus the earlier rows,
   and the definition is a structural recursion with no circularity.

   The forms of §3.7 that only feed evidence into the kernel's own rules need
   no row, because the kernel already consults the evidence at every node:
   - can(coh[γ]; {i ↦ e_i}): rows for the arguments, read by the coherence
     rules through [kernel_judges];
   - dinv(e), dλ(e), dρ(e): the (DES) heads t⁻ˡ, t⁻ʳ, λ_t, ρ_t, whose inv
     premise is judged by the kernel with the evidence. At inv-intro evidence
     the spec also takes linv(e) := s, inv by dinv(e); here s itself gets no
     mark unless it has a row of its own (t⁻ˡ is used instead);
   - ! is the judgment itself, and the leaf e_vmark is a marked variable.
   The rows here are the forms that conclude a mark from new data:
   - [g_intro s s' l r]: inv-intro, inv(t; s, s′, l, r; e_l, e_r). The cells
     l : s ; t ⇒ 1 and r : t ; s′ ⇒ 1 are type-checked, with the composite and
     the identity of (DES), and must be inv in the earlier kernel;
   - [g_conj θ t']: ps by conjugation, θ : t ⇛ t′ or θ : t′ ⇛ t inv, t′ ps.
   rel, clock and closed templates are not rows yet (owner T1M).

   Each row carries the fuel with which its new terms are type-checked by
   the kernel's checker [infer_tm], in the ambient context, and its terms must
   lie in the room of the world.

   Proved here (no axioms, no admits):
   - [check_row_sound]: in a well-formed context, an accepted row has typing
     derivations for its data and the marks of its premises, in the kernel of
     the rows after it (the step of the §3.7 judgment, as a Type);
     [cert_evidence_sound]: every mark a certificate gives comes from such a row;
   - [infer_mono]: the checker, at a fixed fuel, accepts in every stronger
     world what it accepts in a weaker one;
   - [certificate_le]: adding rows at the head and strengthening the world only
     add marks, so the kernel of a certificate is below that of a longer one
     ([kernel_le], with the kernel's [evidence_grows]);
   - [cert_weakens]: the kernel's [evidence_weakens], through a weakening of the
     judgment and the checker for raw terms ([judge_extend], [infer_extend]);
   - [check_row_subst], [cert_moves], [cert_evidence_moves]: for a source
     context D that is well-formed without evidence, and s a substitution in the
     kernel of a certificate c0 that ends with c, there is a certificate
     c' = new ++ c0 for which the kernel's [evidence_moves] holds. In the proof,
     new is c's rows that are accepted in the source, substituted, with fuel
     from the depths of the substituted derivations (the statement shows only
     the shape), and c0 keeps the original rows. [cert_ok_tm_subst] is the
     resulting substitution theorem for typing.
   Examples are in Kernel/CertificateExamples.v.

   Not proved here (owner T1M, ledger S86):
   - the kernel's [evidence_unfolds] for certificates over definitions. A row
     is checked in the ambient context with the earlier rows, so its soundness
     needs that context to be well-formed in the kernel of the earlier rows.
     The substitution theorem assumes this of D (well-formed without evidence);
     the unfolding obligation quantifies over every context, so it cannot. The
     repair is a row that is a closed judgment in its own world, like the
     kernel's premises.
   - contexts whose own formation needs certificate evidence, in substitution,
     for the same reason. *)

From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Substitution.
Import ListNotations.

Section Rows.
Context {K : Type}.

Inductive generator :=
| g_intro (s s' l r : Tm K)
| g_conj (th t' : Tm K).

Record row := { subject : Tm K; claim : mark; witness : generator; fuel : nat }.
Definition certificate := list row.

(* The boundary of a type as arguments of a disk: subst_ty (disk_ty n) (ty_args B) = B. *)
Fixpoint ty_args (B : Ty K) : Sub K :=
  match B with
  | star => sub_empty
  | arr B a b => sub_extend (sub_extend (ty_args B) a) b
  end.

(* For t : f → g of type B, and s, s′ : g → f: the types of l : s ; t ⇒ 1_g and
   r : t ; s′ ⇒ 1_f, with the composite and the identity of the (DES) heads. *)
Definition left_type B f g s t : Ty K :=
  arr (arr B g g) (composition (dim K B) (ty_args B) g f s g t) (identity (dim K B) (ty_args B) g).
Definition right_type B f g t s' : Ty K :=
  arr (arr B f f) (composition (dim K B) (ty_args B) f g t f s') (identity (dim K B) (ty_args B) f).

Definition verdict_of (m : mark) : verdict :=
  match m with
  | inv => {| jinv := true; jps := false |}
  | ps_mark => {| jinv := false; jps := true |}
  | grpd _ => no_marks
  end.
End Rows.

Arguments generator K : clear implicits.
Arguments row K : clear implicits.
Arguments certificate K : clear implicits.

Section Check.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Local Abbreviation same := (eqb_tm K (eqb_const sig)).

(* The terms of a row, which must lie in the room of the world *)
Definition row_terms (r : row K) : list (Tm K) :=
  subject r :: match witness r with g_intro s s' l e => [s; s'; l; e] | g_conj th t' => [th; t'] end.

(* One row, checked by the kernel [kit] of the earlier rows. Its new terms are
   type-checked in G at the row's fuel; the context itself is the ambient one. *)
Definition check_row (kit : formers K) w (G : Ctx K) (r : row K) : bool :=
  let typed := infer_tm sig kit (premises_ok sig kit false (fuel r)) w G in
  let judge := kernel_judge sig kit w G in
  forallb (tm_scoped (room sig w)) (row_terms r) &&
  match witness r, claim r with
  | g_intro s s' l e, inv =>
      match typed (subject r) with
      | Some (arr B f g) =>
          type_matches sig (typed s) (arr B g f) && type_matches sig (typed s') (arr B g f) &&
          type_matches sig (typed l) (left_type B f g s (subject r)) &&
          type_matches sig (typed e) (right_type B f g (subject r) s') &&
          jinv (judge l) && jinv (judge e)
      | _ => false
      end
  | g_conj th t', ps_mark =>
      match typed th with
      | Some (arr X a b) =>
          type_matches sig (typed (subject r)) X && type_matches sig (typed t') X &&
          ((same a (subject r) && same b t') || (same a t' && same b (subject r))) &&
          jinv (judge th) && jps (judge t')
      | _ => false
      end
  | _, _ => false
  end.

Context (base : formers K).

(* The evidence of a certificate. A row is read in the kernel of the rows after it. *)
Fixpoint cert_evidence (c : certificate K) : world K -> Ctx K -> Tm K -> verdict :=
  match c with
  | [] => no_evidence
  | r :: rest => fun w G t =>
      join (cert_evidence rest w G t)
        (if same t (subject r) && check_row (with_evidence base (cert_evidence rest)) w G r
         then verdict_of (claim r) else no_marks)
  end.
Definition cert_kit c := with_evidence base (cert_evidence c).

(* What an accepted row establishes: the premises of its step of §3.7. *)
Definition row_holds (kit : formers K) w G (r : row K) : Type :=
  let judge := kernel_judge sig kit w G in
  match witness r, claim r with
  | g_intro s s' l e, inv =>
      { B : Ty K & { f : Tm K & { g : Tm K &
        ok_tm sig kit w G (subject r) (arr B f g) * ok_tm sig kit w G s (arr B g f) *
        ok_tm sig kit w G s' (arr B g f) *
        ok_tm sig kit w G l (left_type B f g s (subject r)) * ok_tm sig kit w G e (right_type B f g (subject r) s') *
        (jinv (judge l) = true) * (jinv (judge e) = true) }}}
  | g_conj th t', ps_mark =>
      { X : Ty K & (ok_tm sig kit w G th (arr X (subject r) t') + ok_tm sig kit w G th (arr X t' (subject r))) *
        ok_tm sig kit w G (subject r) X * ok_tm sig kit w G t' X * (jinv (judge th) = true) * (jps (judge t') = true) }
  | _, _ => Empty_set
  end.

Lemma same_sound t u : same t u = true -> t = u.
Proof. exact (proj1 (proj2 (syntax_eqb_sound K (eqb_const sig) (eqb_const_sound sig))) t u). Qed.

Lemma typed_sound kit fuel w G t A : ok_ctx sig kit w G ->
  type_matches sig (infer_tm sig kit (premises_ok sig kit false fuel) w G t) A = true -> ok_tm sig kit w G t A.
Proof.
  intros ambient test. apply type_matches_sound in test.
  exact (infer_tm_sound sig kit _ (premises_ok_sound sig kit fuel) w G t A ambient test).
Qed.

(* In a well-formed context, an accepted row has its premises. *)
Theorem check_row_sound kit w G r : ok_ctx sig kit w G -> check_row kit w G r = true -> row_holds kit w G r.
Proof.
  intros ambient. unfold check_row, row_holds. intros checked. apply andb_prop in checked as [_ checked].
  revert checked. destruct (witness r) as [s s' l e|th t'], (claim r); try discriminate.
  - destruct (infer_tm sig kit (premises_ok sig kit false (fuel r)) w G (subject r)) as [[|B f g]|] eqn:typed;
      try discriminate.
    intros checked. repeat rewrite andb_true_iff in checked.
    destruct checked as [[[[[left_inv right_inv] lt] rt] linv] rinv].
    exists B, f, g. repeat split; try assumption; try (eapply typed_sound; eassumption).
    exact (infer_tm_sound sig kit _ (premises_ok_sound sig kit (fuel r)) w G _ _ ambient typed).
  - destruct (infer_tm sig kit (premises_ok sig kit false (fuel r)) w G th) as [[|X a b]|] eqn:typed; try discriminate.
    intros checked. repeat rewrite andb_true_iff in checked.
    destruct checked as [[[[here other] ends] invertible] pseudo].
    apply (infer_tm_sound sig kit _ (premises_ok_sound sig kit (fuel r)) w G _ _ ambient) in typed.
    exists X. repeat split; try assumption; [|eapply typed_sound; eassumption|eapply typed_sound; eassumption].
    destruct (same a (subject r) && same b t') eqn:forward.
    + apply andb_true_iff in forward as [one two]. apply same_sound in one, two. subst. left. exact typed.
    + cbn [orb] in ends. apply andb_true_iff in ends as [one two]. apply same_sound in one, two. subst.
      right. exact typed.
Qed.

(* The marks that a certificate gives come from accepted rows, each checked by
   the kernel of the rows after it. *)
Theorem cert_evidence_sound c w G t : (forall rest, ok_ctx sig (cert_kit rest) w G) ->
  jinv (cert_evidence c w G t) || jps (cert_evidence c w G t) = true ->
  { r : row K & { rest : certificate K & { k : certificate K &
    (c = k ++ r :: rest) * (t = subject r) * row_holds (cert_kit rest) w G r }}}.
Proof.
  intros ambient. induction c as [|r rest IH]; cbn [cert_evidence no_evidence]; [intros [=]|].
  change (with_evidence base (cert_evidence rest)) with (cert_kit rest).
  destruct (same t (subject r) && check_row (cert_kit rest) w G r) eqn:accepted.
  - intros _. apply andb_true_iff in accepted as [here checked]. exists r, rest, [].
    repeat split; [now apply same_sound|apply check_row_sound; [apply ambient|exact checked]].
  - intros marked. cbn [join jinv jps no_marks] in marked. rewrite !orb_false_r in marked.
    destruct (IH marked) as (r' & rest' & k & (e & ->) & holds). exists r', rest', (r :: k).
    repeat split; [now rewrite e|exact holds].
Qed.
End Check.

(* The checker at a fixed fuel accepts in every stronger world. *)
Section InferMono.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K) (grows : kernel_le sig kit kit) (stable : hook_stable (hook kit)).
Local Abbreviation world_le := (world_le sig kit).

Section Structural.
Context (P : world K -> Data K -> rule K -> bool)
  (P_sound : forall env ix r, P env ix r = true -> ok_premises sig kit env (parameters r) ix (premises r))
  (P_mono : forall env env' ix r, parameters r <= room sig env -> world_le env env' ->
     P env ix r = true -> P env' ix r = true).

Lemma matches_mono (x y : option (Ty K)) A :
  (forall B, x = Some B -> y = Some B) -> type_matches sig x A = true -> type_matches sig y A = true.
Proof. destruct x as [B|]; [|discriminate]. intros moved. now rewrite (moved B eq_refl). Qed.

Lemma infer_coh w G D B s : infer_tm sig kit P w G (coh D B s) =
  if check_ctx sig kit P (top sig [] (len D)) D && check_ty sig kit P (top sig [] (len D)) D B &&
     check_sub sig kit P w G s D []
  then match B with
       | arr A t u => if PastingCheck.check_pasting (eqb_const sig) D && kernel_side (rule_of kit) D A t u
                      then Some (subst_ty B s) else None
       | star => None
       end
  else None.
Proof. reflexivity. Qed.
Lemma infer_former w G k ix s : infer_tm sig kit P w G (former k ix s) =
  match head (rule_of kit) k ix with
  | Some r => if check_sub sig kit P w G s (arity r) (arity_marks r) && P (premises_at sig kit w G s r) ix r
              then Some (subst_ty (result r) s) else None
  | None => None
  end.
Proof. reflexivity. Qed.
Lemma check_sub_extend w G s t D A ns : check_sub sig kit P w G (sub_extend s t) (extend D A) ns =
  check_sub sig kit P w G s D [] && type_matches sig (infer_tm sig kit P w G t) (subst_ty A s) &&
  satisfies_marks sig kit w G (sub_extend s t) ns.
Proof. reflexivity. Qed.
Lemma check_ty_arr w G B t u : check_ty sig kit P w G (arr B t u) =
  type_matches sig (infer_tm sig kit P w G t) B && type_matches sig (infer_tm sig kit P w G u) B.
Proof. reflexivity. Qed.
Lemma check_ctx_extend w G A : check_ctx sig kit P w (extend G A) = check_ctx sig kit P w G && check_ty sig kit P w G A.
Proof. reflexivity. Qed.

Lemma check_sub_len w G s D ns : check_sub sig kit P w G s D ns = true -> sub_len K s = len D.
Proof.
  revert D ns. induction s as [|s IH t]; intros [|D A] ns; try (cbn; discriminate); [reflexivity|].
  rewrite check_sub_extend. intros checked. apply andb_prop in checked as [checked _].
  apply andb_prop in checked as [rest _]. cbn [sub_len len]. now rewrite (IH D [] rest).
Qed.

(* Terms are read in the room of the world; contexts fit in it. *)
Fixpoint tm_mono w w' G t {struct t} : scoped_tm (room sig w) t -> world_le w w' ->
  forall A, infer_tm sig kit P w G t = Some A -> infer_tm sig kit P w' G t = Some A
with sub_mono w w' G s {struct s} : scoped_sub (room sig w) s -> world_le w w' ->
  forall D ns, check_sub sig kit P w G s D ns = true -> check_sub sig kit P w' G s D ns = true.
Proof.
  - destruct t as [i|D B s|k|k ix s]; intros scope le A.
    + exact (fun found => found).
    + rewrite !infer_coh.
      destruct (check_ctx sig kit P (top sig [] (len D)) D && check_ty sig kit P (top sig [] (len D)) D B);
        [|cbn [andb]; discriminate].
      destruct (check_sub sig kit P w G s D []) eqn:args; [|cbn [andb]; discriminate].
      rewrite (sub_mono w w' G s scope le D [] args). exact (fun found => found).
    + discriminate.
    + rewrite !infer_former. destruct (head (rule_of kit) k ix) as [r|] eqn:found; [|discriminate].
      destruct (check_sub sig kit P w G s (arity r) (arity_marks r)) eqn:args; [|cbn [andb]; discriminate].
      destruct (P (premises_at sig kit w G s r) ix r) eqn:held; [|cbn [andb]; discriminate].
      assert (bound : parameters r <= sub_len K s)
        by (rewrite (check_sub_len _ _ _ _ _ args); exact (proj1 (head_scope (rule_of kit) k ix r found))).
      assert (room_ok : parameters r <= room sig (premises_at sig kit w G s r))
        by (unfold Typing.premises_at, argument_world, Worlds.room; cbn [values]; now rewrite compose_length).
      rewrite (sub_mono w w' G s scope le _ _ args).
      change (premises_at sig kit w' G s r) with (argument_world sig w' (kernel_judges sig kit w' G s) s r).
      rewrite (P_mono _ _ ix r room_ok
        (argument_world_le sig kit w w' s _ _ r le scope bound
           (proj1 (proj2 (proj2 (proj2 (judge_mono sig kit kit grows stable)))) s w w' G le)) held).
      exact (fun found => found).
  - destruct s as [|s t]; intros scope le D ns; destruct D as [|D A]; try (cbn; discriminate).
    + exact (satisfies_mono sig kit kit grows stable w w' G _ ns le).
    + destruct scope as [scope_s scope_t].
      rewrite !check_sub_extend, !andb_true_iff. intros [[rest typed] marked]. repeat split.
      * exact (sub_mono w w' G s scope_s le D [] rest).
      * eapply matches_mono; [|exact typed]. now apply tm_mono.
      * exact (satisfies_mono sig kit kit grows stable w w' G _ ns le marked).
Qed.

(* A term accepted in a checked context is in its scope. *)
Lemma accepted_scope w G t A : check_ctx sig kit P w G = true -> infer_tm sig kit P w G t = Some A ->
  scoped_tm (len G) t.
Proof.
  intros ctx found. pose proof (check_ctx_sound sig kit P P_sound w G ctx) as ambient.
  exact (proj1 (ok_tm_scope sig kit _ _ _ _ (infer_tm_sound sig kit P P_sound w G t A ambient found))).
Qed.

Lemma tm_mono_fits w w' G t A : len G <= room sig w -> world_le w w' -> check_ctx sig kit P w G = true ->
  infer_tm sig kit P w G t = Some A -> infer_tm sig kit P w' G t = Some A.
Proof.
  intros fits le ctx found. apply (tm_mono w w' G t); [|exact le|exact found].
  apply (scoped_mono (len G)); [exact (accepted_scope w G t A ctx found)|exact fits].
Qed.

Lemma sub_mono_fits w w' G s D ns : len G <= room sig w -> world_le w w' -> check_ctx sig kit P w G = true ->
  check_sub sig kit P w G s D ns = true -> check_sub sig kit P w' G s D ns = true.
Proof.
  intros fits le ctx checked. apply (sub_mono w w' G s); [|exact le|exact checked].
  pose proof (check_ctx_sound sig kit P P_sound w G ctx) as ambient.
  apply (scoped_mono (len G)); [|exact fits].
  exact (proj1 (ok_sub_scope sig kit _ _ _ _ _ (check_sub_sound sig kit P P_sound w G s D ns ambient checked))).
Qed.

Fixpoint ctx_mono w w' G {struct G} : len G <= room sig w -> world_le w w' ->
  check_ctx sig kit P w G = true -> check_ctx sig kit P w' G = true.
Proof.
  destruct G as [|G A]; intros fits le; [reflexivity|]. cbn [len] in fits. rewrite !check_ctx_extend.
  rewrite !andb_true_iff. intros [ctx ty]. split; [exact (ctx_mono w w' G ltac:(lia) le ctx)|].
  destruct A as [|B t u]; [reflexivity|]. rewrite check_ty_arr, andb_true_iff in *. destruct ty as [one two].
  split; [eapply matches_mono; [|exact one]|eapply matches_mono; [|exact two]];
    intros C found; apply (tm_mono_fits w w' G _ C); auto; lia.
Qed.

Lemma ty_mono w w' G A : len G <= room sig w -> world_le w w' -> check_ctx sig kit P w G = true ->
  check_ty sig kit P w G A = true -> check_ty sig kit P w' G A = true.
Proof.
  intros fits le ctx. destruct A as [|B t u]; [reflexivity|]. rewrite !check_ty_arr, !andb_true_iff.
  intros [one two]. split; [eapply matches_mono; [|exact one]|eapply matches_mono; [|exact two]];
    intros C found; now apply (tm_mono_fits w w' G _ C).
Qed.
End Structural.

Lemma premises_ok_mono fuel : forall env env' ix r, parameters r <= room sig env -> world_le env env' ->
  premises_ok sig kit false fuel env ix r = true -> premises_ok sig kit false fuel env' ix r = true.
Proof.
  induction fuel as [|fuel IH]; intros env env' ix r bound le; [discriminate|]. cbn [premises_ok].
  rewrite !forallb_forall. intros all h present. specialize (all h present).
  pose proof (premises_ok_sound sig kit fuel) as sound.
  assert (inside : forall ns D, world_le (premise_world sig (parameters r) env ns D) (premise_world sig (parameters r) env' ns D))
    by (intros; now apply premise_world_le).
  pose proof (fun ns D => premise_room sig (parameters r) env ns D) as fits.
  destruct h as [D ns|D ns A|D ns t A tags|D ns s E ks|D ns n A tags lifted]; cbn [check_premise] in all |- *;
    repeat rewrite andb_true_iff in all; repeat rewrite andb_true_iff.
  - exact (ctx_mono _ sound IH _ _ D (fits ns D) (inside ns D) all).
  - destruct all as [ctx ty]. split; [exact (ctx_mono _ sound IH _ _ D (fits ns D) (inside ns D) ctx)|].
    exact (ty_mono _ sound IH _ _ D A (fits ns D) (inside ns D) ctx ty).
  - destruct all as [ctx [typed marked]]. split; [exact (ctx_mono _ sound IH _ _ D (fits ns D) (inside ns D) ctx)|split].
    + eapply matches_mono; [|exact typed]. intros C found; exact (tm_mono_fits _ sound IH _ _ D t C (fits ns D) (inside ns D) ctx found).
    + exact (requirements_mono sig kit kit grows stable _ _ D t tags (inside ns D) marked).
  - destruct all as [ctx args]. split; [exact (ctx_mono _ sound IH _ _ D (fits ns D) (inside ns D) ctx)|].
    exact (sub_mono_fits _ sound IH _ _ D s E ks (fits ns D) (inside ns D) ctx args).
  - destruct (item n ix) as [t|]; [|discriminate].
    repeat rewrite andb_true_iff in all. repeat rewrite andb_true_iff. destruct all as [ctx [typed marked]].
    split; [exact (ctx_mono _ sound IH _ _ D (fits ns D) (inside ns D) ctx)|split].
    + eapply matches_mono; [|exact typed]. intros C found; exact (tm_mono_fits _ sound IH _ _ D t C (fits ns D) (inside ns D) ctx found).
    + exact (requirements_mono sig kit kit grows stable _ _ D t tags (inside ns D) marked).
Qed.

End InferMono.

Theorem infer_mono sig kit (grows : kernel_le sig kit kit) (stable : hook_stable (hook kit)) fuel w w' G t A : scoped_tm (room sig w) t -> world_le sig kit w w' ->
  infer_tm sig kit (premises_ok sig kit false fuel) w G t = Some A ->
  infer_tm sig kit (premises_ok sig kit false fuel) w' G t = Some A.
Proof. intros scope le. exact (tm_mono sig kit grows stable _ (premises_ok_mono sig kit grows stable fuel) w w' G t scope le A). Qed.

(* Growth: a certificate's kernel is below that of a longer certificate, in every stronger world. *)
Section Growth.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (base : formers K) (stable : hook_stable (hook base)).
Local Abbreviation cert_kit := (cert_kit sig base).
Local Abbreviation cert_evidence := (cert_evidence sig base).

Lemma id_scope_room n m : scoped_sub n (id_sub_n K m) -> m <= n.
Proof.
  induction m as [|m IH]; [lia|]. cbn [id_sub_n scoped_sub scoped_tm]. intros [rest here]. lia.
Qed.

Lemma room_grows kit w w' : world_le sig kit w w' -> room sig w <= room sig w'.
Proof.
  intros [_ [r moved]]. apply id_scope_room. exact (source_scoped _ _ _ _ _ _ moved).
Qed.

Lemma tm_scoped_iff n (t : Tm K) : tm_scoped n t = true <-> scoped_tm n t.
Proof. exact (proj1 (proj2 (scope_test n)) t). Qed.

Lemma scoped_grows kit w w' (t : Tm K) : world_le sig kit w w' -> tm_scoped (room sig w) t = true -> tm_scoped (room sig w') t = true.
Proof.
  intros le scope. apply tm_scoped_iff. apply tm_scoped_iff in scope.
  apply (scoped_mono (room sig w)); [exact scope|exact (room_grows kit w w' le)].
Qed.

Lemma check_row_mono kit (grows : kernel_le sig kit kit) (stable' : hook_stable (hook kit)) w w' G r :
  world_le sig kit w w' -> check_row sig kit w G r = true -> check_row sig kit w' G r = true.
Proof.
  intros le. unfold check_row. rewrite !andb_true_iff. intros [scope checked]. split.
  { rewrite forallb_forall in *. intros u present. exact (scoped_grows kit w w' u le (scope u present)). }
  rewrite forallb_forall in scope.
  assert (scoped : forall u, In u (row_terms sig r) -> scoped_tm (room sig w) u)
    by (intros u present; apply tm_scoped_iff; exact (scope u present)).
  pose proof (fun u present A => infer_mono sig kit grows stable' (fuel r) w w' G u A (scoped u present) le) as moved.
  pose proof (proj1 (proj2 (judge_mono sig kit kit grows stable'))) as judged.
  unfold row_terms in moved. revert checked moved.
  destruct (witness r) as [s s' l e|th t'], (claim r); try discriminate; intros checked moved.
  - destruct (infer_tm sig kit (premises_ok sig kit false (fuel r)) w G (subject r)) as [[|B f g]|] eqn:typed;
      try discriminate.
    rewrite (moved (subject r) ltac:(now left) _ typed).
    repeat rewrite andb_true_iff in checked |- *.
    destruct checked as [[[[[one two] three] four] five] six].
    assert (carry : forall u, In u [s; s'; l; e] -> forall A, type_matches sig (infer_tm sig kit (premises_ok sig kit false (fuel r)) w G u) A = true ->
      type_matches sig (infer_tm sig kit (premises_ok sig kit false (fuel r)) w' G u) A = true)
      by (intros u present A; apply matches_mono; intros C found; apply moved; [now right|exact found]).
    repeat split.
    + exact (carry s ltac:(cbn; tauto) _ one).
    + exact (carry s' ltac:(cbn; tauto) _ two).
    + exact (carry l ltac:(cbn; tauto) _ three).
    + exact (carry e ltac:(cbn; tauto) _ four).
    + exact (proj1 (judged l w w' G le) five).
    + exact (proj1 (judged e w w' G le) six).
  - destruct (infer_tm sig kit (premises_ok sig kit false (fuel r)) w G th) as [[|X a b]|] eqn:typed; try discriminate.
    rewrite (moved th ltac:(cbn; tauto) _ typed).
    repeat rewrite andb_true_iff in checked |- *. destruct checked as [[[[here other] ends] invertible] pseudo].
    repeat split; [| |exact ends|exact (proj1 (judged th w w' G le) invertible)|exact (proj2 (judged t' w w' G le) pseudo)].
    + eapply matches_mono; [|exact here]. intros C found. apply moved; [cbn; tauto|exact found].
    + eapply matches_mono; [|exact other]. intros C found. apply moved; [cbn; tauto|exact found].
Qed.

(* Worlds are compared through the hook only, which all certificates share. *)
Lemma cert_world_le c c' w w' : world_le sig (cert_kit c) w w' -> world_le sig (cert_kit c') w w'.
Proof.
  intros [marked [r moved]]. split; [exact marked|]. exists r.
  destruct moved as [a b d e f g h]. constructor; assumption.
Qed.

(* Every certificate's kernel is below itself in stronger worlds. *)
Theorem cert_self_le c : kernel_le sig (cert_kit c) (cert_kit c).
Proof.
  induction c as [|r rest IH].
  - split; [auto|apply hook_le_refl|]. intros. apply verdict_no_marks.
  - split; [auto|apply hook_le_refl|]. intros w w' G t le. cbn [cert_kit evidence with_evidence Certificates.cert_evidence].
    pose proof (cert_world_le _ rest w w' le) as le'.
    apply join_le; [exact (evidence_grows IH w w' G t le')|].
    change (with_evidence base (cert_evidence rest)) with (cert_kit rest).
    destruct (eqb_tm K (eqb_const sig) t (subject r) && check_row sig (cert_kit rest) w G r) eqn:accepted;
      [|apply verdict_no_marks].
    apply andb_true_iff in accepted as [here checked].
    rewrite here, (check_row_mono (cert_kit rest) IH stable w w' G r le' checked). apply verdict_le_refl.
Qed.

Lemma cert_extend c new w G t : verdict_le (cert_evidence c w G t) (cert_evidence (new ++ c) w G t).
Proof.
  induction new as [|r new IH]; [apply verdict_le_refl|]. cbn [app Certificates.cert_evidence].
  eapply verdict_trans; [exact IH|]. split; cbn [join jinv jps]; intros yes; now rewrite yes.
Qed.

(* Adding rows at the head and strengthening the world only add marks. *)
Theorem certificate_le c new : kernel_le sig (cert_kit c) (cert_kit (new ++ c)).
Proof.
  split; [auto|apply hook_le_refl|]. intros w w' G t le.
  eapply verdict_trans; [exact (evidence_grows (cert_self_le c) w w' G t (cert_world_le _ c w w' le))|apply cert_extend].
Qed.
End Growth.

(* Weakening for raw terms: a judgment in G holds in G extended, for a term in
   the scope of G. The evidence is assumed to weaken in the same way. *)
Section RawWeakening.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K) (grows : kernel_le sig kit kit) (stable : hook_stable (hook kit)).
Definition evidence_extends := forall w G B t, fitting sig w G -> scoped_tm (len G) t ->
  verdict_le (evidence kit w G t) (evidence kit w (extend G B) t).
Context (extends : evidence_extends).

Lemma lookup_below (G : Ctx K) B i : i < len G -> lookup (extend G B) i = lookup G i.
Proof. intros below. cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.

Lemma lookup_some_len (G : Ctx K) i A : lookup G i = Some A -> i < len G.
Proof.
  induction G as [|G IH B]; cbn [lookup len]; [discriminate|].
  destruct (Nat.eqb_spec i (len G)); [lia|]. intros found. specialize (IH found). lia.
Qed.

Lemma candidate_extend G B t : scoped_tm (len G) t -> candidate sig kit (extend G B) t = candidate sig kit G t.
Proof. destruct t; cbn [candidate scoped_tm]; try reflexivity. apply lookup_below. Qed.

Theorem judge_extend w G B : fitting sig w G ->
  (forall t, scoped_tm (len G) t -> verdict_le (kernel_judge sig kit w G t) (kernel_judge sig kit w (extend G B) t)) /\
  (forall s, scoped_sub (len G) s ->
    Forall2 verdict_le (kernel_judges sig kit w G s) (kernel_judges sig kit w (extend G B) s)).
Proof.
  intros fits. pose proof (world_le_refl sig kit w (proj2 fits)) as same.
  assert (whole : forall t, scoped_tm (len G) t ->
    verdict_le (own_marks sig kit w G t) (own_marks sig kit w (extend G B) t) ->
    verdict_le (kernel_judge sig kit w G t) (kernel_judge sig kit w (extend G B) t)).
  { intros t scope own. rewrite !judge_unfolds, (candidate_extend G B t scope).
    destruct (candidate sig kit G t) as [A|]; [|apply verdict_no_marks].
    apply object_verdict_le; [reflexivity|apply le_same|].
    apply join_le; [exact own|]. apply join_le; [apply verdict_le_refl|now apply extends]. }
  enough (both : (forall A : Ty K, True) /\
    (forall t, scoped_tm (len G) t -> verdict_le (kernel_judge sig kit w G t) (kernel_judge sig kit w (extend G B) t)) /\
    (forall D : Ctx K, True) /\
    (forall s, scoped_sub (len G) s ->
      Forall2 verdict_le (kernel_judges sig kit w G s) (kernel_judges sig kit w (extend G B) s)))
    by (split; apply both).
  apply syntax_ind; try (intros; exact I).
  - intros i scope. apply whole; [exact scope|apply verdict_le_refl].
  - intros D _ A _ s sh scope. apply whole; [exact scope|]. cbn [own_marks].
    apply (coherence_grows sig kit kit grows w w (fun t => t)).
    + now apply sh.
    + now rewrite map_id.
    + apply extended_objects. exact grows.
  - intros k _. apply whole; [exact I|apply verdict_le_refl].
  - intros k ix s sh scope. apply whole; [exact scope|]. cbn [own_marks].
    destruct (head (rule_of kit) k ix) as [r|]; [|apply verdict_no_marks].
    split; [cbn [jinv]|apply le_same]. apply or_le; [apply le_same|]. unfold lifts_inv.
    unfold bool_implies. rewrite !andb_true_iff. intros [[lift [bound scoped]] all].
    split; [split; [exact lift|split; assumption]|].
    apply (proj2 (proj2 (proj2 (scope_test (room sig w))))) in scoped. apply Nat.leb_le in bound.
    rewrite forallb_forall in *. intros h present. specialize (all h present).
    destruct h as [| | | |E ks n A tags []]; try exact all.
    refine (proj1 (proj2 (proj2 (proj2 (proj2 (judge_mono sig kit kit grows stable)))) ix n _ _ E _) all).
    apply premise_world_le; [exact stable|..].
    + unfold argument_world, Worlds.room. cbn [values]. now rewrite compose_length.
    + apply argument_world_le; [exact same|exact scoped|exact bound|now apply sh].
  - intros _. constructor.
  - intros s sh t th [scope_s scope_t]. cbn [kernel_judges]. apply Forall2_app; [now apply sh|].
    constructor; [now apply th|constructor].
Qed.

Section Structural.
Context (P : world K -> Data K -> rule K -> bool)
  (P_mono : forall env env' ix r, parameters r <= room sig env -> world_le sig kit env env' ->
     P env ix r = true -> P env' ix r = true).

Fixpoint infer_scope w G t {struct t} : forall A, infer_tm sig kit P w G t = Some A -> scoped_tm (len G) t
with check_scope w G s {struct s} : forall D ns, check_sub sig kit P w G s D ns = true -> scoped_sub (len G) s.
Proof.
  - destruct t as [i|D B s|k|k ix s]; intros A.
    + exact (lookup_some_len G i A).
    + rewrite infer_coh. destruct (check_ctx sig kit P (top sig [] (len D)) D && check_ty sig kit P (top sig [] (len D)) D B);
        [|cbn [andb]; discriminate].
      destruct (check_sub sig kit P w G s D []) eqn:args; [|cbn [andb]; discriminate].
      intros _. exact (check_scope w G s D [] args).
    + intros; exact I.
    + rewrite infer_former. destruct (head (rule_of kit) k ix) as [r|]; [|discriminate].
      destruct (check_sub sig kit P w G s (arity r) (arity_marks r)) eqn:args; [|cbn [andb]; discriminate].
      intros _. exact (check_scope w G s _ _ args).
  - destruct s as [|s t]; intros D ns; [intros; exact I|]. destruct D as [|D A]; [cbn; discriminate|].
    rewrite check_sub_extend, !andb_true_iff. intros [[rest typed] _]. split; [exact (check_scope w G s D [] rest)|].
    destruct (infer_tm sig kit P w G t) as [C|] eqn:found; [|discriminate]. exact (infer_scope w G t C found).
Qed.

Lemma satisfies_extend w G B s ns : fitting sig w G -> scoped_sub (len G) s ->
  satisfies_marks sig kit w G s ns = true -> satisfies_marks sig kit w (extend G B) s ns = true.
Proof.
  intros fits scope. unfold satisfies_marks. rewrite !forallb_forall. intros all [i tag] present.
  specialize (all (i, tag) present). cbn beta iota in *. apply andb_true_iff in all as [bound marked].
  rewrite bound. cbn [andb]. apply Nat.ltb_lt in bound.
  pose proof (proj1 (judge_extend w G B fits) _ (scoped_lookup _ s i bound scope)) as here.
  unfold satisfies_mark in *. destruct tag; [exact (proj1 here marked)|exact (proj2 here marked)|exact marked].
Qed.

Fixpoint infer_extend w G B t {struct t} : fitting sig w G -> scoped_tm (room sig w) t ->
  forall A, infer_tm sig kit P w G t = Some A -> infer_tm sig kit P w (extend G B) t = Some A
with check_extend w G B s {struct s} : fitting sig w G -> scoped_sub (room sig w) s ->
  forall D ns, check_sub sig kit P w G s D ns = true -> check_sub sig kit P w (extend G B) s D ns = true.
Proof.
  - destruct t as [i|D C s|k|k ix s]; intros fits scope A.
    + cbn [infer_tm]. intros found. rewrite lookup_below; [exact found|exact (lookup_some_len G i A found)].
    + rewrite !infer_coh.
      destruct (check_ctx sig kit P (top sig [] (len D)) D && check_ty sig kit P (top sig [] (len D)) D C);
        [|cbn [andb]; discriminate].
      destruct (check_sub sig kit P w G s D []) eqn:args; [|cbn [andb]; discriminate].
      rewrite (check_extend w G B s fits scope D [] args). exact (fun found => found).
    + discriminate.
    + rewrite !infer_former. destruct (head (rule_of kit) k ix) as [r|] eqn:found; [|discriminate].
      destruct (check_sub sig kit P w G s (arity r) (arity_marks r)) eqn:args; [|cbn [andb]; discriminate].
      destruct (P (premises_at sig kit w G s r) ix r) eqn:held; [|cbn [andb]; discriminate].
      assert (bound : parameters r <= sub_len K s)
        by (rewrite (check_sub_len sig kit P _ _ _ _ _ args); exact (proj1 (head_scope (rule_of kit) k ix r found))).
      assert (room_ok : parameters r <= room sig (premises_at sig kit w G s r))
        by (unfold Typing.premises_at, argument_world, Worlds.room; cbn [values]; now rewrite compose_length).
      rewrite (check_extend w G B s fits scope _ _ args).
      change (premises_at sig kit w (extend G B) s r) with
        (argument_world sig w (kernel_judges sig kit w (extend G B) s) s r).
      rewrite (P_mono _ _ ix r room_ok
        (argument_world_le sig kit w w s _ _ r (world_le_refl sig kit w (proj2 fits)) scope bound
           (proj2 (judge_extend w G B fits) s (check_scope w G s _ _ args))) held).
      exact (fun found => found).
  - destruct s as [|s t]; intros fits scope D ns; destruct D as [|D A]; try (cbn; discriminate).
    + exact (satisfies_extend w G B sub_empty ns fits I).
    + destruct scope as [scope_s scope_t].
      rewrite !check_sub_extend, !andb_true_iff. intros [[rest typed] marked]. repeat split.
      * exact (check_extend w G B s fits scope_s D [] rest).
      * eapply matches_mono; [|exact typed]. intros C found. now apply infer_extend.
      * apply (satisfies_extend w G B _ ns fits); [|exact marked].
        split; [exact (check_scope w G s D [] rest)|].
        destruct (infer_tm sig kit P w G t) as [C|] eqn:found; [|discriminate]. exact (infer_scope w G t C found).
Qed.
End Structural.
End RawWeakening.

Lemma check_row_extend sig kit (grows : kernel_le sig kit kit) (stable : hook_stable (hook kit))
    (extends : evidence_extends sig kit) w G B r :
  fitting sig w G -> check_row sig kit w G r = true -> check_row sig kit w (extend G B) r = true.
Proof.
  intros fits. unfold check_row. rewrite !andb_true_iff. intros [scope checked]. split; [exact scope|].
  rewrite forallb_forall in scope.
  assert (scoped : forall u, In u (row_terms sig r) -> scoped_tm (room sig w) u)
    by (intros u present; apply tm_scoped_iff; exact (scope u present)).
  pose (P := premises_ok sig kit false (fuel r)).
  pose proof (fun u present A => infer_extend sig kit grows stable extends P (premises_ok_mono sig kit grows stable (fuel r))
    w G B u fits (scoped u present) A) as moved.
  assert (judged : forall u A, infer_tm sig kit P w G u = Some A ->
      verdict_le (kernel_judge sig kit w G u) (kernel_judge sig kit w (extend G B) u))
    by (intros u A found; exact (proj1 (judge_extend sig kit grows stable extends w G B fits) u
      (infer_scope sig kit P w G u A found))).
  assert (carry : forall u, In u (row_terms sig r) -> forall A, type_matches sig (infer_tm sig kit P w G u) A = true ->
      type_matches sig (infer_tm sig kit P w (extend G B) u) A = true)
    by (intros u present A; apply matches_mono; intros C found; now apply moved).
  assert (typed_of : forall u A, type_matches sig (infer_tm sig kit P w G u) A = true -> infer_tm sig kit P w G u = Some A)
    by (intros u A; apply type_matches_sound).
  unfold row_terms in carry, moved. revert checked. fold P. intros checked. revert checked carry moved.
  destruct (witness r) as [s s' l e|th t'], (claim r); try discriminate; intros checked carry moved.
  - destruct (infer_tm sig kit P w G (subject r)) as [[|C f g]|] eqn:typed; try discriminate.
    rewrite (moved (subject r) ltac:(now left) _ typed).
    repeat rewrite andb_true_iff in checked |- *.
    destruct checked as [[[[[one two] three] four] five] six].
    repeat split.
    + exact (carry s ltac:(cbn; tauto) _ one).
    + exact (carry s' ltac:(cbn; tauto) _ two).
    + exact (carry l ltac:(cbn; tauto) _ three).
    + exact (carry e ltac:(cbn; tauto) _ four).
    + exact (proj1 (judged l _ (typed_of _ _ three)) five).
    + exact (proj1 (judged e _ (typed_of _ _ four)) six).
  - destruct (infer_tm sig kit P w G th) as [[|X a b]|] eqn:typed; try discriminate.
    rewrite (moved th ltac:(cbn; tauto) _ typed).
    repeat rewrite andb_true_iff in checked |- *. destruct checked as [[[[here other] ends] invertible] pseudo].
    repeat split; [exact (carry (subject r) ltac:(cbn; tauto) _ here)|exact (carry t' ltac:(cbn; tauto) _ other)|exact ends|
      exact (proj1 (judged th _ typed) invertible)|].
    exact (proj2 (judged t' _ (typed_of _ _ other)) pseudo).
Qed.

(* Certificates weaken: a row accepted in G is accepted in G extended. *)
Section CertificateWeakening.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (base : formers K) (stable : hook_stable (hook base)).
Local Abbreviation cert_kit := (cert_kit sig base).

Theorem cert_extends c : evidence_extends sig (cert_kit c).
Proof.
  induction c as [|r rest IH]; intros w G B t fits scope; [apply verdict_no_marks|].
  cbn [cert_kit evidence with_evidence Certificates.cert_evidence].
  apply join_le; [exact (IH w G B t fits scope)|].
  change (with_evidence base (Certificates.cert_evidence sig base rest)) with (cert_kit rest).
  destruct (eqb_tm K (eqb_const sig) t (subject r) && check_row sig (cert_kit rest) w G r) eqn:accepted;
    [|apply verdict_no_marks].
  apply andb_true_iff in accepted as [here checked].
  rewrite here, (check_row_extend sig (cert_kit rest) (cert_self_le sig base stable rest) stable IH w G B r fits checked).
  apply verdict_le_refl.
Qed.

Theorem cert_weakens c : evidence_weakens sig (cert_kit c).
Proof.
  intros w G B t A fits typed. apply (cert_extends c w G B t fits).
  exact (proj1 (ok_tm_scope sig _ _ _ _ _ typed)).
Qed.
End CertificateWeakening.

(* Substitution: the rows of a certificate, substituted along s, are accepted in
   the target, in the kernel that also has the original rows and rows for the
   marks of s. The new fuel is the depth of the substituted derivations. *)
Section Syntax.
Context {K : Type}.

Lemma dim_subst (B : Ty K) s : dim K (subst_ty B s) = dim K B.
Proof. induction B as [|B IH a b]; cbn [subst_ty dim]; [reflexivity|now rewrite IH]. Qed.

Lemma ty_args_subst (B : Ty K) s : ty_args (subst_ty B s) = compose K (ty_args B) s.
Proof. induction B as [|B IH a b]; cbn [subst_ty ty_args compose]; [reflexivity|now rewrite IH]. Qed.

Lemma left_type_subst (B : Ty K) f g u t s :
  subst_ty (left_type B f g u t) s =
  left_type (subst_ty B s) (subst_tm K f s) (subst_tm K g s) (subst_tm K u s) (subst_tm K t s).
Proof. unfold left_type, composition, identity. cbn [subst_ty subst_tm compose]. now rewrite dim_subst, ty_args_subst. Qed.

Lemma right_type_subst (B : Ty K) f g t u s :
  subst_ty (right_type B f g t u) s =
  right_type (subst_ty B s) (subst_tm K f s) (subst_tm K g s) (subst_tm K t s) (subst_tm K u s).
Proof. unfold right_type, composition, identity. cbn [subst_ty subst_tm compose]. now rewrite dim_subst, ty_args_subst. Qed.

Definition subst_generator (x : generator K) s : generator K :=
  match x with
  | g_intro u u' l e => g_intro (subst_tm K u s) (subst_tm K u' s) (subst_tm K l s) (subst_tm K e s)
  | g_conj th t' => g_conj (subst_tm K th s) (subst_tm K t' s)
  end.
Definition subst_row (r : row K) s n : row K :=
  {| subject := subst_tm K (subject r) s; claim := claim r; witness := subst_generator (witness r) s; fuel := n |}.
End Syntax.

Section RowSubstitution.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (name_refl : forall k, eqb_const sig k k = true).
Context (kit kit' : formers K) (grows : kernel_le sig kit kit') (stable : hook_stable (hook kit')).
Context (w w' : world K) (D G : Ctx K) (s : Sub K) (moved : carries sig kit' w s w')
  (sub : ok_sub sig kit' w' G s D (given w)) (moves : evidence_moves sig kit kit' w w' D G s)
  (ambient : ok_ctx sig kit w D) (fits : len D <= room sig w).

Lemma same_refl (t : Tm K) : eqb_tm K (eqb_const sig) t t = true.
Proof. exact (proj1 (proj2 (syntax_eqb_refl sig name_refl)) t). Qed.

(* A typing derivation in the source gives one in the target, and fuel for the checker *)
Lemma carried u A : ok_tm sig kit w D u A ->
  { n : nat & forall m, n <= m ->
    infer_tm sig kit' (premises_ok sig kit' false m) w' G (subst_tm K u s) = Some (subst_ty A s) }.
Proof.
  intros d. pose proof (ok_tm_carry sig kit kit' grows stable w D u A d fits w' G s moved moves sub) as d'.
  exists (tm_depth sig kit' w' G _ _ d'). intros m enough.
  exact (proj2 (tm_complete sig kit' name_refl false m w' G _ _ d' (or_intror enough))).
Qed.

Lemma moved_scope u : tm_scoped (room sig w) u = true -> tm_scoped (room sig w') (subst_tm K u s) = true.
Proof.
  intros scope. apply tm_scoped_iff in scope. apply tm_scoped_iff.
  destruct moved as [x carried]. apply (proj1 (proj2 (subst_scoped _ s (source_scoped _ _ _ _ _ _ carried)))).
  apply (scoped_mono (room sig w)); [exact scope|exact (source_len _ _ _ _ _ _ carried)].
Qed.

Lemma judged u A : ok_tm sig kit w D u A ->
  verdict_le (kernel_judge sig kit w D u) (kernel_judge sig kit' w' G (subst_tm K u s)).
Proof. exact (judge_subst sig kit kit' grows stable w w' D G s moved sub moves u A). Qed.

Theorem check_row_subst r : check_row sig kit w D r = true ->
  { n : nat & check_row sig kit' w' G (subst_row r s n) = true }.
Proof.
  intros checked. pose proof (check_row_sound sig kit w D r ambient checked) as holds.
  unfold check_row in checked. apply andb_prop in checked as [scope _].
  rewrite forallb_forall in scope.
  assert (scope' : forall n, forallb (tm_scoped (room sig w')) (row_terms sig (subst_row r s n)) = true).
  { intros n. rewrite forallb_forall. unfold row_terms in *. cbn [subst_row subject witness] in *.
    destruct (witness r); cbn [subst_generator] in *; intros u present;
      repeat destruct present as [<-|present]; try contradiction; apply moved_scope, scope; cbn; tauto. }
  unfold check_row, row_holds in *. cbn [subst_row subject claim witness fuel] in *.
  destruct (witness r) as [u u' l e|th t'], (claim r); try contradiction; cbn [subst_generator].
  - destruct holds as (B & f & g & (((((dt & du) & du') & dl) & de) & linv) & rinv).
    destruct (carried _ _ dt) as [n1 t1], (carried _ _ du) as [n2 t2], (carried _ _ du') as [n3 t3],
      (carried _ _ dl) as [n4 t4], (carried _ _ de) as [n5 t5].
    pose (n := Nat.max n1 (Nat.max n2 (Nat.max n3 (Nat.max n4 n5)))).
    exists n. rewrite (scope' n). cbn [andb].
    rewrite (t1 n ltac:(lia)). cbn [subst_ty].
    rewrite (t2 n ltac:(lia)), (t3 n ltac:(lia)), (t4 n ltac:(lia)), (t5 n ltac:(lia)).
    rewrite left_type_subst, right_type_subst. cbn [subst_ty]. rewrite !type_matches_refl by exact name_refl.
    rewrite (proj1 (judged _ _ dl) linv), (proj1 (judged _ _ de) rinv). reflexivity.
  - destruct holds as (X & (((ends & dt) & dt') & invertible) & pseudo).
    destruct (carried _ _ dt) as [n2 t2], (carried _ _ dt') as [n3 t3].
    destruct ends as [dth|dth]; destruct (carried _ _ dth) as [n1 t1];
      pose (n := Nat.max n1 (Nat.max n2 n3)); exists n; rewrite (scope' n); cbn [andb];
      rewrite (t1 n ltac:(lia)); cbn [subst_ty]; rewrite (t2 n ltac:(lia)), (t3 n ltac:(lia));
      rewrite !type_matches_refl by exact name_refl; rewrite !same_refl; cbn [andb orb];
      [|rewrite orb_true_r]; cbn [andb];
      rewrite (proj1 (judged _ _ dth) invertible), (proj2 (judged _ _ dt') pseudo); reflexivity.
Qed.
End RowSubstitution.

Lemma subject_typed sig kit w G (r : row (constants sig)) :
  row_holds sig kit w G r -> { A : Ty (constants sig) & ok_tm sig kit w G (subject r) A }.
Proof.
  unfold row_holds. destruct (witness r), (claim r); try contradiction.
  - intros (B & f & g & (((((dt & _) & _) & _) & _) & _) & _). eexists. exact dt.
  - intros (X & (((_ & dt) & _) & _) & _). eexists. exact dt.
Qed.

Section CertificateSubstitution.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (name_refl : forall k, eqb_const sig k k = true).
Context (base : formers K) (stable : hook_stable (hook base)).
Local Abbreviation cert_kit := (cert_kit sig base).
Local Abbreviation cert_evidence := (cert_evidence sig base).

Lemma cert_carries c c' w s w' : carries sig (cert_kit c) w s w' -> carries sig (cert_kit c') w s w'.
Proof. intros [r moved]. exists r. destruct moved as [a b d e f g h]. constructor; assumption. Qed.

(* The source context is well-formed without evidence; s is a substitution in
   the kernel of a certificate c0 that ends with the certificate c. *)
Context (w w' : world K) (D G : Ctx K) (s : Sub K)
  (fits : fitting sig w D) (fits' : fitting sig w' G)
  (plain : ok_ctx sig (cert_kit []) w D)
  (c0 : certificate K) (moved : carries sig (cert_kit c0) w s w')
  (sub : ok_sub sig (cert_kit c0) w' G s D (given w)).

Theorem cert_moves c : { k : certificate K & c0 = k ++ c } ->
  { c' : certificate K & { new : certificate K & c' = new ++ c0 } *
    (forall t, verdict_le (cert_evidence c w D t) (kernel_judge sig (cert_kit c') w' G (subst_tm K t s))) }.
Proof.
  induction c as [|r rest IH]; intros suffix.
  { exists c0. split; [now exists []|]. intros t. apply verdict_no_marks. }
  destruct suffix as [k e].
  destruct IH as (c1 & e1 & moves1); [exists (k ++ [r]); rewrite e, <- app_assoc; reflexivity|].
  assert (grows : kernel_le sig (cert_kit rest) (cert_kit c1)).
  { destruct e1 as [new ->]. rewrite e.
    replace (new ++ k ++ r :: rest) with ((new ++ k ++ [r]) ++ rest) by (now rewrite <- !app_assoc).
    apply certificate_le. exact stable. }
  assert (sub1 : ok_sub sig (cert_kit c1) w' G s D (given w)).
  { destruct e1 as [new ->]. apply (ok_sub_mono sig (cert_kit c0) _ (certificate_le sig base stable c0 new) stable
      w' G s D (given w) sub w' (proj1 fits') (world_le_refl sig _ w' (proj2 fits'))). }
  assert (ambient : ok_ctx sig (cert_kit rest) w D).
  { pose proof (certificate_le sig base stable [] rest) as le. rewrite app_nil_r in le.
    exact (ok_ctx_mono sig _ _ le stable w D plain w (proj1 fits) (world_le_refl sig _ w (proj2 fits))). }
  pose proof (cert_carries c0 c1 w s w' moved) as moved1.
  assert (moves : evidence_moves sig (cert_kit rest) (cert_kit c1) w w' D G s) by (intros t A _; apply moves1).
  cbn [Certificates.cert_evidence]. change (with_evidence base (Certificates.cert_evidence sig base rest)) with (cert_kit rest).
  destruct (check_row sig (cert_kit rest) w D r) eqn:accepted.
  - destruct (check_row_subst sig name_refl (cert_kit rest) (cert_kit c1) grows stable w w' D G s moved1 sub1 moves
      ambient (proj1 fits) r accepted) as [n checked].
    exists (subst_row r s n :: c1). split; [destruct e1 as [new ->]; now exists (subst_row r s n :: new)|].
    intros t. apply join_least.
    + eapply verdict_trans; [exact (moves1 t)|].
      exact (proj1 (proj2 (judge_mono sig _ _ (certificate_le sig base stable c1 [subst_row r s n]) stable))
        _ w' w' G (world_le_refl sig _ w' (proj2 fits'))).
    + rewrite andb_true_r. destruct (eqb_tm K (eqb_const sig) t (subject r)) eqn:here; [|apply verdict_no_marks].
      apply same_sound in here. subst t.
      pose proof (check_row_sound sig (cert_kit c1) w' G _ (ok_sub_ambient sig _ _ _ _ _ _ sub1) checked) as holds.
      destruct (subject_typed sig _ _ _ _ holds) as [A typed]. cbn [subst_row subject] in typed.
      eapply verdict_trans; [|exact (absorb_evidence sig (cert_kit (subst_row r s n :: c1)) w' G _ A
        (ok_candidate sig _ _ _ _ _ typed))].
      cbn [Certificates.cert_kit evidence with_evidence Certificates.cert_evidence subst_row subject claim].
      change (with_evidence base (Certificates.cert_evidence sig base c1)) with (cert_kit c1).
      rewrite same_refl by exact name_refl. cbn [andb].
      change (check_row sig (cert_kit c1) w' G (subst_row r s n) = true) in checked.
      rewrite checked. split; cbn [join jinv jps]; intros yes; now rewrite yes, orb_true_r.
  - exists c1. split; [exact e1|]. intros t. apply join_least; [exact (moves1 t)|].
    rewrite andb_false_r. apply verdict_no_marks.
Qed.

Theorem cert_evidence_moves c : { k : certificate K & c0 = k ++ c } ->
  { c' : certificate K & { new : certificate K & c' = new ++ c0 } * evidence_moves sig (cert_kit c) (cert_kit c') w w' D G s }.
Proof.
  intros suffix. destruct (cert_moves c suffix) as (c' & e & moves). exists c'. split; [exact e|].
  intros t A _. apply moves.
Qed.
End CertificateSubstitution.

(* End to end: a term typed with a certificate, substituted, is typed with the
   substituted certificate, when the source context needs no evidence. *)
Theorem cert_ok_tm_subst sig (name_refl : forall k, eqb_const sig k k = true) base (stable : hook_stable (hook base))
    c ms D t A :
  ok_tm sig (cert_kit sig base c) (top sig ms (len D)) D t A ->
  ok_ctx sig (cert_kit sig base []) (top sig ms (len D)) D ->
  forall c0 k w G s, c0 = k ++ c -> fitting sig w G -> ok_sub sig (cert_kit sig base c0) w G s D ms ->
  { c' : certificate (constants sig) & { new : certificate (constants sig) & c' = new ++ c0 } *
    ok_tm sig (cert_kit sig base c') w G (subst_tm (constants sig) t s) (subst_ty A s) }.
Proof.
  intros d plain c0 k w G s e fits sub.
  pose proof (substitution_carries sig _ w G s D ms fits sub) as moved.
  destruct (cert_evidence_moves sig name_refl base stable (top sig ms (len D)) w D G s (fitting_top sig ms D) fits
    plain c0 moved sub c (existT _ k e)) as (c' & [new e'] & moves).
  exists c'. split; [now exists new|].
  assert (grows : kernel_le sig (cert_kit sig base c) (cert_kit sig base c'))
    by (rewrite e', e, app_assoc; apply certificate_le; exact stable).
  assert (sub' : ok_sub sig (cert_kit sig base c') w G s D ms).
  { rewrite e'. exact (ok_sub_mono sig _ _ (certificate_le sig base stable c0 new) stable w G s D ms sub w
      (proj1 fits) (world_le_refl sig _ w (proj2 fits))). }
  exact (ok_tm_subst sig _ _ grows stable ms D t A d w G s fits moves sub').
Qed.
