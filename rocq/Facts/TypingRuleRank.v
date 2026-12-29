(* A rank for the structural rows and the rows with displayed typing premises.
   The requested type of a term and the target types of an argument list are
   compared syntactically. A substitution also checks its target context. *)
From CaTTExp.Kernel Require Import OperationHeads Rules.
From CaTTExp.Facts Require Import OperationHeadBounds RuleResultScope Substitution RuleHeadBounds.

Definition sum_sizes {X : Type} (size : X -> nat) (xs : list X) : nat :=
  fold_right (fun x n => size x + n) 0 xs.

Section SyntaxRank.
Context (symbol_cost : nat -> nat).

Fixpoint type_rank (A : ty) : nat :=
  match A with
  | star => 1
  | maps Xs Z => 1 + sum_sizes term_rank Xs + term_rank Z
  | cell _ _ B t u => 1 + type_rank B + term_rank t + term_rank u
  end
with term_rank (t : tm) : nat :=
  let args := sum_sizes term_rank in
  let faces := sum_sizes (fun p : tm * tm => term_rank (fst p) + term_rank (snd p)) in
  match t with
  | var _ => 1
  | coh D A s => 3 + sum_sizes (fun B => S (type_rank B)) D + type_rank A + args s
  | op h s => 3 + symbol_cost h + args s
  | con M C p s => 2 + motive_rank M + type_rank C + term_rank p + args s
  | conb M C p => 2 + motive_rank M + type_rank C + term_rank p
  | inv _ _ A x y t s s' l r => 2 + type_rank A + args [x; y; t; s; s'; l; r]
  | gen P _ => 1 + signature_rank P
  | lft P s _ => 1 + signature_rank P + args s
  (* The displayed arity inserts the free arrow of rank 15 and one cell
     constructor per pair of faces. *)
  | arr Xs Ys A bs p q r _ => 17 + length bs + args Xs + args Ys + faces bs + args [A; p; q; r]
  | res _ A C Ws t _ => 2 + args Ws + args [A; C; t]
  end
with telescope_rank (E : tel) : nat :=
  let args := sum_sizes term_rank in
  match E with
  | ePt _ _ A u => 5 + 2 * type_rank A + term_rank u
  | eLift P s | eMor P s => 1 + signature_rank P + args s
  | eArr Xs Ys A bs p q r =>
      1 + args Xs + args Ys +
      sum_sizes (fun p : tm * tm => term_rank (fst p) + term_rank (snd p)) bs +
      args [A; p; q; r]
  | eRes _ A C Ws t => 1 + args Ws + args [A; C; t]
  end
with signature_rank (P : sg) : nat :=
  match P with Sg _ es => 1 + sum_sizes entry_rank es end
with entry_rank (e : entry) : nat :=
  let faces := sum_sizes (fun p : tm * tm => term_rank (fst p) + term_rank (snd p)) in
  match e with
  | carrier | el _ _ => 1
  | proj B | over B | over_cell_first B _ => 1 + term_rank B
  | field A _ => 1 + type_rank A
  | over_value w _ | over_value_first w _ => 1 + value_rank w
  | over_cell w c i _ => 1 + sum_sizes term_rank (w :: c :: i)
  | star_cell _ F G _ bs | star_cell_first F G _ bs =>
      1 + value_rank F + value_rank G + faces bs
  end
with value_rank (w : value) : nat :=
  match w with
  | pulled X t N F => 1 + term_rank X + term_rank t + term_rank N + family_rank F
  | itself N F => 1 + term_rank N + family_rank F
  | structure Z P => 1 + term_rank Z + signature_rank P
  end
with family_rank (F : family) : nat :=
  match F with
  | Fam _ _ G => 1 + sum_sizes term_rank G
  | Val w => 1 + value_rank w
  end
with motive_rank (M : contraction_motive) : nat :=
  match M with
  | ordinary_motive E => 1 + telescope_rank E
  | family_motive P sigma sources _ F G =>
      1 + signature_rank P + sum_sizes term_rank sigma + sum_sizes term_rank sources +
        motive_value_rank F + motive_value_rank G
  end
with motive_value_rank (w : motive_value) : nat :=
  match w with
  | motive_direct w => 1 + value_rank w
  | motive_after w f => 1 + value_rank w + term_rank f
  end.

Definition context_rank := sum_sizes (fun A => S (type_rank A)).
Definition arguments_rank := sum_sizes term_rank.

Definition judgment_rank (J : judgment) : nat :=
  match J with
  | j_ctx Γ => context_rank Γ
  | j_ty Γ A => context_rank Γ + type_rank A
  | j_tm Γ t _ => context_rank Γ + term_rank t
  | j_args Γ s _ => context_rank Γ + arguments_rank s + 1
  | j_sub Γ s Δ => context_rank Γ + arguments_rank s + 2 + context_rank Δ
  | j_side _ => 0
  | j_natural Γ P C D => context_rank Γ + signature_rank P + type_rank C +
      match D with
      | no_families => 1
      | displayed_families sources _ F G =>
          arguments_rank sources + motive_value_rank F + motive_value_rank G + 1
      end
  end.

End SyntaxRank.

Lemma sum_sizes_app {X : Type} (size : X -> nat) xs ys :
  sum_sizes size (xs ++ ys) = sum_sizes size xs + sum_sizes size ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (size x + sum_sizes size (xs ++ ys) =
    size x + sum_sizes size xs + sum_sizes size ys).
  rewrite IH. lia.
Qed.

Lemma member_size_le_sum {X : Type} (size : X -> nat) x xs :
  In x xs -> size x <= sum_sizes size xs.
Proof.
  induction xs as [|y ys IH]; [contradiction|].
  change (y = x \/ In x ys -> size x <= size y + sum_sizes size ys).
  intros [<-|in_tail]; [lia|]. specialize (IH in_tail); lia.
Qed.

Local Lemma term_rank_positive cost t : 0 < term_rank cost t.
Proof. destruct t; cbn [term_rank]; lia. Qed.

Definition typing_rule_decreases cost J (ps : list judgment) : Prop :=
  Forall (fun P => judgment_rank cost P < judgment_rank cost J) ps.

Lemma structural_typing_rules_decrease Σ cost J ps :
  rule Σ J ps ->
  (match J with j_tm _ _ _ | j_natural _ _ _ _ => False | _ => True end) ->
  typing_rule_decreases cost J ps.
Proof.
  intros row structural. destruct row; try contradiction.
  all: unfold typing_rule_decreases.
  - constructor.
  - apply Forall_cons; [|constructor].
    change (context_rank cost Γ + type_rank cost A <
      S (type_rank cost A) + context_rank cost Γ). lia.
  - apply Forall_cons; [|constructor]. cbn [judgment_rank type_rank]; lia.
  - apply Forall_cons. { cbn [judgment_rank type_rank]; lia. }
    apply Forall_forall. intros K [X [<- listed]]%in_map_iff.
    pose proof (member_size_le_sum (term_rank cost) X (Z :: Xs) listed) as below.
    change (term_rank cost X <= term_rank cost Z + arguments_rank cost Xs) in below.
    change (context_rank cost Γ + term_rank cost X <
      context_rank cost Γ + (1 + arguments_rank cost Xs + term_rank cost Z)). lia.
  - repeat apply Forall_cons; try apply Forall_nil. all: cbn [judgment_rank type_rank]; lia.
  - apply Forall_cons; [|constructor]. cbn [judgment_rank arguments_rank sum_sizes fold_right]; lia.
  - apply Forall_cons; [|apply Forall_cons; [|constructor]].
    + change (context_rank cost Γ + arguments_rank cost s + 1 <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1).
      pose proof (term_rank_positive cost t); lia.
    + change (context_rank cost Γ + term_rank cost t <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1).
      lia.
  - repeat apply Forall_cons; try apply Forall_nil. all: cbn [judgment_rank]; lia.
  - constructor.
Qed.

Definition term_typing_rule_decreases Σ cost t : Prop :=
  forall Γ A ps, rule_tm Σ Γ t = Some (ps, A) ->
    typing_rule_decreases cost (j_tm Γ t A) ps.

Lemma variable_typing_rule_decreases Σ cost i :
  term_typing_rule_decreases Σ cost (var i).
Proof.
  intros Γ A ps computed. cbn [rule_tm] in computed.
  destruct (nth_error Γ i); [|discriminate]. injection computed as <- _.
  repeat apply Forall_cons; try apply Forall_nil. cbn [judgment_rank term_rank]; lia.
Qed.

Lemma coherence_typing_rule_decreases Σ cost D A s :
  term_typing_rule_decreases Σ cost (coh D A s).
Proof.
  intros Γ B ps [= <- _]. apply Forall_cons.
  { cbn [judgment_rank term_rank]. unfold context_rank. lia. }
  apply Forall_cons.
  { cbn [judgment_rank term_rank]. lia. }
  apply Forall_cons; [|constructor].
  cbn [judgment_rank term_rank]. unfold context_rank, arguments_rank.
  lia.
Qed.

Lemma operation_typing_rule_decreases Σ cost h s :
  (forall D A, symbol Σ h = Some (D, A) -> context_rank cost D <= cost h) ->
  term_typing_rule_decreases Σ cost (op h s).
Proof.
  intros arity Γ B ps computed. cbn [rule_tm] in computed.
  destruct (symbol Σ h) as [[D A]|] eqn:found; [|discriminate].
  injection computed as <- _. pose proof (arity _ _ eq_refl) as budget.
  repeat apply Forall_cons; try apply Forall_nil. cbn [judgment_rank term_rank]. unfold arguments_rank; lia.
Qed.

Lemma inverse_typing_rule_decreases Σ cost b g A x y t s s' l r :
  term_typing_rule_decreases Σ cost (inv b g A x y t s s' l r).
Proof.
  intros Γ B ps computed. destruct A;
    cbn [rule_tm] in computed; injection computed as <- _.
  all: unfold typing_rule_decreases; repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank type_rank term_rank sum_sizes fold_right]; lia.
Qed.

Lemma residual_typing_rule_decreases Σ cost left A C Ws t i :
  term_typing_rule_decreases Σ cost (res left A C Ws t i).
Proof.
  intros Γ B ps computed. cbn [rule_tm] in computed.
  destruct (i <? 2); [|discriminate]. injection computed as <- _.
  destruct left; unfold typing_rule_decreases; repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank type_rank term_rank];
    rewrite ?sum_sizes_app; unfold sum_sizes; cbn [fold_right]; lia.
Qed.

Local Lemma fold_arrow_boundary_rank cost bs g A :
  type_rank cost (fold_left (fun B '(k, s, t) => cell k g B s t)
     (map (fun b : tm * tm => (To, fst b, snd b)) bs) A) =
    type_rank cost A + length bs +
    sum_sizes (fun b => term_rank cost (fst b) + term_rank cost (snd b)) bs.
Proof.
  revert A. induction bs as [|[s t] bs IH]; intros A.
  - cbn [fold_left map length sum_sizes fold_right]. lia.
  - cbn [fold_left map fst snd].
    rewrite IH. cbn [type_rank length sum_sizes fold_right fst snd].
    unfold sum_sizes. lia.
Qed.

Lemma arrow_typing_rule_decreases Σ cost Xs Ys A bs p q r i :
  term_typing_rule_decreases Σ cost (arr Xs Ys A bs p q r i).
Proof.
  intros Γ B ps computed. cbn [rule_tm] in computed.
  destruct (i <? 4); [|discriminate]. injection computed as <- _.
  unfold typing_rule_decreases. repeat apply Forall_cons; try apply Forall_nil.
  all: cbn [judgment_rank term_rank].
  - unfold ty_of, arr_hom. cbn [faces gap_of base_of base_ty].
    rewrite fold_arrow_boundary_rank. cbn [type_rank]. rewrite sum_sizes_app.
    cbn [sum_sizes fold_right].
    replace (term_rank cost I_) with 15 by reflexivity.
    unfold sum_sizes. lia.
  - cbn [sum_sizes fold_right]. lia.
  - cbn [sum_sizes fold_right]. lia.
  - cbn [sum_sizes fold_right]. lia.
Qed.

Section ChangingSymbolCosts.
Context (cutoff : nat) (old new : nat -> nat).
Context (agree : forall h, h < cutoff -> old h = new h).

Local Definition equal_below {X : Type} (heads left right : X -> nat) (x : X) :=
  heads x <= cutoff -> left x = right x.
Local Abbreviation term_equal :=
  (equal_below term_head_bound (term_rank old) (term_rank new)).

Local Lemma sum_sizes_equal_below {X : Type} heads left right (xs : list X) :
  list_all X (equal_below heads left right) xs ->
  equal_below (list_head_bound heads) (sum_sizes left) (sum_sizes right) xs.
Proof.
  induction 1 as [|x head xs _ IH]; unfold equal_below in *; intros bound; [reflexivity|].
  change (Nat.max (heads x) (list_head_bound heads xs) <= cutoff) in bound.
  apply Nat.max_lub_iff in bound as [x_below xs_below].
  change (left x + sum_sizes left xs = right x + sum_sizes right xs).
  now rewrite (head x_below), (IH xs_below).
Qed.

Local Lemma context_sizes_equal_below D :
  list_all ty (equal_below type_head_bound (type_rank old) (type_rank new)) D ->
  equal_below context_head_bound (context_rank old) (context_rank new) D.
Proof.
  intros each. unfold context_head_bound, context_rank.
  apply sum_sizes_equal_below. induction each as [|A at_A D _ IH]; constructor; auto.
  unfold equal_below in *. intros below. now rewrite (at_A below).
Qed.

Local Lemma face_sizes_equal_below bs :
  list_all (tm * tm) (prod_all tm term_equal tm term_equal) bs ->
  equal_below (list_head_bound (fun b => Nat.max (term_head_bound (fst b)) (term_head_bound (snd b))))
    (sum_sizes (fun b => term_rank old (fst b) + term_rank old (snd b)))
    (sum_sizes (fun b => term_rank new (fst b) + term_rank new (snd b))) bs.
Proof.
  intros each. apply sum_sizes_equal_below.
  induction each as [|b [t source u target] bs _ IH]; constructor; auto.
  unfold equal_below in *. cbn [fst snd]. rewrite Nat.max_lub_iff.
  intros [t_below u_below]. now rewrite (source t_below), (target u_below).
Qed.

Local Ltac equal_rank_fields :=
  first [reflexivity
    | solve [eauto 2]
    | solve [eapply context_sizes_equal_below; eassumption]
    | solve [eapply face_sizes_equal_below; eassumption]
    | solve [eapply sum_sizes_equal_below; eassumption]
    | solve [apply agree; lia]
    | lazymatch goal with
      | |- S _ = S _ => apply f_equal; equal_rank_fields
      | |- 2 * _ = 2 * _ => apply (f_equal (fun n => 2 * n)); equal_rank_fields
      | |- _ + _ = _ + _ => apply (f_equal2 Nat.add); equal_rank_fields
      end].

Local Lemma equal_syntax_ranks_below :
  (forall A, equal_below type_head_bound (type_rank old) (type_rank new) A) /\
  (forall t, term_equal t) /\
  (forall E, equal_below telescope_head_bound (telescope_rank old) (telescope_rank new) E) /\
  (forall P, equal_below signature_head_bound (signature_rank old) (signature_rank new) P) /\
  (forall e, equal_below entry_head_bound (entry_rank old) (entry_rank new) e) /\
  (forall w, equal_below value_head_bound (value_rank old) (value_rank new) w) /\
  (forall F, equal_below family_head_bound (family_rank old) (family_rank new) F) /\
  (forall M, equal_below motive_head_bound (motive_rank old) (motive_rank new) M) /\
  (forall w, equal_below motive_value_head_bound (motive_value_rank old) (motive_value_rank new) w).
Proof.
  apply syntax_ind; unfold equal_below in *; intros.
  all: cbn [type_head_bound term_head_bound telescope_head_bound signature_head_bound entry_head_bound
    value_head_bound family_head_bound motive_head_bound motive_value_head_bound
    type_rank term_rank telescope_rank signature_rank entry_rank
    value_rank family_rank motive_rank motive_value_rank] in *.
  all: cbn [sum_sizes fold_right] in |- *.
  all: repeat match goal with bounded : _ <= cutoff |- _ =>
    progress cbn [list_head_bound fold_right] in bounded end.
  all: repeat match goal with
       | bounded : Nat.max _ _ <= _ |- _ => apply Nat.max_lub_iff in bounded as [? ?]
       end.
  all: equal_rank_fields.
Qed.

Lemma context_ranks_agree_below D :
  context_head_bound D <= cutoff -> context_rank old D = context_rank new D.
Proof.
  apply context_sizes_equal_below. induction D; constructor; auto.
  apply (Logic.proj1 equal_syntax_ranks_below).
Qed.
End ChangingSymbolCosts.

From CaTTExp.Facts Require Import CheckedRegistryHeadBounds PrimitiveInterfaceHeadBounds TermFormation.

(* Costs use a prefix of the operation identifiers, including the eight
   primitives. When an arity only uses earlier identifiers, extending the
   cost function preserves the rank already assigned to that arity. *)
Fixpoint prefix_symbol_costs (Σ : list opaque) (count : nat) : nat -> nat :=
  match count with
  | 0 => fun _ => 0
  | S count =>
      let earlier := prefix_symbol_costs Σ count in
      fun h => if h =? count then
        match symbol Σ count with
        | Some (D, _) => context_rank earlier D
        | None => 0
        end
      else earlier h
  end.

Lemma prefix_symbol_costs_agree Σ first last h :
  first <= last -> h < first -> prefix_symbol_costs Σ first h = prefix_symbol_costs Σ last h.
Proof.
  revert first. induction last as [|last IH]; intros first smaller inside; [lia|].
  destruct (Nat.eq_dec first (S last)) as [->|short]. { reflexivity. }
  assert (different : (h =? last) = false) by (apply Nat.eqb_neq; lia).
  cbn [prefix_symbol_costs]. rewrite different. apply IH; lia.
Qed.

Lemma checked_arity_heads_earlier Σ h D A :
  definitions_ok Σ -> symbol Σ h = Some (D, A) -> context_head_bound D <= h.
Proof.
  intros checked found. rewrite symbol_check_equation in found.
  destruct (h <? symbol_count) eqn:primitive.
  - apply Nat.ltb_lt in primitive.
    pose proof (primitive_arity_heads_earlier h primitive) as below.
    injection found as found. rewrite found in below. exact below.
  - apply Nat.ltb_ge in primitive.
    destruct (nth_error Σ (h - symbol_count)) as [o|] eqn:lookup; [|discriminate].
    injection found as <- <-.
    destruct (opaque_declaration_at_prefix Σ _ o checked lookup) as
      (prefix & _ & formed & _).
    pose proof (checked_ordinary_head_bounds _ prefix _ formed) as [ctx _].
    assert (inside : h - symbol_count < length Σ) by (apply nth_error_Some; now rewrite lookup).
    rewrite length_firstn in ctx. lia.
Qed.

Definition typing_symbol_cost Σ := prefix_symbol_costs Σ (symbol_count + length Σ).
Definition raw_typing_rank Σ := judgment_rank (typing_symbol_cost Σ).

Lemma checked_arity_at_symbol_cost Σ h D A :
  definitions_ok Σ -> symbol Σ h = Some (D, A) ->
  context_rank (typing_symbol_cost Σ) D = typing_symbol_cost Σ h.
Proof.
  intros checked found.
  pose proof (symbol_index_in_bound _ _ _ _ found) as inside.
  pose proof (checked_arity_heads_earlier _ _ _ _ checked found) as below.
  unfold typing_symbol_cost.
  transitivity (context_rank (prefix_symbol_costs Σ h) D).
  - symmetry. apply context_ranks_agree_below with (cutoff := h); [|exact below].
    intros i earlier. now apply prefix_symbol_costs_agree; [lia|].
  - transitivity (prefix_symbol_costs Σ (S h) h).
    + cbn [prefix_symbol_costs]. now rewrite Nat.eqb_refl, found.
    + apply prefix_symbol_costs_agree; lia.
Qed.

Theorem checked_operation_typing_rule_decreases Σ h s :
  definitions_ok Σ -> term_typing_rule_decreases Σ (typing_symbol_cost Σ) (op h s).
Proof.
  intros checked. apply operation_typing_rule_decreases.
  intros D A found. rewrite (checked_arity_at_symbol_cost _ _ _ _ checked found). lia.
Qed.

(* The evaluator flattens the argument spine. All those calls still decrease
   the same rank as the declarative argument rows. *)
Lemma flattened_arguments_decrease cost Γ s Δ ps :
  subst_ok Γ s Δ = Some ps -> typing_rule_decreases cost (j_args Γ s Δ) ps.
Proof.
  revert Δ ps. induction s as [|t s IH]; intros [|A Δ] ps built;
    cbn [subst_ok] in built; try discriminate.
  - injection built as <-. apply Forall_cons; [|constructor].
    cbn [judgment_rank arguments_rank sum_sizes fold_right]; lia.
  - destruct (subst_ok Γ s Δ) as [tail|] eqn:earlier; [|discriminate].
    injection built as <-. apply Forall_cons.
    + change (context_rank cost Γ + term_rank cost t <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1). lia.
    + eapply Forall_impl; [|exact (IH Δ tail earlier)].
      intros P lower. cbn [judgment_rank] in lower.
      change (judgment_rank cost P <
        context_rank cost Γ + (term_rank cost t + arguments_rank cost s) + 1).
      lia.
Qed.

(* The remaining cases generate declaration or naturality premises. Their
   rank inequalities involve, in particular, the constructed local context
   and the derived syntax in its types. *)
Definition displayed_typing_premise Σ P J : Prop :=
  exists ps, rule Σ J ps /\ In P ps /\
    match J with
    | j_natural _ _ _ _ => False
    | j_tm _ t _ => match t with
        | var _ | coh _ _ _ | op _ _ | inv _ _ _ _ _ _ _ _ _ _
        | arr _ _ _ _ _ _ _ _ | res _ _ _ _ _ _ => True
        | _ => False
        end
    | _ => True
    end.

Lemma displayed_typing_premise_decreases Σ P J :
  definitions_ok Σ -> displayed_typing_premise Σ P J ->
  raw_typing_rank Σ P < raw_typing_rank Σ J.
Proof.
  intros checked (ps & row & listed & displayed).
  assert (decreases : typing_rule_decreases (typing_symbol_cost Σ) J ps).
  { destruct J; try solve [eapply structural_typing_rules_decrease; [exact row|exact I]].
    - apply term_rule_iff in row. destruct t; try contradiction.
      + eapply variable_typing_rule_decreases; exact row.
      + eapply coherence_typing_rule_decreases; exact row.
      + eapply checked_operation_typing_rule_decreases; eassumption.
      + eapply inverse_typing_rule_decreases; exact row.
      + eapply arrow_typing_rule_decreases; exact row.
      + eapply residual_typing_rule_decreases; exact row.
    - contradiction. }
  unfold typing_rule_decreases in decreases.
  rewrite Forall_forall in decreases. now apply decreases.
Qed.

From Stdlib Require Import Arith.Wf_nat.

Theorem displayed_typing_premises_well_founded Σ :
  definitions_ok Σ -> well_founded (displayed_typing_premise Σ).
Proof.
  intros checked. apply (well_founded_lt_compat _ (raw_typing_rank Σ)).
  intros P J. now apply displayed_typing_premise_decreases.
Qed.
