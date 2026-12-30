(* Only the operations occurring in the displayed syntax contribute to its rank. *)
From CaTTExp.Kernel Require Import OperationHeads Rules.
From CaTTExp.Facts Require Import Substitution TypingSyntaxRank.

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

Local Lemma prefix_sizes_equal_below es :
  list_all entry (equal_below entry_head_bound (entry_rank old) (entry_rank new)) es ->
  equal_below (list_head_bound entry_head_bound)
    (signature_prefix_rank (entry_rank old)) (signature_prefix_rank (entry_rank new)) es.
Proof.
  induction 1 as [|e head es _ IH]; unfold equal_below in *; intros below; [reflexivity|].
  change (Nat.max (entry_head_bound e) (list_head_bound entry_head_bound es) <= cutoff) in below.
  apply Nat.max_lub_iff in below as [e_below es_below].
  cbn [signature_prefix_rank]. now rewrite (head e_below), (IH es_below).
Qed.

(* Compare the symbolic coefficient before reducing the fixed reserve. *)
Local Opaque full_value_entry_limit natural_family_reserve arrow_telescope_multiplier.

(* Dispatch on rank expressions before trying conversion against induction
   hypotheses. Reflexivity on unequal products can expand large coefficients. *)
Local Ltac equal_rank_fields :=
  lazymatch goal with
  | |- ?left = ?right =>
    first [constr_eq left right; reflexivity
    | lazymatch goal with
      | |- old ?h = new ?h => apply agree; lia
      | |- natural_family_reserve _ = natural_family_reserve _ =>
          apply (f_equal natural_family_reserve); equal_rank_fields
      | |- S _ = S _ => apply f_equal; equal_rank_fields
      | |- ?k * _ = ?k * _ => apply (f_equal (fun n => k * n)); equal_rank_fields
      | |- _ + _ = _ + _ => apply (f_equal2 Nat.add); equal_rank_fields
      | |- sum_sizes (fun A => S (type_rank old A)) _ = sum_sizes _ _ =>
          solve [eapply context_sizes_equal_below; eassumption]
      | |- sum_sizes (fun b => term_rank old (fst b) + term_rank old (snd b)) _ = sum_sizes _ _ =>
          solve [eapply face_sizes_equal_below; eassumption]
      (* Reducing a literal prefix can leave a fold over its variable tail. *)
      | |- fold_right (fun x n => term_rank old x + n) 0 _ = _ =>
          solve [eapply sum_sizes_equal_below; eassumption]
      | |- sum_sizes _ _ = sum_sizes _ _ =>
          solve [eapply sum_sizes_equal_below; eassumption]
      | |- signature_prefix_rank _ _ = signature_prefix_rank _ _ =>
          solve [eapply prefix_sizes_equal_below; eassumption]
      | |- _ =>
          match goal with
          | IH : ?h -> ?a = ?b |- ?a = ?b => solve [apply IH; assumption]
          end
      end]
  end.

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
