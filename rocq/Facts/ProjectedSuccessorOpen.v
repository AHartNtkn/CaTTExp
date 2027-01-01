(* Open projected successor at a variable path between two fixed points. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping DiagonalComparedFields EqualityPathTransport
  EqualityPointElimination NamedTermSubstitution Presupposition ProjectedSuccessorFields RelativeOnePairSubstitution RenamingInduction RenamingSound RenamingSyntax
  ResultTypeFormation SignatureContextSubstitution SourceSubstitution TermFormation TypedRenaming UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Open.
Context (A C R : ty) (x y e0 r0 e1 r1 : tm).
Local Definition Q := cell Eq 1 A x y.
Local Definition shift i := var (1+i).
Definition projected_successor_open_first := sub_ty (up_sub 1 shift) C.
Definition projected_successor_open_over := sub_ty (up_sub 2 shift) R.

Local Lemma first_shift t :
  (projected_successor_open_first[^ [wk 1 t]]) = wk_ty 1 (C[^ [t]]).
Proof.
  unfold projected_successor_open_first,wk_ty,shift. rewrite ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk 1 (at_ [t] i)) C).
  - apply sub_ty_comp. intros [|i]; [reflexivity|].
    change (sub (at_ [wk 1 t]) (up_sub 1 (fun j => var (1+j)) (1+i)) = wk 1 (at_ [t] (1+i))).
    rewrite up_sub_shift. destruct i; reflexivity.
  - symmetry. apply sub_ty_comp. intros i. now rewrite <- wk_as_sub.
Qed.

Local Lemma over_shift s t :
  (projected_successor_open_over[^ [wk 1 s;wk 1 t]]) = wk_ty 1 (R[^ [s;t]]).
Proof.
  unfold projected_successor_open_over,wk_ty,shift. rewrite ren_ty_as_sub.
  transitivity (sub_ty (fun i => wk 1 (at_ [s;t] i)) R).
  - apply sub_ty_comp. intros [|[|i]]; [reflexivity|reflexivity|].
    change (sub (at_ [wk 1 s;wk 1 t]) (up_sub 2 (fun j => var (1+j)) (2+i)) = wk 1 (at_ [s;t] (2+i))).
    rewrite up_sub_shift. destruct i; reflexivity.
  - symmetry. apply sub_ty_comp. intros i. now rewrite <- wk_as_sub.
Qed.

Theorem projected_successor_open_inputs_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma e0 (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r0 (R[^ [e0;x]])) ->
  derivable Sigma (j_tm Gamma e1 (C[^ [y]])) ->
  derivable Sigma (j_tm Gamma r1 (R[^ [e1;y]])) ->
  derivable Sigma (j_side (s_gap Eq 1 A)) ->
  let A' := wk_ty 1 A in
  let C' := projected_successor_open_first in
  let R' := projected_successor_open_over in
  derivable Sigma (j_ctx (Q :: Gamma)) /\
  derivable Sigma (j_ty (Q :: Gamma) A') /\
  derivable Sigma (j_ty (A' :: Q :: Gamma) C') /\
  derivable Sigma (j_ty (C' :: A' :: Q :: Gamma) R') /\
  derivable Sigma (j_tm (Q :: Gamma) (var 0) (cell Eq 1 A' (wk 1 x) (wk 1 y))) /\
  derivable Sigma (j_tm (Q :: Gamma) (wk 1 x) A') /\
  derivable Sigma (j_tm (Q :: Gamma) (wk 1 y) A') /\
  derivable Sigma (j_tm (Q :: Gamma) (wk 1 e0) (C'[^ [wk 1 x]])) /\
  derivable Sigma (j_tm (Q :: Gamma) (wk 1 r0) (R'[^ [wk 1 e0;wk 1 x]])) /\
  derivable Sigma (j_tm (Q :: Gamma) (wk 1 e1) (C'[^ [wk 1 y]])) /\
  derivable Sigma (j_tm (Q :: Gamma) (wk 1 r1) (R'[^ [wk 1 e1;wk 1 y]])).
Proof.
  intros checked At Ct Rt xt yt e0t r0t e1t r1t gap A' C' R'.
  assert (Qt : derivable Sigma (j_ty Gamma Q)).
  { unfold Q. apply reflexivity_cell_formation; try assumption.
    exact (RenamingInduction.derivable_side_holds _ _ gap). }
  pose proof (reflexivity_context_extend _ _ _ Qt) as frame.
  pose proof (typed_renaming_weaken Sigma Gamma [Q] frame) as weakening.
  assert (weak : forall t T, derivable Sigma (j_tm Gamma t T) ->
    derivable Sigma (j_tm (Q :: Gamma) (wk 1 t) (wk_ty 1 T))).
  { intros t T tt. exact (weaken_typed_term_aligned Sigma Gamma [Q] t T checked frame tt). }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (weak x A xt))) as A'_t.
  pose proof (derivable_renaming_aligned Sigma checked _ Ct Gamma (Q :: Gamma) [A] (Nat.add 1)
    eq_refl weakening) as C'_t.
  pose proof (derivable_renaming_aligned Sigma checked _ Rt Gamma (Q :: Gamma) [C;A] (Nat.add 1)
    eq_refl weakening) as R'_t.
  unfold ren_prefix in C'_t,R'_t.
  cbn [sub_ctx length app] in C'_t,R'_t.
  rewrite !ren_ty_as_sub in C'_t,R'_t.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 1 (Nat.add 1))) in C'_t.
  rewrite <- (sub_ty_ext _ _ _ (up_sub_ren_as_sub 2 (Nat.add 1))) in R'_t.
  assert (A_shift : sub_ty shift A = wk_ty 1 A)
    by (unfold wk_ty,shift; now rewrite ren_ty_as_sub).
  fold shift in C'_t,R'_t.
  rewrite (sub_ty_ext _ _ _ (SignatureContextSubstitution.up_sub_zero _)), A_shift in C'_t,R'_t.
  change (derivable Sigma (j_ty (wk_ty 1 A :: Q :: Gamma) C')) in C'_t.
  change (derivable Sigma (j_ty (C' :: wk_ty 1 A :: Q :: Gamma) R')) in R'_t.
  pose proof (variable_derivable Sigma (Q :: Gamma) 0 Q frame eq_refl) as q_t.
  change (derivable Sigma (j_tm (Q :: Gamma) (var 0) (wk_ty 1 Q))) in q_t.
  unfold Q,wk_ty in q_t. rewrite ren_ty_as_sub in q_t.
  change (derivable Sigma (j_tm (Q :: Gamma) (var 0)
    (cell Eq 1 (sub_ty shift A) (sub shift x) (sub shift y)))) in q_t.
  unfold shift in q_t. rewrite <- !wk_as_sub in q_t.
  fold shift in q_t. rewrite A_shift in q_t.
  split; [exact frame|].
  split; [exact A'_t|].
  split; [exact C'_t|].
  split; [exact R'_t|].
  split; [exact q_t|].
  split; [exact (weak x A xt)|].
  split; [exact (weak y A yt)|].
  unfold C',R'. rewrite !first_shift,!over_shift.
  repeat split; now apply weak.
Qed.
End Open.

Lemma projected_hom_substitute_weakened args H :
  sub_hom (at_ args) (sub_hom (fun i => var (length args + i)) H) = H.
Proof.
  transitivity (sub_hom var H).
  - apply RelativeOnePairSubstitution.sub_hom_comp. intro i.
    exact (SourceSubstitution.subst_args_cancel_wk args (var i)).
  - destruct H as [[[inputs output]|] gap chain].
    all: assert (same : forall chain : list (kind * tm * tm),
      map (fun '(k,u,v) => (k,sub var u,sub var v)) chain = chain).
    all: try (intro fs; induction fs as [|[[k u] v] rest IH]; [reflexivity|];
      cbn [map]; rewrite IH,!sub_tm_identity by (intro i; reflexivity); reflexivity).
    all: unfold sub_hom; cbn [base_of gap_of faces option_map]; rewrite same.
    + rewrite sub_args_identity,sub_tm_identity by (intro i; reflexivity). reflexivity.
    + reflexivity.
Qed.

Section Instantiate.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (base : tm).
Context (A C R : ty) (x y e0 r0 e1 r1 : tm).
Local Definition H := Hom (Some ([W],X)) 1 fs.
Local Definition H' := sub_hom shift H.

Definition projected_successor_open_hom :=
  projected_successor_hom (wk_ty 1 A) (projected_successor_open_first C)
    (projected_successor_open_over R) (wk 1 x) (wk 1 y) (wk 1 e0) (wk 1 r0) (wk 1 e1) (var 0) H'.

Definition projected_successor_open_base :=
  projected_successor_base (wk 1 B) (wk 1 p) (wk_ty 1 A) (projected_successor_open_first C)
    (projected_successor_open_over R) (wk 1 x) (wk 1 y) (wk 1 e0) (wk 1 r0)
    (wk 1 e1) (wk 1 r1) (var 0) H' (wk 1 base).

Local Lemma drop_lift q n (T : ty) :
  sub_ty (up_sub n (at_ [q])) (sub_ty (up_sub n shift) T) = T.
Proof.
  transitivity (sub_ty (up_sub n var) T).
  - apply sub_ty_comp, up_sub_comp. intro i.
    exact (SourceSubstitution.subst_args_cancel_wk [q] (var i)).
  - apply sub_ty_identity, up_sub_identity. intro i; reflexivity.
Qed.

Local Lemma drop_hom q : sub_hom (at_ [q]) H' = H.
Proof. exact (projected_hom_substitute_weakened [q] H). Qed.

Theorem projected_successor_open_at q :
  fs <> [] ->
  sub_hom (at_ [q]) projected_successor_open_hom =
    projected_successor_hom A C R x y e0 r0 e1 q H /\
  sub (at_ [q]) projected_successor_open_base =
    projected_successor_base B p A C R x y e0 r0 e1 r1 q H base.
Proof.
  intros positive.
  assert (drop_A : (wk_ty 1 A)[^ [q]] = A).
  { apply EqualityPointElimination.substitute_at_one_weakening. }
  assert (drop_C : sub_ty (up_sub 1 (at_ [q])) (projected_successor_open_first C) = C).
  { unfold projected_successor_open_first. apply drop_lift. }
  assert (drop_R : sub_ty (up_sub 2 (at_ [q])) (projected_successor_open_over R) = R).
  { unfold projected_successor_open_over. apply drop_lift. }
  split.
  - unfold projected_successor_open_hom. rewrite projected_successor_hom_substitution, drop_A, drop_C, drop_R, drop_hom.
    now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
  - assert (H'_shape : H' =
      Hom (Some ([sub shift W],sub shift X)) 1
        (map (fun '(k,e,f) => (k,sub shift e,sub shift f)) fs)) by reflexivity.
    unfold projected_successor_open_base. rewrite H'_shape.
    rewrite projected_successor_base_substitution.
    + rewrite <- H'_shape, drop_A, drop_C, drop_R, drop_hom.
      now rewrite !(SourceSubstitution.subst_args_cancel_wk [q]).
    + intro empty. apply positive. now apply map_eq_nil in empty.
Qed.
Local Lemma open_over_shape v :
  faces H <> [] ->
  sub_ty (up_sub 1 (at_ [y])) R =
    diagonal_compared_over (wk 1 B) (wk 1 p) (sub_hom shift H) (wk 1 base) (var 0) ->
  ((projected_successor_open_over R)[^ [v;wk 1 y]]) =
    diagonal_compared_over (wk 1 B) (wk 1 p) H' (wk 1 base) v.
Proof.
  intros positive family.
  set (rho := fun i => match i with 0 => v | S j => var (1+j) end).
  unfold projected_successor_open_over.
  transitivity (sub_ty rho (sub_ty (up_sub 1 (at_ [y])) R)).
  - transitivity (sub_ty (fun i => sub rho (up_sub 1 (at_ [y]) i)) R).
    + apply sub_ty_comp. intros [|[|i]]; [reflexivity| |].
      * change (wk 1 y = sub rho (wk 1 y)).
        rewrite wk_as_sub. symmetry. apply sub_tm_comp. intro i. reflexivity.
      * change (sub (at_ [v;wk 1 y]) (up_sub 2 shift (2+i)) =
          sub rho (up_sub 1 (at_ [y]) (1+(1+i)))).
        rewrite !up_sub_shift. destruct i; reflexivity.
    + symmetry. apply sub_ty_comp. reflexivity.
  - rewrite family, diagonal_compared_over_substitution.
    + assert (ambient : forall t, sub rho (wk 1 t) = wk 1 t).
      { intro t. rewrite wk_as_sub. apply sub_tm_comp. intro i. reflexivity. }
      rewrite !ambient.
      assert (H_shift : sub_hom rho (sub_hom shift H) = H').
      { unfold H'. apply RelativeOnePairSubstitution.sub_hom_comp. intro i. reflexivity. }
      now rewrite H_shift.
    + discriminate.
    + cbn. intro empty. apply positive. now apply map_eq_nil in empty.
Qed.
Theorem projected_successor_open_fields_typed Sigma Gamma :
  definitions_ok Sigma ->
  faces H <> [] ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_ty (C :: A :: Gamma) R) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma e0 (C[^ [x]])) ->
  derivable Sigma (j_tm Gamma r0 (R[^ [e0;x]])) ->
  derivable Sigma (j_tm Gamma e1 (C[^ [y]])) ->
  derivable Sigma (j_tm Gamma r1 (R[^ [e1;y]])) ->
  derivable Sigma (j_tm Gamma base (ty_of (unary_post_result_hom B p H))) ->
  C[^ [y]] = ty_of H ->
  sub_ty (up_sub 1 (at_ [y])) R =
    diagonal_compared_over (wk 1 B) (wk 1 p) H' (wk 1 base) (var 0) ->
  (exists S a b, A = cell Eq 1 S a b) ->
  (exists S a b, C[^ [x]] = cell Eq 1 S a b) ->
  C <> star ->
  R <> star ->
  let Q := cell Eq 1 A x y in
  derivable Sigma (j_ty (Q :: Gamma) (ty_of projected_successor_open_hom)) /\
  derivable Sigma (j_tm (Q :: Gamma) projected_successor_open_base
    (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) projected_successor_open_hom))).
Proof.
  intros checked positive all At Ct Rt xt yt e0t r0t e1t r1t bt C_y R_y (S & a & b & A_shape)
    (L & u & v & C_x) C_guard R_guard Q.
  assert (gap_A : derivable Sigma (j_side (s_gap Eq 1 A))).
  { rewrite A_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  destruct (projected_successor_open_inputs_typed A C R x y e0 r0 e1 r1 Sigma Gamma
    checked At Ct Rt xt yt e0t r0t e1t r1t gap_A)
    as (frame & A' & C' & R' & qt & xt' & yt' & e0t' & r0t' & e1t' & r1t').
  fold Q in frame,A',C',R',qt,xt',yt',e0t',r0t',e1t',r1t'.
  assert (C_y' : ((projected_successor_open_first C)[^ [wk 1 y]]) = ty_of H').
  { rewrite first_shift, C_y. unfold wk_ty,H',shift. now rewrite ren_ty_as_sub, <- ty_of_substitution. }
  assert (bt' : derivable Sigma (j_tm (Q :: Gamma) (wk 1 base)
    (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) H')))).
  { pose proof (weaken_typed_term_aligned Sigma Gamma [Q] _ _ checked frame bt) as weakened.
    unfold wk_ty in weakened. rewrite ren_ty_as_sub, <- ty_of_substitution in weakened.
    rewrite unary_post_result_hom_substitution in weakened by (discriminate || exact positive).
    fold shift H' in weakened. now rewrite <- !wk_as_sub in weakened. }
  assert (snoc : exists prefix l r, H' = with_face (Hom (Some ([wk 1 W],wk 1 X)) 1 prefix) Eq l r).
  { unfold H in positive. unfold H',H. destruct fs as [|[[k l] r] prefix] using rev_ind; [exfalso; apply positive; reflexivity|].
    apply Forall_app in all as [_ tail]. inversion tail as [|? ? same _]. cbn in same. subst k.
    change (exists prefix' l' r', sub_hom shift (with_face (Hom (Some ([W],X)) 1 prefix) Eq l r) =
      with_face (Hom (Some ([wk 1 W],wk 1 X)) 1 prefix') Eq l' r').
    rewrite subst_hom_with_face. unfold shift. rewrite !wk_as_sub.
    eexists _, _, _. reflexivity. }
  assert (gap_H : derivable Sigma (j_side (s_gap Eq (gap_of H') (ty_of H')))).
  { destruct snoc as (prefix & l & r & ->). rewrite ReflexivityTemplate.reflexivity_type_add_face.
    eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (post_shape : forall h k, eqT (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) H')) h k =
    cell Eq (unary_post_gap H') (ty_of (unary_post_result_hom (wk 1 B) (wk 1 p) H')) h k).
  { intros h k. destruct snoc as (prefix & l & r & same).
    rewrite same, unary_post_result_type_snoc in bt' |- *.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _
        (Logic.proj2 (term_presupposition _ _ _ _ checked bt'))). }
  assert (C_x' : ((projected_successor_open_first C)[^ [wk 1 x]]) = cell Eq 1 (wk_ty 1 L) (wk 1 u) (wk 1 v)).
  { rewrite first_shift, C_x. unfold wk_ty. rewrite !ren_ty_as_sub. now rewrite !wk_as_sub. }
  assert (A_shape' : wk_ty 1 A = cell Eq 1 (wk_ty 1 S) (wk 1 a) (wk 1 b)).
  { rewrite A_shape. unfold wk_ty. rewrite !ren_ty_as_sub. now rewrite !wk_as_sub. }
  unfold projected_successor_open_hom,projected_successor_open_base.
  eapply (projected_successor_fields_typed (wk 1 B) (wk 1 p) _ _ _ _ _ _ _ _ _ _ H' (wk 1 base)
    Sigma (Q :: Gamma) checked A' C' R' xt' yt' qt e0t' r0t' e1t' r1t' C_y'
    (fun t => open_over_shape t positive R_y) gap_H post_shape).
  - rewrite A_shape'. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - rewrite C_x'. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity].
  - intros. rewrite C_x'. rewrite C_x' in e0t'.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked e0t'))).
  - unfold projected_successor_open_first. destruct C; [contradiction|discriminate|discriminate].
  - unfold projected_successor_open_over. destruct R; [contradiction|discriminate|discriminate].
Qed.
End Instantiate.

Lemma projected_over_family_at B p H base y :
  base_of H <> None ->
  faces H <> [] ->
  sub_ty (up_sub 1 (at_ [y]))
    (diagonal_compared_over (wk 2 B) (wk 2 p) (sub_hom shift H) (wk 1 base) (var 0)) =
  diagonal_compared_over (wk 1 B) (wk 1 p)
    (sub_hom shift (sub_hom (at_ [y]) H)) (wk 1 (sub (at_ [y]) base)) (var 0).
Proof.
  intros based positive. rewrite diagonal_compared_over_substitution.
  - assert (ambient : forall t, sub (up_sub 1 (at_ [y])) (wk 2 t) = wk 1 t).
    { intro t. change (sub (up_sub 1 (at_ [y])) (wk (1+1) t) = wk 1 t).
      rewrite <- wk_add, sub_wk_ambient. now rewrite (SourceSubstitution.subst_args_cancel_wk [y]). }
    rewrite !ambient, sub_wk_ambient.
    assert (hom_shift :
      sub_hom (up_sub 1 (at_ [y])) (sub_hom shift H) = sub_hom shift (sub_hom (at_ [y]) H)).
    { transitivity (sub_hom (fun i => wk 1 (sub (at_ [y]) (var i))) H).
      - apply RelativeOnePairSubstitution.sub_hom_comp. intros i.
        change (up_sub 1 (at_ [y]) (1+i) = wk 1 (sub (at_ [y]) (var i))). now rewrite up_sub_shift.
      - symmetry. apply RelativeOnePairSubstitution.sub_hom_comp. intro i. unfold shift. now rewrite <- wk_as_sub. }
    now rewrite hom_shift.
  - destruct H as [[domain|] g fs]; [discriminate|contradiction].
  - destruct H as [domain g [|face fs]]; [contradiction|discriminate].
Qed.
