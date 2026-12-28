(* The tensor cell at an arrow slot and its endpoint types. *)
From CaTTExp.Kernel Require Import Named Scope.
From CaTTExp.Facts Require Import CompositeScope NamedScope ScopeTraversal WhiskScope.
Import ListNotations.

Definition scoped_slot n I :=
  scoped_tm n (I_0 I) /\ scoped_tm n (I_1 I) /\ scoped_tm n (I_i I).

Definition valid_slot I H := base_of H <> None /\ I_at I < length (inputs H).

Local Lemma slot_decomposition I H :
  valid_slot I H ->
  exists left X right Z, I_at I = length left /\ base_of H = Some (left ++ X :: right,Z).
Proof.
  unfold valid_slot, inputs. destruct (base_of H) as [[Xs Z]|] eqn:base;
    [|intros [impossible _]; contradiction].
  intros [_ inside]. destruct (nth_error Xs (I_at I)) as [X|] eqn:found.
  - apply nth_error_split in found as (left & right & same & width).
    exists left, X, right, Z. now split; [symmetry|rewrite same].
  - apply nth_error_None in found. lia.
Qed.

Local Lemma scoped_slot_end n I (b : bool) :
  scoped_slot n I -> scoped_tm n (if b then I_1 I else I_0 I).
Proof. intros [left [right _]]. now destruct b. Qed.

Lemma endpoint_hom_scope n I b H :
  valid_slot I H -> scoped_hom n H -> scoped_slot n I ->
  scoped_hom n (end_hom I b H).
Proof.
  intros slot base scope. destruct (slot_decomposition I H slot) as (left & X & right & Z & located & shape).
  apply (end_hom_scope n I left X right Z H b located shape base). now apply scoped_slot_end.
Qed.

Local Lemma endpoint_term_scope n I b c :
  valid_slot I (hom_of c) -> scoped_cel n c -> scoped_slot n I ->
  scoped_tm n (term (at_end I b c)).
Proof.
  destruct c as [H t]. intros slot [hom typed] scope.
  destruct (slot_decomposition I H slot) as (left & X & right & Z & located & shape).
  apply (at_end_scope n I left X right Z H t b located shape hom typed). now apply scoped_slot_end.
Qed.

Local Lemma valid_slot_upto I i H : valid_slot I H -> valid_slot I (upto i H).
Proof. now destruct H. Qed.

Local Lemma valid_slot_generic I H : valid_slot I H -> valid_slot I (generic 0 H).
Proof.
  unfold valid_slot. destruct H as [[[Xs Z]|] g fs]; [|intros [absent _]; contradiction].
  cbn [base_of generic inputs]. rewrite vs_length. intros [_ bound]; split; [discriminate|exact bound].
Qed.

Local Lemma selected_face_scope n H m b :
  m < dim H -> scoped_hom n H -> scoped_cel n (face b m H).
Proof.
  intros valid typed. destruct (hom_face_scope n H m valid typed) as [src_scope tgt_scope].
  split; [now apply scoped_upto|]. unfold face. now destruct b.
Qed.

Local Lemma selected_face_dimension H m b :
  m <= dim H -> dim (hom_of (face b m H)) = m.
Proof. intros bound. cbn [face hom_of]. rewrite upto_dimension. lia. Qed.

Local Lemma tensor_tail_levels I H :
  valid_slot I H ->
  let G := generic 0 H in let o := shape_size H in
  levels_scope o
    [ty_of G; maps [] (var (I_at I)); maps [] (var (I_at I));
     cell To 0 (maps [] (var (I_at I))) (var (S o)) (var (S (S o)))].
Proof.
  intros [present slot]. cbn zeta.
  assert (inside : I_at I < shape_size H).
  { unfold shape_size, inputs in *. destruct (base_of H) as [[Xs Z]|]; [lia|contradiction]. }
  intros [|[|[|[|i]]]] A found.
  - injection found as <-. rewrite Nat.add_0_r. apply ty_of_scope, generic_hom_scope.
  - injection found as <-. cbn [scoped_ty scoped_all scoped_tm]. split; lia.
  - injection found as <-. cbn [scoped_ty scoped_all scoped_tm]. split; lia.
  - injection found as <-. cbn [scoped_ty scoped_all scoped_tm]. repeat split; lia.
  - destruct i; discriminate.
Qed.

Theorem tensor_fuel_scope fuel :
  (forall n I H p q, 2 * dim H < fuel ->
    valid_slot I H -> scoped_slot n I -> scoped_hom n H -> scoped_tm n p -> scoped_tm n q ->
    scoped_hom n (tens_ fuel I H p q) /\ dim (tens_ fuel I H p q) = S (dim H)) /\
  (forall n I c, S (2 * dim (hom_of c)) < fuel ->
    valid_slot I (hom_of c) -> scoped_slot n I -> scoped_cel n c ->
    scoped_cel n (tens_cel fuel I c) /\ dim (hom_of (tens_cel fuel I c)) = S (dim (hom_of c))).
Proof.
  induction fuel as [|fuel [IH_hom IH_cel]].
  - split; intros; lia.
  - split.
    + intros n I H p q enough valid slot H_scope p_scope q_scope.
      set (P := Cel (set_gap (I_at I) (end_hom I false H)) p).
      set (Q := Cel (set_gap (I_at I) (end_hom I true H)) q).
      assert (P_scope : scoped_cel n P).
      { split; [apply scoped_view_unchanged_gap; now apply endpoint_hom_scope|exact p_scope]. }
      assert (Q_scope : scoped_cel n Q).
      { split; [apply scoped_view_unchanged_gap; now apply endpoint_hom_scope|exact q_scope]. }
      assert (P_dim : dim (hom_of P) = dim H) by (unfold P; apply end_hom_dimension).
      assert (Q_dim : dim (hom_of Q) = dim H) by (unfold Q; apply end_hom_dimension).
      cbn [tens_]. fold P Q. destruct (dim H) as [|d] eqn:shape.
      * split.
        -- apply with_face_scope; [exact (Logic.proj1 P_scope)|exact p_scope|exact q_scope].
        -- now rewrite with_face_dimension, P_dim.
      * set (at_i := fun c => tens_cel fuel I c).
        assert (faces_scope : forall j b, j < dim H ->
          scoped_cel n (at_i (face b j H)) /\ dim (hom_of (at_i (face b j H))) = S j).
        { intros j b below.
          assert (dim_j : dim (hom_of (face b j H)) = j) by (apply selected_face_dimension; lia).
          destruct (IH_cel n I (face b j H)) as [scoped dimension].
          - rewrite dim_j. lia.
          - unfold face. cbn [hom_of]. now apply valid_slot_upto.
          - exact slot.
          - now apply selected_face_scope.
          - split; [exact scoped|now rewrite dim_j in dimension]. }
        set (boundary := fix boundary (l : bool) (j : nat) (c : cel) {struct j} : cel :=
          match j with
          | 0 => c
          | S i => if l then cmp i (boundary false i c) (at_i (face true i H))
                   else pcmp i (at_i (face false i H)) (boundary true i c)
          end).
        assert (boundary_scope : forall j l c, j < dim H ->
          scoped_cel n c -> dim (hom_of c) = dim H ->
          scoped_cel n (boundary l j c) /\ dim (hom_of (boundary l j c)) = dim H).
        { intros j. induction j as [|i IH]; intros l c below c_scope c_dim; [now split|].
          unfold boundary at 1 2. fold boundary. destruct l.
          - destruct (IH false c ltac:(lia) c_scope c_dim) as [rest_scope rest_dim].
            destruct (faces_scope i true ltac:(lia)) as [edge_scope edge_dim].
            split; [apply cmp_scope; try assumption; lia|now rewrite cmp_dimension].
          - destruct (IH true c ltac:(lia) c_scope c_dim) as [rest_scope rest_dim].
            destruct (faces_scope i false ltac:(lia)) as [edge_scope edge_dim].
            split; [apply pcmp_scope; try assumption; lia|].
            unfold pcmp. rewrite rest_dim.
            assert (earlier : (dim H =? S i) = false) by (apply Nat.eqb_neq; lia).
            now rewrite earlier, cmp_fuel_dimension, rest_dim. }
        destruct (faces_scope d false ltac:(lia)) as [left_scope left_dim].
        destruct (faces_scope d true ltac:(lia)) as [right_scope right_dim].
        assert (combine_scope : forall e e',
          scoped_cel n e -> scoped_cel n e' -> dim (hom_of e) = dim H -> dim (hom_of e') = dim H ->
          let s := cmp d (at_i (face false d H)) (boundary true d e) in
          let t := cmp d (boundary false d e') (at_i (face true d H)) in
          scoped_hom n (with_face (hom_of s) To (term s) (term t)) /\
          dim (with_face (hom_of s) To (term s) (term t)) = S (S d)).
        { intros e e' e_scope e'_scope e_dim e'_dim s t.
          destruct (boundary_scope d true e ltac:(lia) e_scope e_dim) as [prefix prefix_dim].
          destruct (boundary_scope d false e' ltac:(lia) e'_scope e'_dim) as [suffix suffix_dim].
          assert (s_scope : scoped_cel n s) by (apply cmp_scope; try assumption; lia).
          assert (t_scope : scoped_cel n t) by (apply cmp_scope; try assumption; lia).
          split.
          - exact (with_face_scope n (hom_of s) To (term s) (term t)
              (Logic.proj1 s_scope) (Logic.proj2 s_scope) (Logic.proj2 t_scope)).
          - unfold s. now rewrite with_face_dimension, cmp_dimension, left_dim. }
        fold at_i boundary. destruct (Nat.even d); cbn zeta.
        -- exact (combine_scope Q P Q_scope P_scope ltac:(lia) ltac:(lia)).
        -- exact (combine_scope P Q P_scope Q_scope ltac:(lia) ltac:(lia)).
    + intros n I [H t] enough valid slot scoped. cbn [hom_of] in enough, valid.
      destruct scoped as [H_scope term_scope].
      set (G := generic 0 H). set (o := shape_size H).
      set (J := Slot (var (I_at I)) (var (S o)) (var (S (S o))) (var (S (S (S o)))) (I_at I)).
      set (whole := fun I c => tens_ fuel I (hom_of c) (term (at_end I false c)) (term (at_end I true c))).
      assert (whole_scope : forall depth I c,
        S (2 * dim (hom_of c)) < S fuel ->
        valid_slot I (hom_of c) -> scoped_slot depth I -> scoped_cel depth c ->
        scoped_hom depth (whole I c) /\ dim (whole I c) = S (dim (hom_of c))).
      { intros depth K c fuel_bound valid_K scope_K scope_c. unfold whole.
        apply IH_hom; try lia; try assumption.
        - exact (Logic.proj1 scope_c).
        - now apply endpoint_term_scope.
        - now apply endpoint_term_scope. }
      destruct (whole_scope n I (Cel H t) enough valid slot (conj H_scope term_scope))
        as [whole_typed whole_dim].
      split; [|exact whole_dim]. split; [exact whole_typed|].
      cbn [tens_cel term hom_of]. fold G o J whole.
      apply gencoh_scope.
      * apply levels_scope_app; [apply generic_ctx_levels|].
        rewrite generic_ctx_length, Nat.add_0_l. now apply tensor_tail_levels.
      * rewrite length_app, generic_ctx_length. cbn [length]. fold o. apply ty_of_scope.
        assert (enough_G : S (2 * dim G) < S fuel).
        { unfold G. now rewrite generic_dimension. }
        assert (valid_G : valid_slot J G) by (apply valid_slot_generic; exact valid).
        assert (J_scope : scoped_slot (o+4) J).
        { unfold scoped_slot. cbn [J I_0 I_1 I_i scoped_tm]. repeat split; lia. }
        assert (generic_scope : scoped_cel (o+4) (Cel G (var o))).
        { split.
          - apply (scoped_hom_weaken_depth o); [lia|apply generic_hom_scope].
          - cbn [term scoped_tm]. lia. }
        exact (Logic.proj1 (whole_scope (o+4) J (Cel G (var o)) enough_G valid_G J_scope generic_scope)).
      * apply scoped_all_app. split; [now apply scoped_shape_arguments|].
        destruct slot as [left [right edge]]. cbn [scoped_all]. tauto.
Qed.

Lemma tens_scope n I H p q :
  valid_slot I H -> scoped_slot n I -> scoped_hom n H -> scoped_tm n p -> scoped_tm n q ->
  scoped_hom n (tens I H p q).
Proof.
  intros located slot typed left right. unfold tens.
  exact (Logic.proj1 (Logic.proj1 (tensor_fuel_scope (3*S (dim H))) n I H p q
    ltac:(lia) located slot typed left right)).
Qed.

Lemma at_arrow_scope n I c :
  valid_slot I (hom_of c) -> scoped_slot n I -> scoped_cel n c ->
  scoped_cel n (at_arrow I c).
Proof.
  intros located slot typed. unfold at_arrow.
  exact (Logic.proj1 (Logic.proj2 (tensor_fuel_scope (3*S (dim (hom_of c)))) n I c
    ltac:(lia) located slot typed)).
Qed.
