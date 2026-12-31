(* Maps from the binary tensor detect equations between multimaps into a product. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BinaryPostcompositionComparisons BinaryPostcompositionTyping
  CommaObjectFormation ProductPairingBeta ProductPairingUnit ProductProjectionTyping
  TensorFormation TensorUnit UnaryMapEquations.
Import ListNotations.

Definition binary_product_postprojection (first : bool) A B p :=
  binary_comp A B (times A B) (if first then A else B) p (product_leg first A B).

Local Definition tensor_postprojection_beta (first : bool) A B p :=
  let T := tensor A B in let Q := times A B in let X := if first then A else B in
  let n := tensor_m A B in let h := tensor_lift_map A B Q p in let π := product_leg first A B in
  let l := binary_product_postprojection first A B (binary_comp A B T Q n h) in
  let r := binary_comp A B T X n (product_leg_map first A B T h) in
  binary_chain true A B X r l (binary_product_postprojection first A B p)
    (binary_assoc A B T Q X n h π)
    (binary_post_equation A B Q X (binary_comp A B T Q n h) p (tensor_beta_witness A B Q p) π).

Local Lemma tensor_postprojection_beta_typed Σ Γ (first : bool) A B p :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [A; B] (times A B))) ->
  let T := tensor A B in let X := if first then A else B in let h := tensor_lift_map A B (times A B) p in
  derivable Σ (j_tm Γ (tensor_postprojection_beta first A B p)
    (eqT (maps [A; B] X) (binary_comp A B T X (tensor_m A B) (product_leg_map first A B T h))
      (binary_product_postprojection first A B p))).
Proof.
  intros checked A_typed B_typed p_typed T X h.
  set (Q := times A B). set (n := tensor_m A B). set (π := product_leg first A B).
  assert (X_typed : derivable Σ (j_tm Γ X star)) by (unfold X; now destruct first).
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as n_typed.
  pose proof (tensor_lift_typed Σ Γ A B Q p checked A_typed B_typed Q_typed p_typed) as h_typed.
  pose proof (product_leg_typed Σ Γ first A B checked A_typed B_typed) as π_typed.
  pose proof (thenm_typed Σ Γ T Q X h π T_typed Q_typed X_typed h_typed π_typed) as hπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q n h checked A_typed B_typed
    T_typed Q_typed n_typed h_typed) as nh_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T X n _ checked A_typed B_typed
    T_typed X_typed n_typed hπ_typed) as lhs_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X _ π checked A_typed B_typed
    Q_typed X_typed nh_typed π_typed) as mid_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X p π checked A_typed B_typed
    Q_typed X_typed p_typed π_typed) as rhs_typed.
  pose proof (binary_assoc_typed Σ Γ A B T Q X n h π checked A_typed B_typed
    T_typed Q_typed X_typed n_typed h_typed π_typed) as assoc.
  pose proof (tensor_lift_beta_typed Σ Γ A B Q p checked A_typed B_typed Q_typed p_typed) as beta.
  pose proof (binary_post_equation_typed Σ Γ A B Q X _ p _ π checked A_typed B_typed
    Q_typed X_typed nh_typed p_typed beta π_typed) as projected_beta.
  exact (binary_chain_typed Σ Γ true A B X _ _ _ _ _ checked A_typed B_typed X_typed
    lhs_typed mid_typed rhs_typed assoc projected_beta).
Qed.

Local Definition tensor_product_leg_comparison (first : bool) A B p q e :=
  let T := tensor A B in let Q := times A B in let X := if first then A else B in
  let h := tensor_lift_map A B Q p in let k := tensor_lift_map A B Q q in
  let hπ := product_leg_map first A B T h in let kπ := product_leg_map first A B T k in
  let qπ := binary_product_postprojection first A B q in
  let hβ := tensor_postprojection_beta first A B p in let kβ := tensor_postprojection_beta first A B q in
  let aligned := binary_chain false A B X (binary_comp A B T X (tensor_m A B) hπ)
    (binary_product_postprojection first A B p) qπ hβ e in
  unary_map_span T X (tensor_lift_map A B X qπ) hπ kπ
    (tensor_unit_witness A B X qπ hπ aligned) (tensor_unit_witness A B X qπ kπ kβ).

Local Lemma tensor_product_leg_comparison_typed Σ Γ (first : bool) A B p q e :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [A; B] (times A B))) ->
  derivable Σ (j_tm Γ q (maps [A; B] (times A B))) ->
  let T := tensor A B in let Q := times A B in let X := if first then A else B in
  let h := tensor_lift_map A B Q p in let k := tensor_lift_map A B Q q in
  derivable Σ (j_tm Γ e (eqT (maps [A; B] X)
    (binary_product_postprojection first A B p) (binary_product_postprojection first A B q))) ->
  derivable Σ (j_tm Γ (tensor_product_leg_comparison first A B p q e)
    (eqT (maps [T] X) (product_leg_map first A B T h) (product_leg_map first A B T k))).
Proof.
  intros checked A_typed B_typed p_typed q_typed T Q X h k e_typed.
  assert (X_typed : derivable Σ (j_tm Γ X star)) by (unfold X; now destruct first).
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as n_typed.
  pose proof (tensor_lift_typed Σ Γ A B Q p checked A_typed B_typed Q_typed p_typed) as h_typed.
  pose proof (tensor_lift_typed Σ Γ A B Q q checked A_typed B_typed Q_typed q_typed) as k_typed.
  pose proof (product_leg_typed Σ Γ first A B checked A_typed B_typed) as π_typed.
  pose proof (thenm_typed Σ Γ T Q X h _ T_typed Q_typed X_typed h_typed π_typed) as hπ_typed.
  pose proof (thenm_typed Σ Γ T Q X k _ T_typed Q_typed X_typed k_typed π_typed) as kπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T X _ _ checked A_typed B_typed
    T_typed X_typed n_typed hπ_typed) as nhπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X p _ checked A_typed B_typed
    Q_typed X_typed p_typed π_typed) as pπ_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B Q X q _ checked A_typed B_typed
    Q_typed X_typed q_typed π_typed) as qπ_typed.
  pose (hπ := product_leg_map first A B T h).
  pose (kπ := product_leg_map first A B T k).
  pose (qπ := binary_product_postprojection first A B q).
  pose (hβ := tensor_postprojection_beta first A B p).
  pose (kβ := tensor_postprojection_beta first A B q).
  pose (nhπ := binary_comp A B T X (tensor_m A B) hπ).
  pose (pπ := binary_product_postprojection first A B p).
  pose (aligned_path := binary_chain false A B X nhπ pπ qπ hβ e).
  pose proof (tensor_postprojection_beta_typed Σ Γ first A B p checked A_typed B_typed p_typed) as h_beta.
  pose proof (tensor_postprojection_beta_typed Σ Γ first A B q checked A_typed B_typed q_typed) as k_beta.
  pose proof (binary_chain_typed Σ Γ false A B X nhπ pπ qπ hβ e checked A_typed B_typed X_typed
    nhπ_typed pπ_typed qπ_typed h_beta e_typed) as aligned.
  pose proof (tensor_lift_unit_typed Σ Γ A B X qπ hπ aligned_path
    checked A_typed B_typed X_typed qπ_typed hπ_typed aligned) as left.
  pose proof (tensor_lift_unit_typed Σ Γ A B X qπ kπ kβ
    checked A_typed B_typed X_typed qπ_typed kπ_typed k_beta) as right.
  pose proof (tensor_lift_typed Σ Γ A B X qπ checked A_typed B_typed X_typed qπ_typed) as center_typed.
  unfold tensor_product_leg_comparison.
  exact (unary_map_span_typed Σ Γ T X (tensor_lift_map A B X qπ) hπ kπ
    (tensor_unit_witness A B X qπ hπ aligned_path) (tensor_unit_witness A B X qπ kπ kβ)
    checked T_typed X_typed center_typed hπ_typed kπ_typed left right).
Qed.

Definition binary_product_comparison A B p q e1 e2 :=
  let T := tensor A B in let Q := times A B in let n := tensor_m A B in
  let h := tensor_lift_map A B Q p in let k := tensor_lift_map A B Q q in
  let u := unary_product_comparison A B T h k
    (tensor_product_leg_comparison true A B p q e1) (tensor_product_leg_comparison false A B p q e2) in
  let nh := binary_comp A B T Q n h in let nk := binary_comp A B T Q n k in
  let eq := binary_whisk_equation A B T Q n h k u in
  binary_chain true A B Q p nh q (tensor_beta_witness A B Q p)
    (binary_chain false A B Q nh nk q eq (tensor_beta_witness A B Q q)).

Theorem binary_product_comparison_typed Σ Γ A B p q e1 e2 :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ p (maps [A; B] (times A B))) ->
  derivable Σ (j_tm Γ q (maps [A; B] (times A B))) ->
  derivable Σ (j_tm Γ e1 (eqT (maps [A; B] A)
    (binary_product_postprojection true A B p) (binary_product_postprojection true A B q))) ->
  derivable Σ (j_tm Γ e2 (eqT (maps [A; B] B)
    (binary_product_postprojection false A B p) (binary_product_postprojection false A B q))) ->
  derivable Σ (j_tm Γ (binary_product_comparison A B p q e1 e2) (eqT (maps [A; B] (times A B)) p q)).
Proof.
  intros checked A_typed B_typed p_typed q_typed e1_typed e2_typed.
  set (T := tensor A B). set (Q := times A B). set (n := tensor_m A B).
  set (h := tensor_lift_map A B Q p). set (k := tensor_lift_map A B Q q).
  pose proof (tensor_typed Σ Γ A B checked A_typed B_typed) as T_typed.
  pose proof (times_typed Σ Γ A B checked A_typed B_typed) as Q_typed.
  pose proof (tensor_generator_typed Σ Γ A B checked A_typed B_typed) as n_typed.
  pose proof (tensor_lift_typed Σ Γ A B Q p checked A_typed B_typed Q_typed p_typed) as h_typed.
  pose proof (tensor_lift_typed Σ Γ A B Q q checked A_typed B_typed Q_typed q_typed) as k_typed.
  pose proof (tensor_product_leg_comparison_typed Σ Γ true A B p q e1 checked A_typed B_typed
    p_typed q_typed e1_typed) as left.
  pose proof (tensor_product_leg_comparison_typed Σ Γ false A B p q e2 checked A_typed B_typed
    p_typed q_typed e2_typed) as right.
  pose (left_leg := tensor_product_leg_comparison true A B p q e1).
  pose (right_leg := tensor_product_leg_comparison false A B p q e2).
  pose (comparison_map := unary_product_comparison A B T h k left_leg right_leg).
  pose (nh := binary_comp A B T Q n h).
  pose (nk := binary_comp A B T Q n k).
  pose (whisked_path := binary_whisk_equation A B T Q n h k comparison_map).
  pose (pβ := tensor_beta_witness A B Q p).
  pose (qβ := tensor_beta_witness A B Q q).
  pose proof (unary_product_comparison_typed Σ Γ A B T h k left_leg right_leg checked A_typed B_typed T_typed
    h_typed k_typed left right) as comparison.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q n h checked A_typed B_typed
    T_typed Q_typed n_typed h_typed) as nh_typed.
  pose proof (binary_postcomposition_typed Σ Γ A B T Q n k checked A_typed B_typed
    T_typed Q_typed n_typed k_typed) as nk_typed.
  pose proof (binary_whisk_equation_typed Σ Γ A B T Q n h k comparison_map checked A_typed B_typed
    T_typed Q_typed n_typed h_typed k_typed comparison) as whisked.
  pose proof (tensor_lift_beta_typed Σ Γ A B Q p checked A_typed B_typed Q_typed p_typed) as h_beta.
  pose proof (tensor_lift_beta_typed Σ Γ A B Q q checked A_typed B_typed Q_typed q_typed) as k_beta.
  pose proof (binary_chain_typed Σ Γ false A B Q nh nk q whisked_path qβ checked A_typed B_typed Q_typed
    nh_typed nk_typed q_typed whisked k_beta) as right_beta.
  unfold binary_product_comparison.
  exact (binary_chain_typed Σ Γ true A B Q p nh q pβ (binary_chain false A B Q nh nk q whisked_path qβ)
    checked A_typed B_typed Q_typed p_typed nh_typed q_typed h_beta right_beta).
Qed.
