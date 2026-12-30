(* A pullback along a map out of a hidden core can use a declared ambient
   family whose lifts do not occur in the pullback signature. *)
From CaTTExp.Checker Require Import Check.
From CaTTExp.Facts Require Import PlaceChecks SourceSubstitution.
From CaTTExp.Kernel Require Import Limits Morphisms Places.

Local Definition ambient_entries := [el Cocart After; carrier].
Local Definition domain := core (var 0).
Local Definition family_base := var (S fib_size).

(* Use a hidden map from the core to the ambient base. This field is
   protected, while the complete fibration declaration is ambient. *)
Local Definition hidden_with_map :=
  [field (maps [domain] family_base) [None]; carrier].
Local Definition hidden_base := var 1.
Local Definition hidden_domain := core hidden_base.
Local Definition ambient_base := var (2 + fib_size).
Local Definition declared_family :=
  wk_fam 2 (Fam Cocart After (map var (seq 0 fib_size))).
Local Definition pulled_value :=
  pulled hidden_domain (var 0) ambient_base declared_family.
Local Definition total_object := val_total pulled_value.
Local Definition projection := val_map pulled_value.

Example ambient_family_is_declared :
  el_of (hidden_with_map ++ ambient_entries) (2 + fib_size) = Some declared_family.
Proof. reflexivity. Qed.

Example ambient_telescope_declares_total_and_projection :
  nth_error (sg_ctx ambient_entries) (fib_size - 1) = Some star /\
  nth_error (sg_ctx ambient_entries) (fib_size - 2) = Some (maps [var 0] (var 1)).
Proof. split; reflexivity. Qed.

Example ambient_family_total_uses_ambient_scope :
  fixed_b 1 [] hidden_with_map (Some hidden_base) (fam_total declared_family) = true.
Proof. vm_compute. reflexivity. Qed.

Local Lemma ambient_pullback_has_slice_origin :
  slice_value_origin hidden_with_map hidden_base hidden_domain total_object projection.
Proof.
  apply slice_origin_pull. right. repeat split.
  all: apply over_last_iff; vm_compute; reflexivity.
Qed.

Example ambient_pullback_total_and_projection_are_not_ambient :
  ~ over_ctx (total entry_size hidden_with_map) total_object /\
  ~ over_ctx (total entry_size hidden_with_map) projection.
Proof.
  split; intro ambient; apply over_last_iff in ambient; vm_compute in ambient; discriminate.
Qed.

Example fixed_total_reads_the_ambient_pullback :
  fixed_b 1 [] hidden_with_map (Some hidden_base) total_object = false /\
  fixed_b 2 [] hidden_with_map (Some hidden_base) total_object = true.
Proof. vm_compute. now split. Qed.

Local Definition prefix :=
  [field (maps [var 0] (wk 1 hidden_domain)) [Some 1]; carrier].
Local Definition comma_with p :=
  comma_ob_sg false 1 (wk 2 total_object) (var 1) (wk 2 hidden_domain) p (var 0).
Local Definition comma := comma_with (wk 2 projection).
Local Definition final_field :=
  field (maps [gen comma 0] (wk 2 ambient_base)) [Some 2].

Example fixed_map_reads_the_ambient_pullback :
  from_b 3 [] hidden_with_map (Some hidden_base) prefix (gen comma 0) = true /\
  from_b 3 [] hidden_with_map (Some hidden_base) prefix
    (gen (comma_with (wk 2 (gen (pull_sg (fam_total declared_family) hidden_domain
      ambient_base (fam_map declared_family) (var 0)) 1))) 0) = false.
Proof. vm_compute. now split. Qed.

Example last_field_over_a_pulled_ambient_family_is_accepted :
  entry_ok LastOnly [] hidden_with_map (Some hidden_base) prefix final_field /\
  entry_b 4 LastOnly [] hidden_with_map (Some hidden_base) prefix final_field = true.
Proof.
  split.
  - unfold final_field. apply ok_field.
    + split; reflexivity.
    + exact I.
    + constructor; [|constructor].
      change (2 <= 2 /\ over_ctx 0 (gen comma 0)).
      split; [lia|]. exists (gen comma 0). apply wk_zero.
    + apply (between_last LastOnly [] hidden_with_map (Some hidden_base) prefix
        [] (gen comma 0) [] (wk 2 ambient_base));
        [reflexivity|constructor| |constructor| |].
      * unfold comma, comma_with. apply from_XN.
        -- exact (carrier_at_prefix [field (maps [var 0] (wk 1 hidden_domain)) [Some 1]] []).
        -- lia.
        -- exact (fixed_total prefix hidden_with_map hidden_base hidden_domain total_object projection
             ambient_pullback_has_slice_origin).
        -- exact (fixed_core prefix hidden_with_map hidden_base).
        -- exact (fixed_map_total prefix hidden_with_map hidden_base hidden_domain total_object projection
             ambient_pullback_has_slice_origin).
      * apply cov_fixed, fixed_over. apply over_last_iff. vm_compute. reflexivity.
      * intros impossible. exfalso. apply impossible. reflexivity.
    + intros impossible. exfalso. apply impossible. reflexivity.
  - vm_compute. reflexivity.
Qed.
