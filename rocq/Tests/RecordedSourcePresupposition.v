(* A source recorded over the ambient context is displayed there. *)
From CaTTExp.Kernel Require Import Displays Judgments Syntax.
From CaTTExp.Facts Require Import Presupposition TypedRenaming.
Import ListNotations.

Local Definition ambient := [star].
Local Definition entry_type := maps [var 1] (var 0).
Local Definition example_signature := Sg First [field entry_type [None]; carrier].

Local Lemma object_context_formed n : derivable [] (j_ctx (repeat star n)).
Proof.
  induction n as [|n formed].
  - eapply derive; [apply r_empty|constructor].
  - cbn [repeat]. eapply derive; [apply r_ext|constructor; [|constructor]].
    eapply derive; [apply r_star|now constructor].
Qed.

Local Lemma example_signature_checked :
  display_derivable [] (show_sg ambient example_signature false).
Proof.
  split.
  - apply ordinary_signature. constructor.
    + constructor; [constructor; [constructor|now constructor]|].
      apply ok_field.
      * exact I.
      * exact I.
      * constructor; [now exists (var 0)|constructor].
      * apply between_first.
        -- reflexivity.
        -- constructor; [apply cov_fixed, fixed_over; now exists (var 0)|constructor].
        -- exact (carrier_at_prefix [] []).
      * contradiction.
    + now repeat constructor.
    + split; reflexivity.
  - constructor; [|constructor].
    pose proof (object_context_formed 2) as ambient_formed.
    change (derivable [] (j_ctx (entry_type :: [star; star]))).
    eapply derive; [apply r_ext|]. constructor; [|constructor].
    apply (derive [] _ [j_ctx [star; star]; j_tm [star; star] (var 0) star;
      j_tm [star; star] (var 1) star]); [apply r_maps|].
    constructor; [exact ambient_formed|].
    constructor; [exact (variable_derivable [] [star; star] 0 star ambient_formed eq_refl)|].
    constructor; [exact (variable_derivable [] [star; star] 1 star ambient_formed eq_refl)|constructor].
Qed.

Example typed_generator_visits_its_recorded_source_prefix :
  derivable [] (j_tm ambient (gen example_signature 0) star) /\
  displayed_part [] (show_tm ambient (gen example_signature 0)) (show_tm ambient (var 0)) /\
  derivable [] (j_tm ambient (var 0) star).
Proof.
  destruct example_signature_checked as [shape premises].
  assert (generator : derivable [] (j_tm ambient (gen example_signature 0) star)).
  {
    eapply derive with (ps := j_side (s_signature example_signature) :: sg_ok ambient example_signature).
    - apply r_tm. reflexivity.
    - constructor; [eapply derive; [apply r_side; exact shape|constructor]|exact premises].
  }
  assert (occurs : displayed_part [] (show_tm ambient (gen example_signature 0)) (show_tm ambient (var 0))).
  {
    apply displayed_below with (y := show_sg ambient example_signature false); [now left|].
    apply displayed_below with (y := show_tm ambient (var 0)); [|constructor].
    cbn [display_children]. apply in_or_app. right.
    cbn [signature_displays]. apply in_or_app. right.
    apply in_or_app. left. now left.
  }
  split; [exact generator|]. split; [exact occurs|].
  apply (variable_derivable [] ambient 0 star).
  - exact (Presupposition.context_suffix [] [entry_type;star] ambient (Forall_inv premises)).
  - reflexivity.
Qed.
