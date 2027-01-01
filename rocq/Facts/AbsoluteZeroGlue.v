(* Paste already-checked directed field comparisons as a linear chain. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound GlueTyping Presupposition ResultTypeFormation TermFormation RunSound UnaryArrowTransport.
Import ListNotations.

Definition unary_glue3 g W X l r a b c d ab bc cd :=
  glue (Hom (Some ([W],X)) g [(To,l,r)]) [a;b;c;d] [(0,1,ab);(1,2,bc);(2,3,cd)] 0 3.

Theorem unary_glue3_typed Sigma Gamma g W X l r a b c d ab bc cd :
  definitions_ok Sigma -> (g = 0 \/ g = 1) ->
  derivable Sigma (j_tm Gamma ab (unary_arrow_eq g W X l r a b)) ->
  derivable Sigma (j_tm Gamma bc (unary_arrow_eq g W X l r b c)) ->
  derivable Sigma (j_tm Gamma cd (unary_arrow_eq g W X l r c d)) ->
  derivable Sigma (j_tm Gamma (unary_glue3 g W X l r a b c d ab bc cd)
    (unary_arrow_eq g W X l r a d)).
Proof.
  intros checked gap abt bct cdt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked abt)) as formed_ab.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked cdt)) as formed_cd.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed_ab) as [atyp bt].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed_cd) as [ct dt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atyp)) as Ht.
  unfold unary_glue3.
  apply (glue_typed_from_coherent_template Sigma Gamma (Hom (Some ([W],X)) g [(To,l,r)])
    [a;b;c;d] [(0,1,ab);(1,2,bc);(2,3,cd)] 0 3); try reflexivity.
  - exact Ht.
  - repeat constructor; assumption.
  - constructor; [exists a,b; repeat split; exact abt|].
    constructor; [exists b,c; repeat split; exact bct|].
    constructor; [exists c,d; repeat split; exact cdt|constructor].
  - change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    destruct gap as [-> | ->]; apply (run_sound [] 35 [] _ empty); vm_compute; reflexivity.
  - destruct gap as [-> | ->]; apply (coherent_b_sound 25); vm_compute; reflexivity.
Qed.

Definition unary_glue4 g W X l r a b c d e ab bc cd de :=
  glue (Hom (Some ([W],X)) g [(To,l,r)]) [a;b;c;d;e] [(0,1,ab);(1,2,bc);(2,3,cd);(3,4,de)] 0 4.

Theorem unary_glue4_typed Sigma Gamma g W X l r a b c d e ab bc cd de :
  definitions_ok Sigma -> (g = 0 \/ g = 1) ->
  derivable Sigma (j_tm Gamma ab (unary_arrow_eq g W X l r a b)) ->
  derivable Sigma (j_tm Gamma bc (unary_arrow_eq g W X l r b c)) ->
  derivable Sigma (j_tm Gamma cd (unary_arrow_eq g W X l r c d)) ->
  derivable Sigma (j_tm Gamma de (unary_arrow_eq g W X l r d e)) ->
  derivable Sigma (j_tm Gamma (unary_glue4 g W X l r a b c d e ab bc cd de)
    (unary_arrow_eq g W X l r a e)).
Proof.
  intros checked gap abt bct cdt det.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked abt)) as formed_ab.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked cdt)) as formed_cd.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked det)) as formed_de.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed_ab) as [atyp bt].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed_cd) as [ct dt].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed_de) as [_ et].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked atyp)) as Ht.
  unfold unary_glue4.
  apply (glue_typed_from_coherent_template Sigma Gamma (Hom (Some ([W],X)) g [(To,l,r)])
    [a;b;c;d;e] [(0,1,ab);(1,2,bc);(2,3,cd);(3,4,de)] 0 4); try reflexivity.
  - exact Ht.
  - repeat constructor; assumption.
  - constructor; [exists a,b; repeat split; exact abt|].
    constructor; [exists b,c; repeat split; exact bct|].
    constructor; [exists c,d; repeat split; exact cdt|].
    constructor; [exists d,e; repeat split; exact det|constructor].
  - change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
    destruct gap as [-> | ->]; apply (run_sound [] 35 [] _ empty); vm_compute; reflexivity.
  - destruct gap as [-> | ->]; apply (coherent_b_sound 25); vm_compute; reflexivity.
Qed.
