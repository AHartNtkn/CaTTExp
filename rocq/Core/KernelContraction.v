(* The results about contraction, for the coherence rule of the kernel's one table, with
   planar patterns in it and with definitions. The rule accepts what some order of steps
   contracts and nothing else, no order can be wrong, and κ is always typed. *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.ContractDeep Core.Definitions Core.ContractSteps Core.ContractOrder Core.Eliminate Core.ContractChosen Core.ContractComplete Core.ContractTyped Core.ContractPremise Core.ContractTable Core.Kernel.
Section Contraction.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation K := (head N).
Context (defs : @definitions K) (apart : separate (kernel eq_name eq_sound) defs).
Local Notation T := (with_definitions (kernel eq_name eq_sound) defs).
Local Notation cell := (@Kernel.rule N).
Local Notation rows := (term_rows K T (cell plain_name)).
Lemma plain_rows ix : rows ix = coh_rows_with cell (same_name K T) (in_patterns (N := N)) (accept eq_name) plain_name ix.
Proof. cbn [term_rows with_definitions]. destruct (rule_has_row eq_name eq_sound plain_name) as [iy [r found]]. now rewrite (proj1 apart _ _ _ found). Qed.
Lemma kernel_reads : plain_reads cell T.
Proof. exact (with_reads cell T _ _ plain_rows). Qed.
Local Lemma name_refl k : same_name K T k k = true. Proof. exact (same_head_refl eq_name eq_refl_ k). Qed.
Local Lemma globular c ix r : coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Proof. exact (defined_globular eq_name eq_sound defs apart c ix r). Qed.

Context (D : Ctx K) (wD : ok_ctx K T D).
(* What the rule accepts is what some order of steps contracts Δ to, *)
Theorem kernel_accepts_only A G0 A0 keep r : rows (index D A G0 A0 keep) = Some r ->
  exists k hk xs, eliminates cell D k hk /\ no_cell D k /\ contracts_to cell T D (in_patterns (N := N)) (accept eq_name) k xs A G0 A0 /\ r = coherence_row D k xs A G0.
Proof. rewrite plain_rows. intros found. destruct (accepts_only_contractions cell T D wD _ _ _ _ _ _ _ found) as (k & hk & xs & h1 & h2 & h3 & _ & h4). now exists k, hk, xs. Qed.
(* and it is all of it, if Γ₀ is a pasting context. *)
Theorem kernel_accepts_iff A G0 A0 (r : row K) : pure_ctx G0 = true -> is_pasting G0 = true ->
  ((exists keep, rows (index D A G0 A0 keep) = Some r) <->
   (exists k hk xs, eliminates cell D k hk /\ no_cell D k /\
      contracts_to cell T D (in_patterns (N := N)) (accept eq_name) k xs A G0 A0 /\ r = coherence_row D k xs A G0)).
Proof.
  intros pu ps. rewrite <- (accepts_iff cell T kernel_reads name_refl D wD _ _ A G0 A0 r pu ps).
  split; intros [keep h]; exists keep; [now rewrite <- plain_rows|now rewrite plain_rows].
Qed.
(* With multimaps in Γ₀ too: what an elimination leaves can be listed so that the rule
   accepts it, as soon as the planar condition holds of it in that order. *)
Theorem kernel_accepts_in_order k hk : eliminates cell D k hk -> no_cell D k -> exists xs, lists_left D k xs /\
  forall A, let G0 := left_ctx D k xs in let A0 := subst_ty A (renamed D k xs) in contracts_to cell T D (in_patterns (N := N)) (accept eq_name) k xs A G0 A0 ->
    exists keep, rows (index D A G0 A0 keep) = Some (coherence_row D k xs A G0).
Proof.
  intros ek none. destruct (accepts_in_some_order cell T kernel_reads name_refl D wD (in_patterns (N := N)) (accept eq_name) k hk ek none) as (xs & lx & h). exists xs. split; [exact lx|].
  intros A G0 A0 c. destruct (h A c) as [keep e]. exists keep. now rewrite plain_rows.
Qed.
(* Δ and A determine the index and the row. *)
Theorem kernel_one_index A G1 A1 keep1 r1 G2 A2 keep2 r2 : rows (index D A G1 A1 keep1) = Some r1 -> rows (index D A G2 A2 keep2) = Some r2 -> index D A G1 A1 keep1 = index D A G2 A2 keep2 /\ r1 = r2.
Proof. rewrite !plain_rows. exact (contraction_unique cell T _ _ D A G1 A1 keep1 r1 G2 A2 keep2 r2). Qed.
(* The premise on κ says that Γ₀ is a context. *)
(* Contraction is typed for contexts whose cells are in the last gap (notes/open-issues.md, S127). *)
Theorem kernel_premise_iff A G0 A0 keep r : last_ctx D = true -> rows (index D A G0 A0 keep) = Some r -> (inhabited (ok_all K T (premises r)) <-> inhabited (ok_ctx K T G0)).
Proof. intros lD. rewrite plain_rows. exact (premise_iff cell T globular name_refl D wD lD _ _ A G0 A0 keep r). Qed.
Theorem kernel_kappa_typed chosen G k l : last_ctx D = true -> contraction cell chosen D = Some (G, k, l) -> ok_sub K T G k D.
Proof. intros lD. exact (kappa_typed cell T globular name_refl D wD lD chosen G k l). Qed.
(* The same for the cells that an index of the second form marks: *)
Section Chosen.
Context (chosen : nat -> bool).
Theorem kernel_chosen_iff : (exists G k l, contraction cell chosen D = Some (G, k, l)) <->
  exists k hk, eliminates cell D k hk /\ (forall c, In c hk -> chosen c = true) /\ keeps D chosen k /\ done D chosen k.
Proof. exact (chosen_contracts_iff cell T kernel_reads D wD chosen). Qed.
Theorem kernel_runs_agree s hs k hk : run cell D chosen s hs -> done D chosen s -> run cell D chosen k hk -> done D chosen k -> s = k.
Proof. exact (runs_agree cell T kernel_reads D wD chosen s hs k hk). Qed.
End Chosen.
End Contraction.
Print Assumptions kernel_accepts_only.
Print Assumptions kernel_accepts_iff.
Print Assumptions kernel_accepts_in_order.
Print Assumptions kernel_one_index.
Print Assumptions kernel_premise_iff.
Print Assumptions kernel_kappa_typed.
Print Assumptions kernel_chosen_iff.
Print Assumptions kernel_runs_agree.
