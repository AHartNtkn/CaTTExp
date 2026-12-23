(* The kernel's one table.

   A former is a family of heads: a type of names with a decidable equality, and
   rows stated over any type K of heads with injections of the names they use.
   This file takes the sum of the formers that have joined: one type of heads, one
   table, one coherence rule over all of it. Substitution, the typing of types and
   uniqueness of types hold for every table (Core/Typing.v, Core/Subst.v), so they
   hold for the kernel with nothing to prove per former: [kernel_subst],
   [kernel_type], [kernel_unique].

   In the table: the coherence rule with (eqv), Structures.v, and definitions. Not
   yet: the planar condition of the coherence rule and the multimap heads
   (PlanarRule.v, PlanarTree.v), (img) and (cells) (ImgCells.v), (tensor), (nat) by
   contraction (StructuresContraction.v). The limits of BrepPhi.v and Cones.v are an
   older form and will not join (notes/port-scope.md N20 to N25).

   What a former must provide:
   1. [names], [names_eqb], and proofs that it is reflexive and that equal names
      are equal;
   2. rows : (names -> K) -> (coh_name -> K) -> names -> Data K -> option (row K),
      for every K, with one more injection for each other former whose heads it
      writes. It may build terms with the injections. It may test for a head of K
      only with [same_name], or through a function [view : K -> option names]
      that it is given;
   3. for definitions: [family_natural] below, that unfolding definitions
      carries a row to the row of the unfolded index.
   Descent, (effective) of Core/Desc.v, is in the table. Its arity mentions the structure Q of
   Core/FibData.v, which Core/Structures.v refuses so far, so no term with a head [descent]
   is typed in this table yet ([descent_waits_for_Q] in Core/DescExamples.v, which also has
   the rows with stand-ins for Q).
   To add one: a constructor of [head], a line of [same_head] and of
   [kernel_rows], and a premise of [kernel_natural]. No former so far declares a
   type ([type_rows] is empty). One that does brings a second function, for its
   types, and [kernel] gets it as [type_rows]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.ContractTable Core.Structures Core.CarrierData Core.StructuresGrpd Core.Telescope Core.FibData Core.Desc.
Import ListNotations.

Inductive head {N : Type} := rule (c : coh_name) | structure (b : st_name) | descent (d : desc_name) | defined (n : N).
Arguments head : clear implicits.

Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Definition same_head (a b : head N) : bool := match a, b with
  | rule c, rule d => coh_name_eqb c d
  | structure c, structure d => st_eqb c d
  | descent c, descent d => desc_eqb c d
  | defined n, defined l => eq_name n l
  | _, _ => false end.
Lemma same_head_sound a b : same_head a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, st_eqb_sound, desc_eqb_sound. Qed.
Lemma same_head_refl a : same_head a a = true.
Proof. destruct a as [c|b|d|n]; cbn; [now destruct c as [|[]|[]]| | |apply eq_refl_]; [destruct b; unfold st_eqb; now rewrite ?eqb_reflx, !Nat.eqb_refl|destruct d as [[] i]; unfold desc_eqb; cbn; apply Nat.eqb_refl]. Qed.
Definition kernel_rows (k : head N) (ix : Data (head N)) : option (row (head N)) := match k with
  | rule c => coh_rows rule same_head c ix
  | structure b => grpd_rows structure rule same_head b ix
  | descent d => desc_rows structure rule descent d ix
  | defined _ => None end.
Definition kernel : table (head N) := {|
  term_rows := kernel_rows; type_rows := fun _ _ => None; same_name := same_head; same_name_sound := same_head_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.

(* The laws, once for all formers *)
Theorem kernel_subst G D s t A : ok_ctx (head N) kernel G -> ok_sub (head N) kernel D s G -> ok_tm (head N) kernel G t A -> ok_tm (head N) kernel D (subst_tm t s) (subst_ty A s).
Proof. intros wG ds d. exact (tm_subst (head N) kernel G D s ds (ctx_scope (head N) kernel G wG) t A d). Qed.
Theorem kernel_type G t A : ok_ctx (head N) kernel G -> ok_tm (head N) kernel G t A -> ok_ty (head N) kernel G A.
Proof. apply typed_type. Qed.
Theorem kernel_unique G t A B : ok_tm (head N) kernel G t A -> ok_tm (head N) kernel G t B -> A = B.
Proof. apply ok_unique. Qed.

(* A family of rows is carried by unfolding definitions. *)
Definition family_natural (k : head N) : Type := forall defs, separate kernel defs -> forall ix r, kernel_rows k ix = Some r -> ok_all (head N) (with_definitions kernel defs) (given r) ->
  kernel_rows k (map_data (unfold kernel defs) ix) = Some (map_row (unfold kernel defs) r).
Lemma some_row : { ix & { r | term_rows (head N) kernel (rule plain_name) ix = Some r } }.
Proof. exists (index (extend empty star) (eqv star (var 0) (var 0)) (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty (var 0))). eexists. reflexivity. Qed.
Lemma rule_natural c : family_natural (rule c).
Proof.
  intros defs apart ix r found all. cbn [kernel_rows] in *.
  apply (coh_natural rule same_head same_head_refl same_head_sound globular_accept (unfold kernel defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) with (T := with_definitions kernel defs).
  - intros c' ix0 ix' r' here. exact (separate_itself kernel defs (rule c') ix0 ix' r' apart here).
  - intros k iy n A e. discriminate.
  - intros k ix0 iy n t. now apply unfold_solid_image.
  - intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
  - exact found.
  - exact all.
Qed.
(* For descent it is a computation: every head in Fib(X) and in the two gluings has a row. That
   fails while Core/Structures.v refuses Q. Core/DescExamples.v has it with the stand-in rows. *)
Lemma descent_natural d : rooted_ctx kernel (fib structure rule) = true -> whole structure rule descent kernel (d_glue d) = true -> family_natural (descent d).
Proof. intros f w defs apart ix r found _. exact (desc_natural structure rule descent kernel (fun _ => eq_refl) defs d ix r f w apart found). Qed.
Theorem kernel_natural (structures : forall b, family_natural (structure b)) (descents : forall d, family_natural (descent d)) : natural kernel.
Proof.
  constructor.
  - intros defs apart [c|b|d|n] ix r found all; [now apply rule_natural|now apply structures|now apply descents|discriminate].
  - intros defs apart k ix r found. discriminate.
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
Qed.
End Kernel.
(* The kernel with no definitions *)
Definition bare_kernel : table (head Empty_set) := kernel (fun a : Empty_set => match a with end) (fun a : Empty_set => match a with end).
