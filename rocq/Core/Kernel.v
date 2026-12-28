(* The kernel's one table.

   A former is a family of heads: a type of names with a decidable equality, and
   rows stated over any type K of heads with injections of the names they use.
   This file takes the sum of the formers that have joined: one type of heads, one
   table, one coherence rule over all of it. Substitution, the typing of types and
   uniqueness of types hold for every table (Core/Typing.v, Core/Subst.v), so they
   hold for the kernel with nothing to prove per former: [kernel_subst],
   [kernel_type], [kernel_unique].

   In the table: the coherence rule with (eqv), whose patterns meet the globular
   or the planar condition (PlanarTree.v); the list former and planar
   substitution (Multimap.v); Structures.v; (shape) with inputs beside the shape
   (ShapeInputs.v; its rows are natural in ShapeNatural.v); (prod) at n = 0, (A1)
   (Products.v; natural in ProductsNatural.v); cones of operations on a list
   (ConeLists.v; natural in ConeListsNatural.v); descent (Desc.v); (fill) (FillRows.v) and (img)
   (ImgRows.v), whose terms are closed; and definitions. Not yet: (tensor). The limits of BrepPhi.v and Cones.v are an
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
   Descent, (effective) of Core/Desc.v, is in the table (Core/DescExamples.v).
   To add one: a constructor of [head], a line of [same_head] and of
   [kernel_rows], and a premise of [kernel_natural]. No former
   adds a type: the types are ⋆, → and ≡. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Pure Core.Side Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.ContractTable Core.ContractDeep Core.Multimap Core.MultimapNatural Core.PlanarTree Core.Structures Core.CarrierData Core.StructuresGrpd Core.Telescope Core.FibData Core.Desc Core.ShapeInputs Core.Products Core.FillRows Core.ImgRows.
From CaTTExp Require Core.ConeLists.
Import ListNotations.

Inductive head {N : Type} := rule (c : coh_name) | multimap (m : mm_name) | structure (b : st_name) | descent (d : desc_name) | shape (b : sh_name) | product (p : prod_name) | cone_list (b : ConeLists.cl_name) | filling (f : fill_name) | image (b : image_name) | defined (n : N).
Arguments head : clear implicits.

Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Definition same_head (a b : head N) : bool := match a, b with
  | rule c, rule d => coh_name_eqb c d
  | multimap c, multimap d => mm_eqb c d
  | structure c, structure d => st_eqb c d
  | descent c, descent d => desc_eqb c d
  | shape c, shape d => sh_eqb c d
  | product c, product d => prod_eqb c d
  | cone_list c, cone_list d => ConeLists.cl_eqb c d
  | filling c, filling d => fill_eqb c d
  | image c, image d => image_eqb c d
  | defined n, defined l => eq_name n l
  | _, _ => false end.
Lemma same_head_sound a b : same_head a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; auto using coh_name_eqb_sound, mm_eqb_sound, st_eqb_sound, desc_eqb_sound, sh_eqb_sound, prod_eqb_sound, ConeLists.cl_eqb_sound, fill_eqb_sound, image_eqb_sound. Qed.
Lemma same_head_refl a : same_head a a = true.
Proof. destruct a as [c|m|b|d|b|p|b|f|i|n]; cbn; [now destruct c as [|[]|[]|[]]|destruct m; cbn; now rewrite ?Nat.eqb_refl| | |apply sh_eqb_refl|destruct p; apply Nat.eqb_refl|apply ConeLists.cl_eqb_refl|apply fill_eqb_refl|apply image_eqb_refl|apply eq_refl_]; [destruct b; unfold st_eqb; now rewrite ?eqb_reflx, !Nat.eqb_refl|destruct d as [[] i]; unfold desc_eqb; cbn; apply Nat.eqb_refl]. Qed.
(* The coherence rule reads the multimap heads through [as_multimap]: they may
   occur in its patterns, and a pattern may meet the planar condition in place of
   the globular one (PlanarTree.v). *)
Definition as_multimap (k : head N) : option mm_name := match k with multimap m => Some m | _ => None end.
Definition in_patterns : head N -> bool := Generic.tree_extra as_multimap.
Definition accept : Ctx (head N) -> Ty (head N) -> bool := Generic.tree_accept rule same_head as_multimap.
Definition kernel_rows (k : head N) (ix : Data (head N)) : option (row (head N)) := match k with
  | rule c => coh_rows_with rule same_head in_patterns accept c ix
  | multimap m => mm_rows multimap m ix
  | structure b => grpd_rows structure rule same_head multimap b ix
  | descent d => desc_rows structure rule descent d ix
  | shape b => sh_rows structure multimap rule shape b ix
  | product p => prod_rows product structure rule multimap p ix
  | cone_list b => ConeLists.cl_rows multimap as_multimap rule cone_list b ix
  | filling f => fill_rows structure rule multimap shape product cone_list filling f ix
  | image b => image_rows structure rule multimap shape product cone_list image b ix
  | defined _ => None end.
Definition kernel : table (head N) := {|
  term_rows := kernel_rows; same_name := same_head; same_name_sound := same_head_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := mm_width as_multimap; width_subst := mm_width_subst as_multimap; width_former := mm_width_former as_multimap |}.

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
  apply (coh_natural_with rule same_head same_head_refl same_head_sound accept in_patterns (unfold kernel defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) with (T := with_definitions kernel defs).
  - intros c' ix0 ix' r' here. exact (separate_itself kernel defs (rule c') ix0 ix' r' apart here).
  - intros k ix0 iy n t. now apply unfold_solid_image.
  - intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
  - reflexivity.
  - intros k ix' r' s e here length. destruct k as [c'|n| | | | | | | |]; try discriminate e. exact (mm_image kernel multimap (fun _ _ => eq_refl) defs apart n ix' r' s here length).
  - exact found.
  - exact all.
Qed.
Lemma multimap_natural m : family_natural (multimap m).
Proof. intros defs apart ix r found _. exact (mm_natural kernel multimap (fun _ _ => eq_refl) defs apart m ix r found). Qed.
(* For descent it is a computation: every head in Fib(X) and in the two gluings has a row. *)
Lemma descent_natural d : family_natural (descent d).
Proof.
  assert (f : rooted_ctx kernel (fib structure rule) = true) by (vm_compute; reflexivity).
  assert (w : whole structure rule descent kernel (d_glue d) = true) by (destruct (d_glue d); vm_compute; reflexivity).
  intros defs apart ix r found _. exact (desc_natural structure rule descent kernel (fun _ => eq_refl) defs d ix r f w apart found).
Qed.
(* So it is for (fill): its arity and its two types are closed terms *)
Local Abbreviation fill_G := (fill_arity structure rule multimap shape product cone_list).
Local Abbreviation fill_A f := (fill_type rule filling f).
Lemma fill_rooted : rooted_ctx kernel fill_G && (rooted_ty kernel (fill_A fill_c) && rooted_ty kernel (fill_A fill_d)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma rooted_row defs (G : Ctx (head N)) A : separate kernel defs -> rooted_ctx kernel G = true -> rooted_ty kernel A = true ->
  map_row (unfold kernel defs) {| premises := []; arity := G; result := A |} = {| premises := []; arity := G; result := A |}.
Proof. intros apart g a. destruct (rooted_fixed kernel defs apart) as [ty [_ [cx _]]]. unfold map_row. cbn [arity result premises map]. now rewrite (cx _ g), (ty _ a). Qed.
Lemma filling_natural f : family_natural (filling f).
Proof.
  intros defs apart ix r found _. destruct ix as [| | | |]; try discriminate found.
  assert (e : r = {| premises := []; arity := fill_G; result := fill_A f |}) by (symmetry; exact (f_equal (fun o => match o with Some x => x | None => r end) found)). rewrite e.
  pose proof fill_rooted as w. apply andb_true_iff in w as [g a]. apply andb_true_iff in a as [c d].
  rewrite (rooted_row defs fill_G (fill_A f) apart g) by (destruct f; assumption). reflexivity.
Qed.
(* and for (img) *)
Local Abbreviation image_G := (image_arity structure rule multimap shape product cone_list).
Local Abbreviation image_A b := (image_type structure rule multimap shape product cone_list image b).
Lemma image_rooted : rooted_ctx kernel image_G && (rooted_ty kernel (image_A image_c) && rooted_ty kernel (image_A image_d)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma image_natural b : family_natural (image b).
Proof.
  intros defs apart ix r found _. destruct ix as [| | | |]; try discriminate found.
  assert (e : r = {| premises := []; arity := image_G; result := image_A b |}) by (symmetry; exact (f_equal (fun o => match o with Some x => x | None => r end) found)). rewrite e.
  pose proof image_rooted as w. apply andb_true_iff in w as [g a]. apply andb_true_iff in a as [c d].
  rewrite (rooted_row defs image_G (image_A b) apart g) by (destruct b; assumption). reflexivity.
Qed.
Theorem kernel_natural (structures : forall b, family_natural (structure b)) 
  (shapes : forall b, family_natural (shape b)) (products : forall p, family_natural (product p))
  (cones : forall b, family_natural (cone_list b)) : natural kernel.
Proof.
  constructor.
  - intros defs apart [c|m|b|d|b|p|b|f|i|n] ix r found all; [now apply rule_natural|now apply multimap_natural|now apply structures|now apply descent_natural|now apply shapes|now apply products|now apply cones|now apply filling_natural|now apply image_natural|discriminate].
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
  - intros defs apart G t d. refine (mm_width_natural kernel multimap (fun _ _ => eq_refl) defs apart as_multimap _ G t d).
    intros k p; destruct k; cbn; congruence.
Qed.
(* The rows of the globular rule are rows of the kernel, at every index whose
   coherences hold only coherences. This is all that the results about cells of
   type ≡ ask of a table (ContractInduction.v to InductionEvery.v), so they hold
   here, and the same with definitions; KernelCells.v states the main ones. *)
Lemma accept_wider G A : pdeep_ctx rule same_head G = true -> pdeep_ty rule same_head A = true -> globular_accept G A = true -> accept G A = true.
Proof. intros a b c. unfold accept, Generic.tree_accept, PlanarRule.globular_half_with. now rewrite a, b, c. Qed.
Theorem kernel_globular c ix r : coh_rows rule same_head c ix = Some r -> deep_index rule same_head c ix = true -> term_rows (head N) kernel (rule c) ix = Some r.
Proof. exact (wider_rows rule same_head in_patterns accept accept_wider c ix r). Qed.
Lemma rule_has_row c : { ix & { r | term_rows (head N) kernel (rule c) ix = Some r } }.
Proof.
  set (P := @extend (head N) empty star). set (B := @eqv (head N) star (var 0) (var 0)). set (s := @sub_extend (head N) sub_empty (var 0)).
  destruct c as [|co|co|co]; [exact some_row|exists (via_ix P nil B P P B (coh_ rule P B s) s)|exists (d_ty star d_nil)|exists (con_ix (Cells.motive_ctx P star (var 0)) B)]; destruct co; eexists; reflexivity.
Qed.
Theorem defined_globular defs (apart : separate kernel defs) c ix r : coh_rows rule same_head c ix = Some r -> deep_index rule same_head c ix = true ->
  term_rows (head N) (with_definitions kernel defs) (rule c) ix = Some r.
Proof.
  intros e d. cbn [term_rows with_definitions]. destruct (rule_has_row c) as [iy [r' found]]. rewrite (proj1 apart _ _ _ found). now apply kernel_globular.
Qed.
End Kernel.
(* The kernel with no definitions *)
Definition bare_kernel : table (head Empty_set) := kernel (fun a : Empty_set => match a with end) (fun a : Empty_set => match a with end).
(* Its test for equal heads, which the structure rows are given *)
Definition bare_same : head Empty_set -> head Empty_set -> bool := same_head (fun a : Empty_set => match a with end).
