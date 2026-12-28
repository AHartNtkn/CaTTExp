(* The kernel's table (Core/ContractTable.v), for any type of names of
   definitions: what is proved about cells of type ≡, in every dimension and in
   any context, with no hypothesis left about the table. The theorems are
   stated in the table without definitions. The last section has Lemma E and
   induction in the table with a list of definitions [defs], none of which has
   the name of a rule; a term there also unfolds to one in the table without
   them (definitions_conservative). B is any type of cells that arrows live over
   where an arrow |c| occurs, and any type of cells otherwise. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.Definitions Core.ContractTable Core.InductionEvery Core.ArrowLaws Core.SameArrow Core.ArrowProperty Core.ArrowInverse Core.PropertyEvery.
Section Kernel.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation K := (named N).
Local Notation T := (kernel_table eq_name eq_sound).
Local Notation cell := (@rule N).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Lemma rows c ix r : coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r. Proof. exact (fun e _ => e). Qed.
Lemma name_refl k : same_name K T k k = true. Proof. exact (same_named_refl eq_name eq_refl_ k). Qed.
(* refl_a : a ≡ a *)
Theorem kernel_refl G A a : ok_ctx G -> ok_ty G A -> last_gaps A = true -> ok_tm G a A -> ok_tm G (refl_ cell A a) (eqv A a a).
Proof. exact (refl_ok cell T rows name_refl G A a). Qed.
(* Induction on c : a ≡_B y into any type of cells A over Θ, y, c, with its comparison cell *)
Theorem kernel_induction P B a A : ok_ctx P -> ok_ty P B -> ok_tm P a B -> is_star A = false -> ok_ty (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d b c, ok_sub G s P -> ok_tm G d (subst_ty (at_refl cell P B a A) s) -> ok_tm G b (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm G (J cell P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. exact (J_ok cell T rows name_refl P B a A). Qed.
Theorem kernel_induction_at_refl P B a A : ok_ctx P -> ok_ty P B -> ok_tm P a B -> is_star A = false -> ok_ty (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d, ok_sub G s P -> ok_tm G d (subst_ty (at_refl cell P B a A) s) ->
  ok_tm G (J_comp cell P B a A s d) (eqv (subst_ty (at_refl cell P B a A) s) (J cell P B a A s d (subst_tm a s) (subst_tm (refl_ cell B a) s)) d).
Proof. exact (J_comp_ok cell T rows name_refl P B a A). Qed.
(* |c| : a → b *)
Theorem kernel_arrow G B a b c : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G c (eqv B a b) -> ok_tm G (arrow_of cell B a b c) (arr B a b).
Proof. intros w h d. apply (arrow_ok cell T rows name_refl); auto. exact (refl_any cell T rows name_refl G B d (all_last B (arrows_below T G B h d))). Qed.
(* An arrow with an inverse on each side comes from a cell of type ≡. *)
Section Inverse.
Context (G : Ctx K) (B : Ty K) (a b t s s' l r : Tm K) (wG : ok_ctx G) (h : has_arrows B = true) (dB : ok_ty G B) (da : ok_tm G a B) (db : ok_tm G b B)
  (dt : ok_tm G t (arr B a b)) (ds : ok_tm G s (arr B b a)) (ds' : ok_tm G s' (arr B b a))
  (dl : ok_tm G l (eqv (arr B b b) (then_ B b a b s t) (unit_ B b))) (dr : ok_tm G r (eqv (arr B a a) (then_ B a b a t s') (unit_ B a))).
Theorem kernel_eqv : ok_tm G (eqv_of cell B (data_sub B a b t s s' l r)) (eqv B a b).
Proof. now apply (eqv_of_ok cell T rows name_refl unit_shape then_shape). Qed.
Theorem kernel_eqv_arrow : ok_tm G (eqv_arrow cell B (data_sub B a b t s s' l r)) (eqv (arr B a b) (arrow_of cell B a b (eqv_of cell B (data_sub B a b t s s' l r))) t).
Proof. apply (eqv_arrow_ok cell T rows name_refl unit_shape then_shape); auto. exact (refl_any cell T rows name_refl G B dB (all_last B (arrows_below T G B h dB))). Qed.
End Inverse.
(* |c| ≡ |c′| gives c ≡ c′ *)
Theorem kernel_same_arrow G B a b c c' h : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G c (eqv B a b) -> ok_tm G c' (eqv B a b) ->
  ok_tm G h (eqv (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c')) -> { p & ok_tm G p (eqv (eqv B a b) c c') }.
Proof. intros. eapply (same_arrow cell T rows name_refl unit_shape then_shape); eassumption. Qed.
(* Every q : |c| ≡ |c′| is the image of some p : c ≡ c′, up to a cell. *)
Theorem kernel_arrow_onto G B a b c c' q : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G c (eqv B a b) -> ok_tm G c' (eqv B a b) ->
  ok_tm G q (eqv (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c')) ->
  { p & { k & ok_tm G p (eqv (eqv B a b) c c') * ok_tm G k (eqv (eqv (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c')) (arrow_cell cell B a b c c' p) q) }%type }.
Proof. intros w h dB da db dc dc' dq. exact (arrow_cell_onto cell T rows name_refl unit_shape then_shape G B a w h dB da b c c' q db dc dc' dq). Qed.
(* From the type c ≡ c′ to the type |c| ≡ |c′|, with c′ a variable, the map |·| has an inverse on both sides *)
Theorem kernel_arrow_cell_inverse G B a b c : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G c (eqv B a b) -> let n := len G in
  { g & { k & { h & ok_tm (images cell G B a b c) g (eqv (eqv B a b) c (var n)) *
    ok_tm (images cell G B a b c) k (eqv (eqv (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b (var n))) (arrow_cell cell B a b c (var n) g) (var (S n))) *
    ok_tm (cells G B a b c) h (eqv (eqv (eqv B a b) c (var n)) (subst_tm g (put G (var n) (arrow_cell cell B a b c (var n) (var (S n))))) (var (S n))) }%type } }.
Proof. intros w h dB da db dc. exact (arrow_cell_inverse cell T rows name_refl unit_shape then_shape G B a b c w h dB da db dc). Qed.
(* Inv(t) is a property at every level: any two elements are joined, any two joins are, and so on *)
Theorem kernel_inverse_property_every G B a b t n : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G t (arr B a b) ->
  joined cell T n G (eqv B a b) (arr B a b) (arrow_of cell B a b) t.
Proof. intros w h dB da db dt. exact (arrow_property cell T rows name_refl unit_shape then_shape G B a b w h dB da db t n dt). Qed.
(* So any two elements (c, h : |c| ≡ t) and (c′, h′ : |c′| ≡ t) of Inv(t) are joined. *)
Theorem kernel_inverse_property G B a b t c h c' h' : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G t (arr B a b) ->
  ok_tm G c (eqv B a b) -> ok_tm G h (eqv (arr B a b) (arrow_of cell B a b c) t) -> ok_tm G c' (eqv B a b) -> ok_tm G h' (eqv (arr B a b) (arrow_of cell B a b c') t) ->
  { p & { k & ok_tm G p (eqv (eqv B a b) c c') * ok_tm G k (eqv (eqv (arr B a b) (arrow_of cell B a b c') t) (div cell (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c') t (arrow_cell cell B a b c c' p) h) h') }%type }.
Proof. intros w hB dB da db dt dc dh dc' dh'. exact (inverse_property cell T rows name_refl unit_shape then_shape G B a w hB dB da b t c h c' h' db dt dc dh dc' dh'). Qed.
(* The same in the table with definitions *)
Section Defined.
Context (defs : @definitions K) (apart : separate T defs).
Local Notation D := (with_definitions T defs).
Lemma every_name c : { ix & { r | term_rows K T (cell c) ix = Some r } }.
Proof.
  set (P := @extend K empty star). set (B := @eqv K star (var 0) (var 0)). set (s := @sub_extend K sub_empty (var 0)).
  destruct c as [|co|co|co]; [exact (some_row eq_name eq_sound)|exists (via_ix P nil B P P B (coh_ cell P B s) s)|exists (d_ty star d_nil)|exists (con_ix (motive_ctx P star (var 0)) B)]; destruct co; eexists; reflexivity.
Qed.
Lemma rows_defined c ix : term_rows K D (cell c) ix = coh_rows cell (same_name K D) c ix.
Proof.
  cbn [term_rows with_definitions same_name]. destruct (defs (cell c)) as [d|] eqn:here; [|reflexivity].
  assert (some : { ix' & { r | term_rows K T (cell c) ix' = Some r } }) by exact (every_name c).
  destruct some as [ix' [r found]]. rewrite (proj1 apart _ _ _ found) in here. discriminate.
Qed.
Theorem defined_induction P B a A : Typing.ok_ctx K D P -> Typing.ok_ty K D P B -> Typing.ok_tm K D P a B -> is_star A = false -> Typing.ok_ty K D (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d b c, Typing.ok_sub K D G s P -> Typing.ok_tm K D G d (subst_ty (at_refl cell P B a A) s) -> Typing.ok_tm K D G b (subst_ty B s) -> Typing.ok_tm K D G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  Typing.ok_tm K D G (J cell P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. exact (J_ok cell D (has_rows cell D rows_defined) name_refl P B a A). Qed.
Theorem defined_same_arrow G B a b c c' h : Typing.ok_ctx K D G -> has_arrows B = true -> Typing.ok_ty K D G B -> Typing.ok_tm K D G a B -> Typing.ok_tm K D G b B -> Typing.ok_tm K D G c (eqv B a b) -> Typing.ok_tm K D G c' (eqv B a b) ->
  Typing.ok_tm K D G h (eqv (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c')) -> { p & Typing.ok_tm K D G p (eqv (eqv B a b) c c') }.
Proof. intros. eapply (same_arrow cell D (has_rows cell D rows_defined) name_refl unit_shape then_shape); eassumption. Qed.
End Defined.
End Kernel.
Print Assumptions defined_same_arrow.
Print Assumptions kernel_induction.
Print Assumptions kernel_induction_at_refl.
Print Assumptions kernel_eqv_arrow.
Print Assumptions kernel_same_arrow.
Print Assumptions kernel_arrow_onto.
Print Assumptions kernel_inverse_property_every.
Print Assumptions kernel_arrow_cell_inverse.
Print Assumptions kernel_inverse_property.
