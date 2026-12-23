(* The main results about cells of type ≡ in the kernel's one table, with
   definitions: refl, induction and its value at refl, the arrow |c|, the cell of
   an arrow with an inverse on each side, and that having an inverse is a
   property. They come from Kernel.v's [defined_globular] and the proofs that
   hold in every table with the rows of the globular rule. ContractEvery.v has
   them in the table with that rule alone. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.Definitions Core.ContractTable Core.InductionEvery Core.ArrowLaws Core.SameArrow Core.ArrowProperty Core.ArrowInverse Core.PropertyEvery Core.Kernel.
Section Cells.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation K := (head N).
Context (defs : @definitions K) (apart : separate (kernel eq_name eq_sound) defs).
Local Notation T := (with_definitions (kernel eq_name eq_sound) defs).
Local Notation cell := (@Kernel.rule N).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Lemma rows c ix r : coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Proof. exact (defined_globular eq_name eq_sound defs apart c ix r). Qed.
Local Lemma name_refl k : same_name K T k k = true. Proof. exact (same_head_refl eq_name eq_refl_ k). Qed.
(* refl_a : a ≡ a *)
Theorem cell_refl G A a : ok_ctx G -> ok_ty G A -> last_gaps A = true -> ok_tm G a A -> ok_tm G (refl_ cell A a) (eqv A a a).
Proof. exact (refl_ok cell T rows name_refl G A a). Qed.
(* Induction on c : a ≡_B y into any type of cells A over Θ, y, c, with its comparison cell *)
Theorem cell_induction P B a A : ok_ctx P -> ok_ty P B -> ok_tm P a B -> is_star A = false -> ok_ty (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d b c, ok_sub G s P -> ok_tm G d (subst_ty (at_refl cell P B a A) s) -> ok_tm G b (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm G (J cell P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. exact (J_ok cell T rows name_refl P B a A). Qed.
Theorem cell_induction_at_refl P B a A : ok_ctx P -> ok_ty P B -> ok_tm P a B -> is_star A = false -> ok_ty (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d, ok_sub G s P -> ok_tm G d (subst_ty (at_refl cell P B a A) s) ->
  ok_tm G (J_comp cell P B a A s d) (eqv (subst_ty (at_refl cell P B a A) s) (J cell P B a A s d (subst_tm a s) (subst_tm (refl_ cell B a) s)) d).
Proof. exact (J_comp_ok cell T rows name_refl P B a A). Qed.
(* |c| : a → b *)
Theorem cell_arrow G B a b c : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G c (eqv B a b) -> ok_tm G (arrow_of cell B a b c) (arr B a b).
Proof. intros w h d. apply (arrow_ok cell T rows name_refl); auto. exact (refl_any cell T rows name_refl G B d (all_last B (arrows_below T G B h d))). Qed.
(* An arrow with an inverse on each side comes from a cell of type ≡. *)
Section Inverse.
Context (G : Ctx K) (B : Ty K) (a b t s s' l r : Tm K) (wG : ok_ctx G) (h : has_arrows B = true) (dB : ok_ty G B) (da : ok_tm G a B) (db : ok_tm G b B)
  (dt : ok_tm G t (arr B a b)) (ds : ok_tm G s (arr B b a)) (ds' : ok_tm G s' (arr B b a))
  (dl : ok_tm G l (eqv (arr B b b) (then_ B b a b s t) (unit_ B b))) (dr : ok_tm G r (eqv (arr B a a) (then_ B a b a t s') (unit_ B a))).
Theorem cell_eqv : ok_tm G (eqv_of cell B (data_sub B a b t s s' l r)) (eqv B a b).
Proof. now apply (eqv_of_ok cell T rows name_refl unit_shape then_shape). Qed.
Theorem cell_eqv_arrow : ok_tm G (eqv_arrow cell B (data_sub B a b t s s' l r)) (eqv (arr B a b) (arrow_of cell B a b (eqv_of cell B (data_sub B a b t s s' l r))) t).
Proof. apply (eqv_arrow_ok cell T rows name_refl unit_shape then_shape); auto. exact (refl_any cell T rows name_refl G B dB (all_last B (arrows_below T G B h dB))). Qed.
End Inverse.
(* |c| ≡ |c′| gives c ≡ c′ *)
Theorem cell_same_arrow G B a b c c' h : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G c (eqv B a b) -> ok_tm G c' (eqv B a b) ->
  ok_tm G h (eqv (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c')) -> { p & ok_tm G p (eqv (eqv B a b) c c') }.
Proof. intros. eapply (same_arrow cell T rows name_refl unit_shape then_shape); eassumption. Qed.
(* Inv(t) is a property at every level: any two elements are joined, any two joins are, and so on *)
Theorem cell_inverse_property_every G B a b t n : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G t (arr B a b) ->
  joined cell T n G (eqv B a b) (arr B a b) (arrow_of cell B a b) t.
Proof. intros w h dB da db dt. exact (arrow_property cell T rows name_refl unit_shape then_shape G B a b w h dB da db t n dt). Qed.
(* So any two elements (c, h : |c| ≡ t) and (c′, h′ : |c′| ≡ t) of Inv(t) are joined. *)
Theorem cell_inverse_property G B a b t c h c' h' : ok_ctx G -> has_arrows B = true -> ok_ty G B -> ok_tm G a B -> ok_tm G b B -> ok_tm G t (arr B a b) ->
  ok_tm G c (eqv B a b) -> ok_tm G h (eqv (arr B a b) (arrow_of cell B a b c) t) -> ok_tm G c' (eqv B a b) -> ok_tm G h' (eqv (arr B a b) (arrow_of cell B a b c') t) ->
  { p & { k & ok_tm G p (eqv (eqv B a b) c c') * ok_tm G k (eqv (eqv (arr B a b) (arrow_of cell B a b c') t) (div cell (arr B a b) (arrow_of cell B a b c) (arrow_of cell B a b c') t (arrow_cell cell B a b c c' p) h) h') }%type }.
Proof. intros w hB dB da db dt dc dh dc' dh'. exact (inverse_property cell T rows name_refl unit_shape then_shape G B a w hB dB da b t c h c' h' db dt dc dh dc' dh'). Qed.
End Cells.
Print Assumptions cell_refl.
Print Assumptions cell_induction.
Print Assumptions cell_induction_at_refl.
Print Assumptions cell_arrow.
Print Assumptions cell_eqv.
Print Assumptions cell_eqv_arrow.
Print Assumptions cell_same_arrow.
Print Assumptions cell_inverse_property_every.
Print Assumptions cell_inverse_property.
