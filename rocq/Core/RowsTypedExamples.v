(* Signatures that Core/RowsTyped.v and Core/RowsTypedData.v cover: the tests of its theorems hold at them, and the rows are there.

   E, over Γ = (V : ⋆), first: X : ⋆, z : V → X, s : X → X, two 2-cells α β : z ; s ⇒ z, a 3-cell α ⇛ β, a 3-cell α ≡ β, and
   d : F X → X at the former F X := μ(Y; u : X → Y) applied to X. So it has levels of → and of ≡, and a source that is a former.
   With a list source ⟪X, X⟫ the test [no_lists] fails, as it should.
   L, over V, last: a cell of dimension 3 with ≡. E₂, first, with two carriers, and a frame that covers three entries and has a new
   object. W, first, with the data of a groupoid on its carrier, and S with the data of a set: |A| and ‖A‖₀. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.Kernel Core.CarrierData Core.StructuresGrpd Core.MorphismTyped Core.RowsTyped Core.RowsTypedData.
Import ListNotations.
Local Abbreviation H := (head nat).
Local Abbreviation T := (kernel Nat.eqb (fun a b => proj1 (Nat.eqb_eq a b))).
Local Abbreviation mm := (Kernel.multimap (N := nat)).
Local Abbreviation same := (same_head Nat.eqb).
Local Notation v := (@var H).
Definition ar i j : Ty H := arr star (v i) (v j).
Definition F (x : Tm H) : Tm H := at_head structure s_form true 1 1 (d_ctx (cx [star; star; ar 0 1]) [] d_nil) (sb [x]).
Definition zs : Tm H := comp (v 0) (v 1) (v 2) (v 1) (v 3).
Definition two : Ty H := arr (ar 0 1) zs (v 2).
Definition E : Ctx H := cx [star; star; ar 0 1; ar 1 1; two; two; arr two (v 4) (v 5); eqv two (v 4) (v 5); arr star (F (v 1)) (v 1)].
Definition El : Ctx H := cx [star; star; arr star (lgen mm 2 [v 1; v 1]) (v 1)].
Lemma E_ok : ok_ctx H T E.
Proof. apply (checks_sound H T 60 E (v 0) star). vm_compute. reflexivity. Qed.
Example E_first : signature structure Kernel.rule same mm true 1 E = true. Proof. vm_compute. reflexivity. Qed.
Example E_covered : no_lists Nat.eqb 1 E = true. Proof. vm_compute. reflexivity. Qed.
Example list_not_covered : signature structure Kernel.rule same mm true 1 El = true /\ no_lists Nat.eqb 1 El = false. Proof. vm_compute. now split. Qed.
(* (nat) at C := (V → X′), X′ the carrier of the second structure: the row is there, and it is well typed by the theorem *)
Definition C : Ty H := ar 0 9.
Example nat_at_E : {r & (term_rows H T (structure (mk_st s_nat true 1 0)) (d_ctx E [] (d_ty C d_nil)) = Some r) * typed_row T r}%type.
Proof.
  destruct (st_rows structure Kernel.rule same mm (mk_st s_nat true 1 0) (d_ctx E [] (d_ty C d_nil))) as [r|] eqn:e.
  - exists r. split; [now apply kernel_plain|]. apply (kernel_nat_typed Nat.eqb _ Nat.eqb_refl 1 E E_ok E_covered s_nat _ r (or_introl eq_refl) e).
    intros G g prem C' fr. injection fr as <- <- <- <-. split; [constructor|]. constructor; [reflexivity|constructor|constructor|constructor]; vm_compute; reflexivity.
  - exfalso. assert (h : match st_rows structure Kernel.rule same mm (mk_st s_nat true 1 0) (d_ctx E [] (d_ty C d_nil)) with Some _ => true | None => false end = true) by (vm_compute; reflexivity).
    rewrite e in h. discriminate.
Qed.
Local Notation rowsof := (st_rows structure Kernel.rule same mm).
Definition row_at b ix := match term_rows H T (structure b) ix with Some _ => true | None => false end.
(* the lift at the 3-cell of a last signature *)
Definition two' : Ty H := arr (ar 1 0) (v 2) (v 4).
Definition L : Ctx H := cx [star; star; ar 1 0; ar 1 1; ar 1 0; two'; eqv two' (v 5) (v 5)].
Lemma L_ok : ok_ctx H T L. Proof. apply (checks_sound H T 60 L (v 0) star). vm_compute. reflexivity. Qed.
Example L_row : row_at (mk_st s_lift_cell false 1 6) (d_ctx L [] d_nil) = true. Proof. vm_compute. reflexivity. Qed.
Example lift_at_L r : rowsof (mk_st s_lift_cell false 1 6) (d_ctx L [] d_nil) = Some r -> typed_row T r.
Proof. exact (kernel_form_typed Nat.eqb _ Nat.eqb_refl 1 L L_ok eq_refl false s_lift_cell 6 r (or_intror (or_intror (or_intror eq_refl)))). Qed.
(* (unit) and (unit-β) with a frame g : G → the first three entries of E₂, G = (V, W, X, z : V → X). C := (Y → W), with W only in G and
   Y the second carrier *)
Definition E2 : Ctx H := cx [star; star; ar 0 1; ar 1 1; star; ar 1 4; ar 4 1].
Definition G : Ctx H := cx [star; star; star; ar 0 2].
Definition g : Sub H := sb [v 0; v 2; v 3].
Definition framed_C : Data H := d_ctx E2 [] (d_ctx G [] (d_sub g (d_ty (ar 5 1) d_nil))).
Lemma E2_ok : ok_ctx H T E2. Proof. apply (checks_sound H T 60 E2 (v 0) star). vm_compute. reflexivity. Qed.
Lemma G_ok : ok_ctx H T G. Proof. apply (checks_sound H T 60 G (v 0) star). vm_compute. reflexivity. Qed.
Lemma g_ok : ok_sub H T G g (Brep.take 3 E2).
Proof. repeat (apply ok_extend || constructor); try exact G_ok; vm_compute; reflexivity. Qed.
Example framed_row : row_at (mk_st s_unit true 1 0) framed_C && row_at (mk_st s_unit_beta true 1 0) framed_C = true. Proof. vm_compute. reflexivity. Qed.
Example unit_with_frame k r : k = s_unit \/ k = s_unit_beta -> rowsof (mk_st k true 1 0) framed_C = Some r -> typed_row T r.
Proof.
  intros kk h. apply (kernel_unit_typed Nat.eqb _ Nat.eqb_refl 1 E2 E2_ok eq_refl true k _ r kk h).
  intros G' g' prem C' e. vm_compute in e. injection e as <- <- <- <-. split.
  - constructor; [constructor; first [exact G_ok|exact g_ok|apply Core.Desc.take_ok, E2_ok]|constructor].
  - constructor; [reflexivity|constructor|constructor; vm_compute; reflexivity|constructor; vm_compute; reflexivity].
Qed.
(* (unit) and (unit-β) of |A| and ‖A‖₀ over V, at C := (V → X) *)
Definition W0 : Ctx H := cx [star; star; ar 0 1].
Fixpoint after (n : nat) (F : Ctx H) : Ctx H := match F with empty => empty | extend F A => if Nat.ltb (len F) n then empty else extend (after n F) A end.
Definition data_of gr : Ctx H := after 3 (with_data W0 [(1, gr)]).
Definition Dg : Ctx H := data_of (grpd1 structure Kernel.rule).
Definition Ds : Ctx H := data_of (trunc_0 structure).
Definition at_data D : Data H := d_ctx W0 [] (d_ctx D [] (d_ty (ar 0 1) d_nil)).
Lemma Wg_ok : ok_ctx H T (app_ctx W0 Dg). Proof. apply (checks_sound H T 60 (app_ctx W0 Dg) (v 0) star). vm_compute. reflexivity. Qed.
Lemma Ws_ok : ok_ctx H T (app_ctx W0 Ds). Proof. apply (checks_sound H T 60 (app_ctx W0 Ds) (v 0) star). vm_compute. reflexivity. Qed.
Example data_rows : forallb (fun D => row_at (mk_st s_unit true 1 0) (at_data D) && row_at (mk_st s_unit_beta true 1 0) (at_data D)) [Dg; Ds] = true.
Proof. vm_compute. reflexivity. Qed.
Example unit_with_data (set_ : bool) k r : let D := if set_ then Ds else Dg in k = s_unit \/ k = s_unit_beta -> term_rows H T (structure (mk_st k true 1 0)) (at_data D) = Some r -> typed_row T r.
Proof.
  intros D kk h. assert (w : ok_ctx H T (app_ctx W0 D)) by (unfold D; destruct set_; [exact Ws_ok|exact Wg_ok]).
  apply (kernel_data_typed Nat.eqb _ Nat.eqb_refl 1 W0 D true k 0 (d_ty (ar 0 1) d_nil) r w eq_refl ltac:(intros ? ? ne; discriminate ne) h).
  intros G' g' prem C' e. injection e as <- <- <- <-. split; [constructor|]. unfold D. destruct set_.
  all: constructor; [reflexivity|constructor|constructor; vm_compute; reflexivity|constructor; vm_compute; reflexivity].
Qed.
Print Assumptions unit_with_data. Print Assumptions unit_with_frame.
