(* The ordinary mark for the binary mixed square and its transport along
   a comparison of squares at the same boundary. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations Core.Mix Core.StructureNames
  Core.SameArrow Core.ArrowProperty Core.ArrowLaws Core.Side.
From CaTTExp Require Core.ConeLists.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@Kernel.rule Empty_set).
Local Abbreviation mm := (@multimap Empty_set).
Local Abbreviation cl := (@cone_list Empty_set).
Local Abbreviation lst := (ConeLists.lst mm).

Definition binary_mix_prefix : Ctx K := ctx_of [star; star; star; hom (lst [v 0; v 1]) (v 2)].
Definition binary_mix_square := box st mm cell cl [] [] (v 0) (v 1) (v 2) (v 3).
Local Abbreviation box0 := binary_mix_square.
Local Definition A := sq_cell_ty box0.
Local Definition a := sq_src box0.
Local Definition b := sq_tgt box0.
Local Definition t := sq box0.

Theorem binary_mix_square_ok : ok_tm K bare_kernel binary_mix_prefix t (arr A a b).
Proof. refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition binary_mix_inverses := fold_left (@extend K) (mix_entries box0 4) binary_mix_prefix.
Local Definition args := data_sub A a b t (v 4) (v 5) (v 6) (v 7).
Definition binary_mix_path := eqv_of cell A args.
Definition binary_mix_arrow := eqv_arrow cell A args.
Theorem binary_mix_mark_ok :
  (ok_tm K bare_kernel binary_mix_inverses binary_mix_path (eqv A a b) *
   ok_tm K bare_kernel binary_mix_inverses binary_mix_arrow
     (eqv (arr A a b) (arrow_of cell A a b binary_mix_path) t))%type.
Proof. split; refine (snd (checks_sound K bare_kernel 80 _ _ _ _)); vm_compute; reflexivity. Qed.

Print Assumptions binary_mix_square_ok.
Print Assumptions binary_mix_mark_ok.

Definition mixed_square_transport_context :=
  extend (extend binary_mix_inverses (arr A a b))
    (eqv (arr A a b) t (v 8)).
Theorem binary_mix_mark_transport :
  { h : Tm K & (ok_tm K bare_kernel mixed_square_transport_context binary_mix_path (eqv A a b) *
     ok_tm K bare_kernel mixed_square_transport_context h
       (eqv (arr A a b) (arrow_of cell A a b binary_mix_path) (v 8)))%type }.
Proof.
  set (G := mixed_square_transport_context).
  set (H := arr A a b).
  set (x := arrow_of cell A a b binary_mix_path).
  assert (w : ok_ctx K bare_kernel G).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity. }
  assert (ar : ok_ty K bare_kernel G H).
  { apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity. }
  assert (path : ok_tm K bare_kernel G binary_mix_path (eqv A a b)).
  { refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. }
  assert (law : ok_tm K bare_kernel G binary_mix_arrow (eqv H x t)).
  { refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. }
  assert (arrow : ok_tm K bare_kernel G x H).
  { refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. }
  assert (square : ok_tm K bare_kernel G t H).
  { refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity. }
  assert (dst : ok_tm K bare_kernel G (v 8) H) by (apply ok_var; reflexivity).
  assert (compare : ok_tm K bare_kernel G (v 9) (eqv H t (v 8))) by (apply ok_var; reflexivity).
  destruct (SameArrow.trans cell bare_kernel
      (kernel_globular (N := Empty_set) _ _) (same_head_refl _ (fun n : Empty_set => match n with end))
      G H w ar eq_refl x t (v 8) arrow square dst (existT _ binary_mix_arrow law) (existT _ (v 9) compare))
    as [h typed].
  exact (existT _ h (path, typed)).
Qed.
Print Assumptions binary_mix_mark_transport.

(* Two marks of this square agree together with their arrow readings. *)
Local Definition mark_type := eqv A a b.
Local Definition reading_type i := eqv (arr A a b) (arrow_of cell A a b (v i)) t.
Definition binary_mix_mark_comparison_context :=
  fold_left (@extend K) [mark_type; reading_type 4; mark_type; reading_type 6] binary_mix_prefix.
Local Abbreviation Cmp := binary_mix_mark_comparison_context.

Theorem binary_mix_mark_comparison :
  { p : Tm K & { q : Tm K &
    (ok_tm K bare_kernel Cmp p (eqv mark_type (v 4) (v 6)) *
     ok_tm K bare_kernel Cmp q
       (eqv (reading_type 6)
         (div cell (arr A a b) (arrow_of cell A a b (v 4)) (arrow_of cell A a b (v 6)) t
           (arrow_cell cell A a b (v 4) (v 6) p) (v 5)) (v 7)))%type }}.
Proof.
  apply (ArrowProperty.inverse_property cell bare_kernel
    (kernel_globular (N := Empty_set) _ _) (same_head_refl _ (fun n : Empty_set => match n with end))
    unit_shape then_shape Cmp A a); try (apply ok_var; reflexivity).
  - apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity.
  - refine (snd (checks_sound K bare_kernel 80 _ _ _ _)). vm_compute. reflexivity.
Qed.
Print Assumptions binary_mix_mark_comparison.

Definition binary_mix_mark_context := extend (extend binary_mix_prefix mark_type) (reading_type 4).
Local Abbreviation Marked := binary_mix_mark_context.

Theorem binary_mix_inverse_from_mark :
  { s : Tm K & { l : Tm K & { r : Tm K &
    (ok_tm K bare_kernel Marked s (arr A b a) *
     ok_tm K bare_kernel Marked l
       (eqv (arr A b b) (then_ A b a b s t) (unit_ A b)) *
     ok_tm K bare_kernel Marked r
       (eqv (arr A a a) (then_ A a b a t s) (unit_ A a)))%type }}}.
Proof.
  assert (w : ok_ctx K bare_kernel Marked).
  { apply (check_ctx_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity. }
  assert (dA : ok_ty K bare_kernel Marked A).
  { apply (check_ty_sound K bare_kernel (check_premises K bare_kernel 80)
      (check_premises_sound K bare_kernel 80)). vm_compute. reflexivity. }
  assert (da : ok_tm K bare_kernel Marked a A)
    by (refine (snd (checks_sound K bare_kernel 80 _ _ _ _)); vm_compute; reflexivity).
  assert (db : ok_tm K bare_kernel Marked b A)
    by (refine (snd (checks_sound K bare_kernel 80 _ _ _ _)); vm_compute; reflexivity).
  assert (dt : ok_tm K bare_kernel Marked t (arr A a b))
    by (refine (snd (checks_sound K bare_kernel 80 _ _ _ _)); vm_compute; reflexivity).
  assert (dc : ok_tm K bare_kernel Marked (v 4) mark_type) by (apply ok_var; reflexivity).
  assert (dh : ok_tm K bare_kernel Marked (v 5) (reading_type 4)) by (apply ok_var; reflexivity).
  destruct (SameArrow.arrow_inverse_at cell bare_kernel
    (kernel_globular (N := Empty_set) _ _) (same_head_refl _ (fun n : Empty_set => match n with end))
    unit_shape then_shape Marked A a w eq_refl dA da b (v 4) t (v 5) db dc dt dh)
    as [[ds [l dl]] [r dr]].
  exact (existT _ _ (existT _ l (existT _ r (ds, dl, dr)))).
Qed.
Print Assumptions binary_mix_inverse_from_mark.
