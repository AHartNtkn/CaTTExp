(* Two whiskerings with exchanged ends (notes/comparing-translations.md §6; S129).
   Let W(a, b, c) : h ; a ≡ h ; b be the whiskering of c : a ≡ b that the structure rows use, a
   term by contraction of c. D reverses c. So D(W(a, b, c)) and W(b, a, c) are over one context,
   where c : b ≡ a, and they have one type, but they are different terms ([two_typed]). Argument
   by argument they do not match: one has a where the other has b. As wholes they are joined
   ([joined]): contract c. Each side is then at refl, where (con-β) gives its value, and the
   two values are the same term ([value_same]). *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Maps Core.StructureNames Core.Structures Core.Kernel Core.Contract Core.ContractPairs Core.ContractDual Core.Cells Core.StructuresExamples Core.StructuresDualExamples Core.StructuresDualSurvey Core.StructuresDualGeneral.
Import ListNotations.
Local Notation v := (@var name). Local Notation W := StructuresDualGeneral.W.
Local Notation Tm := (Tm name).
(* w, x, h : w → x, y, a, b : x → y, c : a ≡ b *)
Definition G := ctx [star; star; ar 0 1; star; ar 1 3; ar 1 3; eqv (ar 1 3) (v 4) (v 5)].
Definition Wh a b c := whisk_at n_cell true [false] [v 0; v 1; v 2; v 3] [(a, b)] c.
Definition ha a := comp (v 0) (v 1) (v 2) (v 3) a.
Example wh_ok : checks G (Wh (v 4) (v 5) (v 6)) (eqv (ar 0 3) (ha (v 4)) (ha (v 5))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition DG := map_ctx DN G.
Definition DW := map_tm DN (Wh (v 4) (v 5) (v 6)).
Definition W2 := Wh (v 5) (v 4) (v 6).
Definition A := eqv (ar 0 3) (ha (v 5)) (ha (v 4)).
Example two_typed : (checks DG DW A, checks DG W2 A, eqt DW W2) = (true, true, false).
Proof. vm_compute. reflexivity. Qed.

(* The contraction of c, with b := a *)
Definition G0 := ctx [star; star; ar 0 1; star; ar 1 3].
Definition kap : Sub name := subs [v 0; v 1; v 2; v 3; v 4; v 4; refl_ n_cell (ar 1 3) (v 4)].
Example kap_is : pairs_at n_cell (same_name name T) 1 DG = Some (G0, kap).
Proof. vm_compute. reflexivity. Qed.
(* (con-β) at a term by contraction: its arguments without b and c *)
Definition beta (t : Tm) : Tm := match t with
  | former _ ix (sub_extend (sub_extend (sub_extend s _) _) p) => former (n_cell (con_name true)) ix (sub_extend s p)
  | t => t end.
Definition b1 := beta (subst_tm DW kap). Definition b2 := beta (subst_tm W2 kap).
Definition value (t : Tm) : Tm := match ty_of2 G0 t with Some (eqv _ _ x) => x | _ => v 0 end.
Example betas : forallb (fun p => match ty_of2 G0 (fst p) with Some (eqv _ a _) => eqt a (snd p) | _ => false end) [(b1, subst_tm DW kap); (b2, subst_tm W2 kap)] = true.
Proof. vm_compute. reflexivity. Qed.
Example value_same : eqt (value b1) (value b2) = true.
Proof. vm_compute. reflexivity. Qed.
Definition Ak := subst_ty A kap.
Definition Two M := ext_all (poles M) [Gm M; Gm M; Gm M; eqv (Gm M) (W M 0) (W M 1); eqv (Gm M) (W M 2) (W M 1)].
Definition val := cc (Two Ak) (eqv (Gm Ak) (W Ak 0) (W Ak 2)) (withb Ak [subst_tm DW kap; value b1; subst_tm W2 kap; b1; b2]).
Example val_ok : checks G0 val (eqv Ak (subst_tm DW kap) (subst_tm W2 kap)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (con) with this value *)
Definition both := con n_cell false DG (eqv A DW W2) (sub_extend (ids 7) val).
Example both_ok : Typing.checks name T 60 DG both (eqv A DW W2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem joined : ok_tm name T DG both (eqv A DW W2).
Proof. exact (snd (checks_sound name T 60 DG both (eqv A DW W2) both_ok)). Qed.
