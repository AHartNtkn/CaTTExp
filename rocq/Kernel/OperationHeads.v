(* The least strict upper bound on the operation identifiers in raw syntax and judgments (§10). *)
From CaTTExp.Kernel Require Import Rules.

Definition list_head_bound {X : Type} (bound : X -> nat) : list X -> nat :=
  fold_right (fun x n => Nat.max (bound x) n) 0.

Fixpoint type_head_bound (A : ty) : nat :=
  match A with
  | star => 0
  | maps Xs Z => Nat.max (list_head_bound term_head_bound Xs) (term_head_bound Z)
  | cell _ _ A t u => Nat.max (type_head_bound A) (Nat.max (term_head_bound t) (term_head_bound u))
  end
with term_head_bound (t : tm) : nat :=
  let args := list_head_bound term_head_bound in
  let faces := list_head_bound (fun p : tm * tm => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) in
  match t with
  | var _ => 0
  | coh D A s => Nat.max (list_head_bound type_head_bound D) (Nat.max (type_head_bound A) (args s))
  | op h s => Nat.max (S h) (args s)
  | con M C p s => Nat.max (motive_head_bound M) (Nat.max (type_head_bound C) (Nat.max (term_head_bound p) (args s)))
  | conb M C p => Nat.max (motive_head_bound M) (Nat.max (type_head_bound C) (term_head_bound p))
  | inv _ _ A x y t s s' l r => Nat.max (type_head_bound A) (args [x; y; t; s; s'; l; r])
  | gen P _ => signature_head_bound P
  | lft P s _ => Nat.max (signature_head_bound P) (args s)
  | arr Xs Ys A bs p q r _ => Nat.max (args Xs) (Nat.max (args Ys) (Nat.max (faces bs) (args [A; p; q; r])))
  | res _ A C Ws t _ => Nat.max (args Ws) (args [A; C; t])
  end
with telescope_head_bound (E : tel) : nat :=
  let args := list_head_bound term_head_bound in
  match E with
  | ePt _ _ A u => Nat.max (type_head_bound A) (term_head_bound u)
  | eLift P s | eMor P s => Nat.max (signature_head_bound P) (args s)
  | eArr Xs Ys A bs p q r =>
      let faces := list_head_bound (fun p : tm * tm => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) in
      Nat.max (args Xs) (Nat.max (args Ys) (Nat.max (faces bs) (args [A; p; q; r])))
  | eRes _ A C Ws t => Nat.max (args Ws) (args [A; C; t])
  end
with signature_head_bound (P : sg) : nat :=
  match P with Sg _ es => list_head_bound entry_head_bound es end
with entry_head_bound (e : entry) : nat :=
  let faces := list_head_bound (fun p : tm * tm => Nat.max (term_head_bound (fst p)) (term_head_bound (snd p))) in
  match e with
  | carrier | el _ _ => 0
  | proj B | over B | over_cell_first B _ => term_head_bound B
  | field A _ => type_head_bound A
  | over_value w _ | over_value_first w _ => value_head_bound w
  | over_cell w c i _ => list_head_bound term_head_bound (w :: c :: i)
  | star_cell _ F G _ bs | star_cell_first F G _ bs =>
      Nat.max (value_head_bound F) (Nat.max (value_head_bound G) (faces bs))
  end
with value_head_bound (w : value) : nat :=
  match w with
  | pulled X t N F => Nat.max (list_head_bound term_head_bound [X; t; N]) (family_head_bound F)
  | itself N F => Nat.max (term_head_bound N) (family_head_bound F)
  | structure Z P => Nat.max (term_head_bound Z) (signature_head_bound P)
  end
with family_head_bound (F : family) : nat :=
  match F with
  | Fam _ _ G => list_head_bound term_head_bound G
  | Val w => value_head_bound w
  end
with motive_head_bound (M : contraction_motive) : nat :=
  match M with
  | ordinary_motive E => telescope_head_bound E
  | family_motive P sigma sources _ F G =>
      Nat.max (signature_head_bound P)
        (Nat.max (list_head_bound term_head_bound sigma)
          (Nat.max (list_head_bound term_head_bound sources)
            (Nat.max (motive_value_head_bound F) (motive_value_head_bound G))))
  end
with motive_value_head_bound (w : motive_value) : nat :=
  match w with
  | motive_direct w => value_head_bound w
  | motive_after w f => Nat.max (value_head_bound w) (term_head_bound f)
  end.

Definition context_head_bound := list_head_bound type_head_bound.
Definition args_head_bound := list_head_bound term_head_bound.

Definition side_condition_operation_head_bound (s : side_condition) : nat :=
  match s with
  | s_gap _ _ A | s_cells A | s_maps A => type_head_bound A
  | s_coherent D A => Nat.max (context_head_bound D) (type_head_bound A)
  | s_signature P | s_any P => signature_head_bound P
  end.

Definition natural_data_operation_head_bound (D : natural_data) : nat :=
  match D with
  | no_families => 0
  | displayed_families sources _ F G => Nat.max (args_head_bound sources)
      (Nat.max (motive_value_head_bound F) (motive_value_head_bound G))
  end.

Definition judgment_operation_head_bound (J : judgment) : nat :=
  match J with
  | j_ctx Γ => context_head_bound Γ
  | j_ty Γ A => Nat.max (context_head_bound Γ) (type_head_bound A)
  | j_tm Γ t A => Nat.max (context_head_bound Γ) (Nat.max (term_head_bound t) (type_head_bound A))
  | j_args Γ s Δ | j_sub Γ s Δ => Nat.max (context_head_bound Γ) (Nat.max (args_head_bound s) (context_head_bound Δ))
  | j_side s => side_condition_operation_head_bound s
  | j_natural Γ P C D => Nat.max (context_head_bound Γ)
      (Nat.max (signature_head_bound P) (Nat.max (type_head_bound C) (natural_data_operation_head_bound D)))
  end.
