(* Scope for Defs 1–2 (spec/kernel-summary.md §1). A depth counts the available de Bruijn indices. *)
From CaTTExp.Kernel Require Import Syntax.

Fixpoint scoped_all {X} (P : X -> Prop) (xs : list X) : Prop := match xs with
  | [] => True
  | x :: xs => P x /\ scoped_all P xs
  end.

(* An entry sees the ambient variables and those bound by the earlier entries to its right. *)
Fixpoint scoped_bindings {X} (width : list X -> nat) (scope : nat -> X -> Prop)
    (n : nat) (xs : list X) : Prop := match xs with
  | [] => True
  | x :: xs => scope (width xs + n) x /\ scoped_bindings width scope n xs
  end.

Definition scoped_faces (scope : nat -> tm -> Prop) n :=
  scoped_all (fun '(t, u) => scope n t /\ scope n u).

Fixpoint scoped_ty (n : nat) (A : ty) {struct A} : Prop := match A with
  | star => True
  | maps Xs Z => scoped_all (scoped_tm n) Xs /\ scoped_tm n Z
  | cell _ _ A t u => scoped_ty n A /\ scoped_tm n t /\ scoped_tm n u
  end
with scoped_tm (n : nat) (t : tm) {struct t} : Prop := match t with
  | var i => i < n
  | coh D A s => scoped_bindings (@length ty) scoped_ty 0 D /\ scoped_ty (length D) A /\ scoped_all (scoped_tm n) s
  | op _ s => scoped_all (scoped_tm n) s
  | con M C p e => scoped_motive n M /\ scoped_ty (tel_size (motive_tel M) + n) C /\ scoped_tm n p /\ scoped_all (scoped_tm n) e
  | conb M C p => scoped_motive n M /\ scoped_ty (tel_size (motive_tel M) + n) C /\ scoped_tm n p
  | inv _ _ A x y t s s' l r => scoped_ty n A /\ scoped_tm n x /\ scoped_tm n y /\ scoped_tm n t /\
      scoped_tm n s /\ scoped_tm n s' /\ scoped_tm n l /\ scoped_tm n r
  | gen P _ => scoped_sg n P
  | lft P s _ => scoped_sg n P /\ scoped_all (scoped_tm n) s
  | arr Xs Ys A bs p q r _ => scoped_all (scoped_tm n) Xs /\ scoped_all (scoped_tm n) Ys /\ scoped_tm n A /\
      scoped_faces scoped_tm n bs /\ scoped_tm n p /\ scoped_tm n q /\ scoped_tm n r
  | res _ A C Ws t _ => scoped_tm n A /\ scoped_tm n C /\ scoped_all (scoped_tm n) Ws /\ scoped_tm n t
  end
with scoped_tel (n : nat) (E : tel) {struct E} : Prop := match E with
  | ePt _ _ A u => scoped_ty n A /\ scoped_tm n u
  | eLift P s | eMor P s => scoped_sg n P /\ scoped_all (scoped_tm n) s
  | eArr Xs Ys A bs p q r => scoped_all (scoped_tm n) Xs /\ scoped_all (scoped_tm n) Ys /\ scoped_tm n A /\
      scoped_faces scoped_tm n bs /\ scoped_tm n p /\ scoped_tm n q /\ scoped_tm n r
  | eRes _ A C Ws t => scoped_tm n A /\ scoped_tm n C /\ scoped_all (scoped_tm n) Ws /\ scoped_tm n t
  end
with scoped_sg (n : nat) (P : sg) {struct P} : Prop := match P with
  | Sg _ es => scoped_bindings (total entry_size) scoped_entry n es
  end
with scoped_entry (n : nat) (e : entry) {struct e} : Prop := match e with
  | carrier | el _ _ => True
  | proj B => scoped_tm n B
  | field A _ => scoped_ty n A
  | over w => scoped_tm n w
  | over_value w _ | over_value_first w _ => scoped_value n w
  | over_cell_first w _ => scoped_tm n w
  | over_cell w c i _ => scoped_tm n w /\ scoped_tm n c /\ scoped_all (scoped_tm n) i
  | star_cell _ F G _ bs | star_cell_first F G _ bs => scoped_value n F /\ scoped_value n G /\ scoped_faces scoped_tm n bs
  end
with scoped_value (n : nat) (w : value) {struct w} : Prop := match w with
  | pulled X t N F => scoped_tm n X /\ scoped_tm n t /\ scoped_tm n N /\ scoped_fam n F
  | itself N F => scoped_tm n N /\ scoped_fam n F
  | structure Z P => scoped_tm n Z /\ scoped_sg n P
  end
with scoped_fam (n : nat) (F : family) {struct F} : Prop := match F with
  | Fam _ _ G => scoped_all (scoped_tm n) G
  | Val w => scoped_value n w
  end
with scoped_motive (n : nat) (M : contraction_motive) {struct M} : Prop := match M with
  | ordinary_motive E => scoped_tel n E
  | family_motive P sigma sources _ F G =>
      let under := tel_size (eMor P sigma) + n in
      scoped_sg n P /\ scoped_all (scoped_tm n) sigma /\ scoped_all (scoped_tm under) sources /\
      scoped_motive_value under F /\ scoped_motive_value under G
  end
with scoped_motive_value (n : nat) (w : motive_value) {struct w} : Prop := match w with
  | motive_direct w => scoped_value n w
  | motive_after w f => scoped_value n w /\ scoped_tm n f
  end.

Definition scoped_ctx := scoped_bindings (@length ty) scoped_ty.
Definition scoped_args n := scoped_all (scoped_tm n).
