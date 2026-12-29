(* Boolean reflection of scope for finite syntax templates. *)
From CaTTExp.Kernel Require Import Syntax Scope.
From CaTTExp.Facts Require Import Substitution.

(* Computing in bool keeps the proof of each closed check small. *)
Local Fixpoint scope_bindings_b {A} (width : list A -> nat)
    (check : nat -> A -> bool) n xs := match xs with
  | [] => true
  | x :: xs => check (width xs + n) x && scope_bindings_b width check n xs
  end.
Local Definition scope_faces_b (check : nat -> tm -> bool) n :=
  forallb (fun '(t, u) => check n t && check n u).

Local Fixpoint sc_ty n A := match A with
  | star => true
  | maps Xs Z => forallb (sc_tm n) Xs && sc_tm n Z
  | cell _ _ A t u => sc_ty n A && sc_tm n t && sc_tm n u
  end
with sc_tm n t := match t with
  | var i => i <? n
  | coh D A s => scope_bindings_b (@length ty) sc_ty 0 D &&
      sc_ty (length D) A && forallb (sc_tm n) s
  | op _ s => forallb (sc_tm n) s
  | con M C p e => sc_motive n M && sc_ty (tel_size (motive_tel M) + n) C &&
      sc_tm n p && forallb (sc_tm n) e
  | conb M C p => sc_motive n M && sc_ty (tel_size (motive_tel M) + n) C && sc_tm n p
  | inv _ _ A x y t s s' l r => sc_ty n A && sc_tm n x && sc_tm n y &&
      sc_tm n t && sc_tm n s && sc_tm n s' && sc_tm n l && sc_tm n r
  | gen P _ => sc_sg n P
  | lft P s _ => sc_sg n P && forallb (sc_tm n) s
  | arr Xs Ys Z bs p q r _ => forallb (sc_tm n) Xs && forallb (sc_tm n) Ys &&
      sc_tm n Z && scope_faces_b sc_tm n bs && sc_tm n p && sc_tm n q && sc_tm n r
  | res _ A C Ws t _ => sc_tm n A && sc_tm n C && forallb (sc_tm n) Ws && sc_tm n t
  end
with sc_tel n E := match E with
  | ePt _ _ A u => sc_ty n A && sc_tm n u
  | eLift P s | eMor P s => sc_sg n P && forallb (sc_tm n) s
  | eArr Xs Ys Z bs p q r => forallb (sc_tm n) Xs && forallb (sc_tm n) Ys &&
      sc_tm n Z && scope_faces_b sc_tm n bs && sc_tm n p && sc_tm n q && sc_tm n r
  | eRes _ A C Ws t => sc_tm n A && sc_tm n C && forallb (sc_tm n) Ws && sc_tm n t
  end
with sc_sg n P := match P with
  | Sg _ es => scope_bindings_b (total entry_size) sc_entry n es
  end
with sc_entry n e := match e with
  | carrier | el _ _ => true
  | proj B => sc_tm n B
  | field A _ => sc_ty n A
  | over w | over_cell_first w _ => sc_tm n w
  | over_value w _ | over_value_first w _ => sc_value n w
  | over_cell w c i _ => sc_tm n w && sc_tm n c && forallb (sc_tm n) i
  | star_cell _ F G _ bs | star_cell_first F G _ bs =>
      sc_value n F && sc_value n G && scope_faces_b sc_tm n bs
  end
with sc_value n w := match w with
  | pulled X t N F => sc_tm n X && sc_tm n t && sc_tm n N && sc_fam n F
  | itself N F => sc_tm n N && sc_fam n F
  | structure Z P => sc_tm n Z && sc_sg n P
  end
with sc_fam n F := match F with
  | Fam _ _ G => forallb (sc_tm n) G
  | Val w => sc_value n w
  end
with sc_motive n M := match M with
  | ordinary_motive E => sc_tel n E
  | family_motive P sigma sources _ F G =>
      let under := tel_size (eMor P sigma) + n in
      sc_sg n P && forallb (sc_tm n) sigma && forallb (sc_tm under) sources &&
      sc_motive_value under F && sc_motive_value under G
  end
with sc_motive_value n w := match w with
  | motive_direct w => sc_value n w
  | motive_after w f => sc_value n w && sc_tm n f
  end.

Local Lemma scope_list_sound {A} (check : nat -> A -> bool) scope n xs :
  list_all A (fun x => forall d, check d x = true -> scope d x) xs ->
  forallb (check n) xs = true -> scoped_all (scope n) xs.
Proof.
  intros all. induction all; cbn [forallb scoped_all]; [intros; exact I|].
  rewrite andb_true_iff. intros [head tail]. auto.
Qed.

Local Lemma scope_faces_sound n bs :
  list_all (tm * tm)
    (prod_all tm (fun t => forall d, sc_tm d t = true -> scoped_tm d t)
              tm (fun u => forall d, sc_tm d u = true -> scoped_tm d u)) bs ->
  scope_faces_b sc_tm n bs = true -> scoped_faces scoped_tm n bs.
Proof.
  intros all. induction all as [|b both bs tail IH].
  - intros. exact I.
  - destruct both as [t t_scope u u_scope].
    cbn [scope_faces_b scoped_faces forallb scoped_all].
    rewrite !andb_true_iff. intros [[t_checked u_checked] rest]. auto.
Qed.

Local Lemma scope_bindings_sound {A} (width : list A -> nat) check scope n xs :
  list_all A (fun x => forall d, check d x = true -> scope d x) xs ->
  scope_bindings_b width check n xs = true -> scoped_bindings width scope n xs.
Proof.
  intros all. induction all; cbn [scope_bindings_b scoped_bindings]; [intros; exact I|].
  rewrite andb_true_iff. intros [head tail]. auto.
Qed.

Local Lemma syntax_scope_sound :
  (forall A n, sc_ty n A = true -> scoped_ty n A) /\
  (forall t n, sc_tm n t = true -> scoped_tm n t) /\
  (forall E n, sc_tel n E = true -> scoped_tel n E) /\
  (forall P n, sc_sg n P = true -> scoped_sg n P) /\
  (forall e n, sc_entry n e = true -> scoped_entry n e) /\
  (forall w n, sc_value n w = true -> scoped_value n w) /\
  (forall F n, sc_fam n F = true -> scoped_fam n F) /\
  (forall M n, sc_motive n M = true -> scoped_motive n M) /\
  (forall w n, sc_motive_value n w = true -> scoped_motive_value n w).
Proof.
  apply syntax_ind; intros;
    cbn [sc_ty sc_tm sc_tel sc_sg sc_entry sc_value sc_fam sc_motive sc_motive_value
      scoped_ty scoped_tm scoped_tel scoped_sg scoped_entry scoped_value scoped_fam scoped_motive scoped_motive_value] in *;
    repeat rewrite andb_true_iff in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; eauto using scope_list_sound, scope_faces_sound, scope_bindings_sound.
  now apply Nat.ltb_lt.
Qed.


Definition check_ty_scope := sc_ty.
Definition check_tm_scope := sc_tm.
Definition check_sg_scope := sc_sg.
Definition check_entry_scope := sc_entry.

Lemma check_ty_scope_sound A n : check_ty_scope n A = true -> scoped_ty n A.
Proof. exact (Logic.proj1 syntax_scope_sound A n). Qed.

Lemma check_tm_scope_sound t n : check_tm_scope n t = true -> scoped_tm n t.
Proof. exact (Logic.proj1 (Logic.proj2 syntax_scope_sound) t n). Qed.

Lemma check_sg_scope_sound P n : check_sg_scope n P = true -> scoped_sg n P.
Proof.
  destruct syntax_scope_sound as (_ & _ & _ & signature_scope & _).
  exact (signature_scope P n).
Qed.

Lemma check_entry_scope_sound e n : check_entry_scope n e = true -> scoped_entry n e.
Proof.
  destruct syntax_scope_sound as (_ & _ & _ & _ & entry_scope & _).
  exact (entry_scope e n).
Qed.
