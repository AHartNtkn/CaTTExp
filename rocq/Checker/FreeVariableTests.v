(* Inspect the free variables that the syntax traversal can change. Coherence
   declarations and result types have their own variables. Only their
   arguments use ambient variables. *)
From CaTTExp.Kernel Require Import Syntax.

Definition under_variable_test m (test : nat -> bool) n :=
  if n <? m then true else test (n - m).

Local Notation "a && b" := (if a then b else false).

Fixpoint test_ty_variables (test : nat -> bool) (A : ty) : bool :=
  match A with
  | star => true
  | maps Xs Z => forallb (test_tm_variables test) Xs && test_tm_variables test Z
  | cell _ _ B t u =>
      test_ty_variables test B && test_tm_variables test t && test_tm_variables test u
  end
with test_tm_variables (test : nat -> bool) (t : tm) : bool :=
  let tm := test_tm_variables test in
  let args := forallb tm in
  let faces := forallb (fun ab => tm (fst ab) && tm (snd ab)) in
  match t with
  | var n => test n
  | coh _ _ s | op _ s => args s
  | con M C p e =>
      test_motive_variables test M &&
      test_ty_variables (under_variable_test (tel_size (motive_tel M)) test) C &&
      tm p && args e
  | conb M C p =>
      test_motive_variables test M &&
      test_ty_variables (under_variable_test (tel_size (motive_tel M)) test) C && tm p
  | inv _ _ A x y u s s' l r =>
      test_ty_variables test A && tm x && tm y && tm u && tm s && tm s' && tm l && tm r
  | gen P _ => test_sg_variables test P
  | lft P s _ => test_sg_variables test P && args s
  | arr Xs Ys A bs p q r _ => args Xs && args Ys && tm A && faces bs && tm p && tm q && tm r
  | res _ A C Ws u _ => tm A && tm C && args Ws && tm u
  end
with test_tel_variables (test : nat -> bool) (E : tel) : bool :=
  let tm := test_tm_variables test in
  let args := forallb tm in
  let faces := forallb (fun ab => tm (fst ab) && tm (snd ab)) in
  match E with
  | ePt _ _ A u => test_ty_variables test A && tm u
  | eLift P s | eMor P s => test_sg_variables test P && args s
  | eArr Xs Ys A bs p q r => args Xs && args Ys && tm A && faces bs && tm p && tm q && tm r
  | eRes _ A C Ws u => tm A && tm C && args Ws && tm u
  end
with test_sg_variables (test : nat -> bool) (P : sg) : bool :=
  match P with
  | Sg _ es =>
      (fix go (es : list entry) : bool :=
        match es with
        | [] => true
        | e :: rest =>
            test_entry_variables (under_variable_test (total entry_size rest) test) e &&
            go rest
        end) es
  end
with test_entry_variables (test : nat -> bool) (e : entry) : bool :=
  let tm := test_tm_variables test in
  let wv := test_value_variables test in
  let faces := forallb (fun ab => tm (fst ab) && tm (snd ab)) in
  match e with
  | carrier | el _ _ => true
  | proj B | over B | over_cell_first B _ => tm B
  | field A _ => test_ty_variables test A
  | over_value w _ | over_value_first w _ => wv w
  | over_cell w c i _ => tm w && tm c && forallb tm i
  | star_cell _ F G _ bs | star_cell_first F G _ bs => wv F && wv G && faces bs
  end
with test_value_variables (test : nat -> bool) (w : value) : bool :=
  match w with
  | pulled X t N F =>
      test_tm_variables test X && test_tm_variables test t && test_tm_variables test N &&
      test_family_variables test F
  | itself N F => test_tm_variables test N && test_family_variables test F
  | structure Z P => test_tm_variables test Z && test_sg_variables test P
  end
with test_family_variables (test : nat -> bool) (F : family) : bool :=
  match F with
  | Fam _ _ G => forallb (test_tm_variables test) G
  | Val w => test_value_variables test w
  end
with test_motive_variables (test : nat -> bool) (M : contraction_motive) : bool :=
  match M with
  | ordinary_motive E => test_tel_variables test E
  | family_motive P sigma sources _ F G =>
      let under := under_variable_test (tel_size (eMor P sigma)) test in
      test_sg_variables test P && forallb (test_tm_variables test) sigma &&
      forallb (test_tm_variables under) sources &&
      test_motive_value_variables under F && test_motive_value_variables under G
  end
with test_motive_value_variables (test : nat -> bool) (w : motive_value) : bool :=
  match w with
  | motive_direct w => test_value_variables test w
  | motive_after w t => test_value_variables test w && test_tm_variables test t
  end.

Definition fast_over_last k t :=
  if k =? 0 then true else test_tm_variables (fun n => k <=? n) t.
