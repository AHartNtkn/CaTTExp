(* Syntactic equality, as a program. It is used by the checker of the tests and by the notation that writes the records of a
   signature. No rule uses it. *)
From CaTTExp.Kernel Require Export Syntax.

Fixpoint leqb {A} (e : A -> A -> bool) (l m : list A) : bool := match l, m with [], [] => true | a :: l, b :: m => e a b && leqb e l m | _, _ => false end.
Definition oeqb {A} (e : A -> A -> bool) (a b : option A) : bool := match a, b with None, None => true | Some a, Some b => e a b | _, _ => false end.
Definition peqb {A} (e : A -> A -> bool) (a b : A * A) := e (fst a) (fst b) && e (snd a) (snd b).
Definition eqk (a b : kind) := match a, b with To, To | Eq, Eq => true | _, _ => false end.
Scheme Equality for dir. Scheme Equality for side. Scheme Equality for sign.
Section Eqb.
Local Notation "a && b" := (if a then b else false).
Fixpoint eqty (A B : ty) {struct A} : bool := match A, B with
  | star, star => true | maps Xs Z, maps Ys W => leqb eqtm Xs Ys && eqtm Z W
  | cell k g A t u, cell k' g' A' t' u' => eqk k k' && (g =? g') && eqty A A' && eqtm t t' && eqtm u u' | _, _ => false end
with eqtm (t u : tm) {struct t} : bool := match t, u with
  | var n, var m => n =? m
  | coh D A s, coh D' A' s' => leqb eqtm s s' && eqty A A' && leqb eqty D D'
  | op h s, op h' s' => (h =? h') && leqb eqtm s s'
  | con M C p e, con M' C' p' e' => eq_motive M M' && eqty C C' && eqtm p p' && leqb eqtm e e'
  | conb M C p, conb M' C' p' => eq_motive M M' && eqty C C' && eqtm p p'
  | inv b g A x y t s u l r, inv b' g' A' x' y' t' s' u' l' r' => eqb b b' && (g =? g') && eqty A A' && eqtm x x' && eqtm y y' && eqtm t t' && eqtm s s' && eqtm u u' && eqtm l l' && eqtm r r'
  | gen P i, gen Q j => (i =? j) && eqsg P Q
  | lft P s i, lft Q s' j => (i =? j) && eqsg P Q && leqb eqtm s s'
  | arr Xs Ys A bs p q r i, arr Xs' Ys' A' bs' p' q' r' i' => (i =? i') && leqb eqtm Xs Xs' && leqb eqtm Ys Ys' && eqtm A A' &&
      leqb (fun a b => eqtm (fst a) (fst b) && eqtm (snd a) (snd b)) bs bs' && eqtm p p' && eqtm q q' && eqtm r r'
  | res b A C Ws t i, res b' A' C' Ws' t' i' => eqb b b' && (i =? i') && eqtm A A' && eqtm C C' && leqb eqtm Ws Ws' && eqtm t t'
  | _, _ => false end
with eqtel (E F : tel) {struct E} : bool := match E, F with
  | ePt b g A u, ePt b' g' A' u' => eqb b b' && (g =? g') && eqty A A' && eqtm u u'
  | eLift P s, eLift Q s' | eMor P s, eMor Q s' => eqsg P Q && leqb eqtm s s'
  | eArr Xs Ys A bs p q r, eArr Xs' Ys' A' bs' p' q' r' => leqb eqtm Xs Xs' && leqb eqtm Ys Ys' && eqtm A A' &&
      leqb (fun a b => eqtm (fst a) (fst b) && eqtm (snd a) (snd b)) bs bs' && eqtm p p' && eqtm q q' && eqtm r r'
  | eRes b A C Ws t, eRes b' A' C' Ws' t' => eqb b b' && eqtm A A' && eqtm C C' && leqb eqtm Ws Ws' && eqtm t t'
  | _, _ => false end
with eqsg (P Q : sg) {struct P} : bool := match P, Q with Sg d es, Sg d' es' => dir_beq d d' && leqb eqentry es es' end
with eqentry (e f : entry) {struct e} : bool := match e, f with
  | carrier, carrier => true | proj B, proj B' => eqtm B B'
  | el v s, el v' s' => sign_beq v v' && side_beq s s'
  | field A r, field A' r' => eqty A A' && leqb (oeqb Nat.eqb) r r' | over w, over w' => eqtm w w'
  | over_value w r, over_value w' r'
  | over_value_first w r, over_value_first w' r' => eqvalue w w' && oeqb Nat.eqb r r'
  | over_cell w c i r, over_cell w' c' i' r' => eqtm w w' && eqtm c c' && leqb eqtm i i' && oeqb Nat.eqb r r'
  | star_cell k F G r bs, star_cell k' F' G' r' bs' => eqk k k' && eqvalue F F' && eqvalue G G' && oeqb Nat.eqb r r' &&
      leqb (fun a b => eqtm (fst a) (fst b) && eqtm (snd a) (snd b)) bs bs'
  | over_cell_first w r, over_cell_first w' r' => eqtm w w' && oeqb Nat.eqb r r'
  | star_cell_first F G r bs, star_cell_first F' G' r' bs' => eqvalue F F' && eqvalue G G' && oeqb Nat.eqb r r' &&
      leqb (fun a b => eqtm (fst a) (fst b) && eqtm (snd a) (snd b)) bs bs'
  | _, _ => false end
with eqvalue (w w' : value) {struct w} : bool := match w, w' with
  | pulled X t N F, pulled X' t' N' F' => eqtm X X' && eqtm t t' && eqtm N N' && eqfam F F' | itself N F, itself N' F' => eqtm N N' && eqfam F F'
  | structure Z P, structure Z' P' => eqtm Z Z' && eqsg P P' | _, _ => false end
with eqfam (F F' : family) {struct F} : bool := match F, F' with Fam v s G, Fam v' s' G' => sign_beq v v' && side_beq s s' && leqb eqtm G G' | Val w, Val w' => eqvalue w w' | _, _ => false end
with eq_motive (M M' : contraction_motive) {struct M} : bool := match M, M' with
  | ordinary_motive E, ordinary_motive E' => eqtel E E'
  | family_motive P sigma sources variance F G, family_motive P' sigma' sources' variance' F' G' =>
      eqsg P P' && leqb eqtm sigma sigma' && leqb eqtm sources sources' &&
      oeqb (fun '(v, s) '(v', s') => sign_beq v v' && side_beq s s') variance variance' &&
      eq_motive_value F F' && eq_motive_value G G'
  | _, _ => false
  end
with eq_motive_value (w w' : motive_value) {struct w} : bool := match w, w' with
  | motive_direct w, motive_direct w' => eqvalue w w'
  | motive_after w f, motive_after w' f' => eqvalue w w' && eqtm f f'
  | _, _ => false
  end.
End Eqb.
