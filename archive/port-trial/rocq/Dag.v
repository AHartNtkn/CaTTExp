(* The sharing-aware checker: Dag/{Table,Unfold,Check,QEq,Run}.agda *)
From Stdlib Require Import Uint63 PArray NArith ZArith List Bool.
From CaTT Require Import Syntax Typing Check.
Import ListNotations.

Inductive rty := rstar | rarr (A : rty) (s t : int).
Inductive item := V (i : int) | C (h : int) (l : list int) | E | X (c : int) (A : rty) | H (c : int) (A : rty).

(* Pure CaTT: no constants. *)
Definition none : Sig.
  refine {| sK := Empty_set; keqb := fun _ _ => true; kty := fun k => match k with end; kvalid := fun _ => true |}.
  intros [].
Defined.
Abbreviation tm := (tm none). Abbreviation ty := (ty none). Abbreviation ctx := (ctx none). Abbreviation sub := (sub none).

Definition nid (i : int) : N := Z.to_N (to_Z i).
Open Scope uint63_scope.

(* Memo tables: a tree storing each entry with its key. *)
Inductive trie := Lf | Nd (k v : int) (l r : trie).
Fixpoint tget t k p := match t with Lf => None | Nd k' v l r =>
  if k =? k' then Some v else if is_even p then tget l k (p >> 1) else tget r k (p >> 1) end.
Fixpoint tset t k v p := match t with Lf => Nd k v Lf Lf | Nd k' v' l r =>
  if k =? k' then Nd k v l r else if is_even p then Nd k' v' (tset l k v (p >> 1)) r
  else Nd k' v' l (tset r k v (p >> 1)) end.

Fixpoint eqR A B := match A, B with
  | rstar, rstar => true | rarr A s t, rarr B u v => (s =? u) && (t =? v) && eqR A B | _, _ => false end.
Fixpoint belowR k A := match A with rstar => true | rarr A s t => belowR k A && (s <? k) && (t <? k) end.
Definition dec k it := match it with
  | V _ | E => true | C h l => (h <? k) && forallb (fun a => a <? k) l
  | X c A | H c A => (c <? k) && belowR k A end.

Section Unfold.
Variable R : int -> option item.
Section Tyof.
  Variable g : int -> tm.
  Fixpoint tyof A : ty := match A with rstar => star | rarr A s t => arr (tyof A) (g s) (g t) end.
  Fixpoint subof l : sub := match l with [] => snil | a :: l => scons (subof l) (g a) end.
End Tyof.
Fixpoint tmU (f : nat) (n : int) : tm := match f with O => var 0 | S f =>
  match R n with
  | Some (V i) => var (nid i)
  | Some (C h l) => match R h with
      | Some (H c A) => coh (ctxU f c) (tyof (tmU f) A) (subof (tmU f) l) | _ => var 0 end
  | _ => var 0 end end
with ctxU (f : nat) (c : int) : ctx := match f with O => emp | S f =>
  match R c with Some (X c A) => ext (ctxU f c) (tyof (tmU f) A) | _ => emp end end.
End Unfold.

Fixpoint merge (l r : list N) : list N := match l with [] => r | x :: l' =>
  (fix go r := match r with [] => l | y :: r' =>
     match N.compare x y with Lt => x :: merge l' r | Gt => y :: go r' | Eq => x :: merge l' r' end end) r end.
Fixpoint eql (l r : list N) := match l, r with
  | [], [] => true | x :: l, y :: r => N.eqb x y && eql l r | _, _ => false end.
Definition sideF (D : ctx) us ut :=
  (seteq us (vars D) && seteq ut (vars D)) || (seteq us (bdm D) && seteq ut (bdp D)).

Section Check.
Variables (R : int -> option item) (J : int -> int -> option rty) (F : int -> option (list N)) (FU : nat).
Definition isHead h := match R h with Some (H _ _) => true | _ => false end.
Definition isCtx c := match R c with Some E | Some (X _ _) => true | _ => false end.
Definition isE c := match R c with Some E => true | _ => false end.

(* inst f s m M: the term s, instantiated by sigma, is m. *)
Section Inst.
  Variable sigma : trie.
  Section L. Variable g : int -> int -> trie -> option trie.
  Fixpoint instL l l' M := match l, l' with
    | [], [] => Some M
    | a :: l, a' :: l' => match g a a' M with Some M => instL l l' M | None => None end
    | _, _ => None end.
  Fixpoint instR A A' M := match A, A' with
    | rstar, rstar => Some M
    | rarr A s t, rarr A' s' t' => match instR A A' M with None => None | Some M =>
        match g s s' M with None => None | Some M => g t t' M end end
    | _, _ => None end.
  End L.
  Fixpoint inst (f : nat) s m M := match f with O => None | S f => match R s with
    | Some (V i) => match tget sigma i i with Some m' => if m' =? m then Some M else None | None => None end
    | Some (C h l) => match tget M s s with
        | Some m' => if m' =? m then Some M else None
        | None => match R m with Some (C h' l') => if h =? h' then
            match instL (inst f) l l' M with Some M => Some (tset M s m s) | None => None end
            else None | _ => None end end
    | _ => None end end.
  Definition instOK B A := match instR (inst FU) B A Lf with Some _ => true | None => false end.
End Inst.

(* The arguments l (last first) fit the context ch; returns their number and trie. *)
Fixpoint args c ch l : option (int * trie) := match l with
  | [] => if isE ch then Some (0, Lf) else None
  | a :: l => match R ch with Some (X ch' B) => match args c ch' l with
      | Some (L, sg) => match J c a with
          | Some A => if (L <? L + 1) && instOK sg B A then Some (L + 1, tset sg L a L) else None
          | None => None end | None => None end | _ => None end end.

(* Length of the context c, and the type of its level i. *)
Fixpoint vty (f : nat) c i : option (int * option rty) := match f with O => None | S f =>
  match R c with Some E => Some (0, None)
  | Some (X c' B) => match vty f c' i with
      | Some (L, r) => if L <? L + 1 then Some (L + 1, if i =? L then Some B else r) else None
      | None => None end
  | _ => None end end.

Definition claimOK c n A := match R n with
  | Some (V i) => match vty FU c i with Some (_, Some B) => eqR B A | _ => false end
  | Some (C h l) => match R h with
      | Some (H ch B) => match args c ch l with Some (_, sg) => instOK sg B A | None => false end
      | _ => false end
  | _ => false end.
Definition claimed c n A := match J c n with Some B => eqR B A | None => false end.
Fixpoint tyOK c A := match A with rstar => true | rarr A s t => tyOK c A && claimed c s A && claimed c t A end.

Fixpoint mergeF l := match l with [] => Some [] | a :: l =>
  match F a, mergeF l with Some x, Some y => Some (merge x y) | _, _ => None end end.
Definition fOK n xs := match R n with
  | Some (V i) => eql xs [nid i]
  | Some (C h l) => match mergeF l with Some ys => eql xs ys | None => false end
  | _ => false end.
Fixpoint fvR A := match A with rstar => Some [] | rarr A s t =>
  match fvR A, F s, F t with Some a, Some x, Some y => Some (merge a (merge x y)) | _, _, _ => None end end.
Definition sideD D A s t := match fvR A, F s, F t with
  | Some a, Some x, Some y => sideF D (merge x a) (merge y a) | _, _, _ => false end.

Definition itemOK k it := dec k it && match it with
  | C h _ => isHead h
  | X c A => isCtx c && tyOK c A
  | H c rstar => false
  | H c (rarr A s t) => isCtx c && tyOK c (rarr A s t) &&
      let D := ctxU R FU c in checkPs none D && sideD D A s t
  | _ => true end.
End Check.

(* Comparison of a query table with the certificate, by ids. *)
Section QEq.
Variables (Q R : int -> option item).
Definition memo := (trie * trie)%type.
Section Eqs. Variable g : int -> int -> memo -> option memo.
Fixpoint eqs l r M := match l, r with
  | [], [] => Some M | a :: l, b :: r => match g a b M with Some M => eqs l r M | None => None end
  | _, _ => None end.
Fixpoint eqRT A B M := match A, B with
  | rstar, rstar => Some M
  | rarr A s t, rarr B u v => match eqRT A B M with None => None | Some M =>
      match g s u M with None => None | Some M => g t v M end end
  | _, _ => None end.
End Eqs.
Fixpoint eqT (f : nat) q c (M : memo) {struct f} : option memo := match f with O => None | S f =>
  match tget (fst M) q q with Some c' => if c' =? c then Some M else None | None =>
  match Q q, R c with
  | Some (V i), Some (V j) => if i =? j then Some (tset (fst M) q c q, snd M) else None
  | Some (C h l), Some (C h' l') => match Q h, R h' with
      | Some (H k A), Some (H k' B) => match eqC f k k' M with None => None | Some M =>
          match eqRT (eqT f) A B M with None => None | Some M =>
          match eqs (eqT f) l l' M with None => None | Some M =>
            Some (tset (fst M) q c q, snd M) end end end
      | _, _ => None end
  | _, _ => None end end end
with eqC (f : nat) q c (M : memo) {struct f} : option memo := match f with O => None | S f =>
  match tget (snd M) q q with Some c' => if c' =? c then Some M else None | None =>
  match Q q, R c with
  | Some E, Some E => Some (fst M, tset (snd M) q c q)
  | Some (X k A), Some (X k' B) => match eqC f k k' M with None => None | Some M =>
      match eqRT (eqT f) A B M with None => None | Some M => Some (fst M, tset (snd M) q c q) end end
  | _, _ => None end end end.
Definition qeqOK f qg g qA A := match eqC f qg g (Lf, Lf) with None => false | Some M =>
  match eqRT (eqT f) qA A M with Some _ => true | None => false end end.
End QEq.

(* Tables as arrays. Everything above only sees them through these lookups. *)
Definition at_ {A} (size : int) (a : array (option A)) k := if k <? size then get a k else None.
Fixpoint assoc c (l : list (int * rty)) := match l with [] => None | (c', A) :: l => if c' =? c then Some A else assoc c l end.
Definition atJ size a c n := if n <? size then assoc c (get a n) else None.
Fixpoint upto (p : int -> bool) (f : nat) i := match f with O => true | S f => if p i then upto p f (i + 1) else false end.
Definition fuel size := S (N.to_nat (nid size)).

Record table := { tsize : int; titems : array (option item); tJ : array (list (int * rty)); tF : array (option (list N)) }.
Definition tR t := at_ (tsize t) (titems t).
Definition tabOK t :=
  let R := tR t in let J := atJ (tsize t) (tJ t) in let F := at_ (tsize t) (tF t) in let fu := fuel (tsize t) in
  upto (fun k => match R k with None => true | Some it => itemOK R J F fu k it end
        && forallb (fun p => claimOK R J fu (fst p) k (snd p)) (get (tJ t) k)
        && match F k with None => true | Some xs => fOK R F k xs end) fu 0.
Definition decOK t := upto (fun k => match tR t k with None => true | Some it => dec k it end) (fuel (tsize t)) 0.
Definition certOK t q g n A qg qA :=
  isCtx (tR t) g && match atJ (tsize t) (tJ t) g n with Some B => eqR B A | None => false end
  && decOK q && qeqOK (tR q) (tR t) (fuel (tsize t)) qg g qA A && tabOK t.
Definition tctx t c := ctxU (tR t) (fuel (tsize t)) c.
Definition tty t A := tyof (tmU (tR t) (fuel (tsize t))) A.
