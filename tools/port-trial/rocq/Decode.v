(* Certificates as strings. Untrusted for the certificate, defines the query. *)
From Stdlib Require Import Uint63 PArray PrimString NArith List Bool.
From CaTT Require Import Dag.
Import ListNotations.
Open Scope uint63_scope.

(* Base-32 numbers, most significant digit first; codes 93..124 continue, 48..79 end a
   number. Read from the end of the string, so the list comes out in order. *)
Fixpoint digs (f : nat) (s : string) i (st : bool) cur sh (acc : list int) := match f with O => acc | S f =>
  if i =? 0 then (if st then cur :: acc else acc) else
  let c := PrimString.get s (i - 1) in
  if c <? 80 then digs f s (i - 1) true (c - 48) 5 (if st then cur :: acc else acc)
  else digs f s (i - 1) true (cur lor ((c - 93) << sh)) (sh + 5) acc end.
Definition F1M : nat := N.to_nat 1048577.
Definition nums (l : list string) : list int :=
  let f := F1M in List.fold_right (fun s acc => digs f s (PrimString.length s) false 0 0 acc) [] l.

Fixpoint takeN (f : nat) n (l : list int) acc := match f, l with
  | S f, x :: l' => if n =? 0 then (rev' acc, l) else takeN f (n - 1) l' (x :: acc) | _, _ => (rev' acc, l) end.
Fixpoint takeT (f : nat) d A (l : list int) := match f, l with
  | S f, s :: t :: l' => if d =? 0 then (A, l) else takeT f (d - 1) (rarr A s t) l' | _, _ => (A, l) end.
Definition ty_ f l := match l with d :: l => takeT f d rstar l | [] => (rstar, []) end.
Definition item_ f (l : list int) : option item * list int := match l with
  | t :: l => if t =? 1 then match l with h :: n :: l => let (a, l) := takeN f n l [] in (Some (C h a), l) | _ => (None, []) end
      else if t =? 0 then match l with i :: l => (Some (V i), l) | _ => (None, []) end
      else if t =? 2 then (Some E, l)
      else match l with c :: l => let (A, l) := ty_ f l in (Some (if t =? 3 then X c A else H c A), l) | _ => (None, []) end
  | [] => (None, []) end.
Fixpoint claims_ (f : nat) n (l : list int) acc := match f, l with
  | S f', c :: l' => if n =? 0 then (acc, l) else let (A, l) := ty_ F1M l' in claims_ f' (n - 1) l ((c, A) :: acc) | _, _ => (acc, l) end.
Fixpoint fill {A} (p : list int -> A * list int) (f : nat) size i l (a : array A) := match f with
  | O => a | S f => if i <? size then let (x, l) := p l in fill p f size (i + 1) l (PArray.set a i x) else a end.

Definition items_ f size ss := fill (item_ f) f size 0 (nums ss) (PArray.make size None).
Definition table_ size its js fs : table :=
  let f := fuel size in
  {| tsize := size; titems := items_ f size its;
     tJ := fill (fun l => match l with n :: l => claims_ f n l [] | [] => ([], []) end) f size 0 (nums js) (PArray.make size []);
     tF := fill (fun l => match l with n :: l => if n =? 0 then (None, l) else
              let (x, l) := takeN f (n - 1) l [] in (Some (map nid x), l) | [] => (None, []) end)
            f size 0 (nums fs) (PArray.make size None) |}.
Definition qtable_ size its := {| tsize := size; titems := items_ (fuel size) size its; tJ := PArray.make 0 []; tF := PArray.make 0 None |}.
Definition rty_ l := fst (ty_ F1M l).
Definition runCertQ size its js fs qsize qs g n A qg qA :=
  certOK (table_ size its js fs) (qtable_ qsize qs) g n (rty_ A) qg (rty_ qA).
