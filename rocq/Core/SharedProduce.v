(* A producer of certificates for Core/Shared.v. It is not trusted and nothing is
   proved about it: what it writes is read by the checker. It runs the checker on
   the examples of the other files, and is the model for producers outside Rocq. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Definitions Core.Shared.
Import ListNotations.

Section Produce.
Context {K : Type} (same : K -> K -> bool).
Definition refs_eqb := fix go (xs ys : list ref) := match xs, ys with [], [] => true | x :: xs, y :: ys => Pos.eqb x y && go xs ys | _, _ => false end.
Definition part_eqb (p q : part) := match p, q with
  | p_ctx c l, p_ctx c' l' => Pos.eqb c c' && labels_eqb l l' | p_ty a, p_ty b | p_tm a, p_tm b => Pos.eqb a b | p_sub s, p_sub r => refs_eqb s r | _, _ => false end.
Definition parts_eqb := fix go (xs ys : list part) := match xs, ys with [], [] => true | x :: xs, y :: ys => part_eqb x y && go xs ys | _, _ => false end.
Definition row_eqb (r q : row_ K) := match r, q with
  | r_empty, r_empty | r_star, r_star => true | r_extend a b, r_extend c d | r_coh a b, r_coh c d => Pos.eqb a c && Pos.eqb b d
  | r_arr a t u, r_arr b x y | r_eqv a t u, r_eqv b x y => Pos.eqb a b && (Pos.eqb t x && Pos.eqb u y)
  | r_var i, r_var j => Nat.eqb i j | r_former k p, r_former l q => same k l && parts_eqb p q
  | r_app h s, r_app g r => Pos.eqb h g && refs_eqb s r | _, _ => false end.
Definition step_eqb (s r : step) := match s, r with
  | s_ctx a, s_ctx b | s_head a _, s_head b _ => Pos.eqb a b | s_ty a b, s_ty c d => Pos.eqb a c && Pos.eqb b d
  | s_tm a b c, s_tm d e f => Pos.eqb a d && (Pos.eqb b e && Pos.eqb c f) | _, _ => false end.
(* Rows and steps so far, the newest first, the number of the next row, and
   whether a check ran out of fuel (then the run is repeated with more) *)
Record made := { made_rows : list (row_ K * ref); next : ref; made_steps : list step; starved : bool }.
Definition M (A : Type) := made -> A * made.
Definition ret {A} (a : A) : M A := fun m => (a, m).
Definition bind {A B} (x : M A) (f : A -> M B) : M B := fun m => let (a, m) := x m in f a m.
Local Notation "x <- a ;; b" := (bind a (fun x => b)) (at level 61, a at next level, right associativity).
Definition row (r : row_ K) : M ref := fun m => match find (fun e => row_eqb r (fst e)) (made_rows m) with
  | Some e => (snd e, m) | None => (next m, {| made_rows := (r, next m) :: made_rows m; next := Pos.succ (next m); made_steps := made_steps m; starved := starved m |}) end.
Definition did (s : step) : M bool := fun m => (existsb (step_eqb s) (made_steps m), m).
Definition do_ (s : step) : M unit := fun m => (tt, {| made_rows := made_rows m; next := next m; made_steps := s :: made_steps m; starved := starved m |}).
Definition starve : M unit := fun m => (tt, {| made_rows := made_rows m; next := next m; made_steps := made_steps m; starved := true |}).
Fixpoint put_ty (A : Ty K) : M ref := match A with
  | star => row r_star
  | arr B t u => b <- put_ty B ;; x <- put_tm t ;; y <- put_tm u ;; row (r_arr b x y)
  | eqv B t u => b <- put_ty B ;; x <- put_tm t ;; y <- put_tm u ;; row (r_eqv b x y)
  (* the store has no row for a cell in another gap than the last (S127): what is
     written is ⋆, and the claim it is part of is then refused *)
  | arrg _ _ _ (S _) => row r_star end
with put_tm (t : Tm K) : M ref := match t with
  | var i => row (r_var i)
  | coh D A s => c <- put_ctx D ;; a <- put_ty A ;; h <- row (r_coh c a) ;; r <- put_sub s ;; row (r_app h r)
  | former k d s => p <- put_data d ;; h <- row (r_former k p) ;; r <- put_sub s ;; row (r_app h r) end
with put_ctx (G : Ctx K) : M ref := match G with empty => row r_empty | extend G A => c <- put_ctx G ;; a <- put_ty A ;; row (r_extend c a) end
with put_sub (s : Sub K) : M (list ref) := match s with sub_empty => ret [] | sub_extend s t => r <- put_sub s ;; x <- put_tm t ;; ret (x :: r) end
with put_data (d : Data K) : M (list part) := match d with
  | d_nil => ret []
  | d_ctx G ls d => c <- put_ctx G ;; p <- put_data d ;; ret (p_ctx c ls :: p)
  | d_ty A d => a <- put_ty A ;; p <- put_data d ;; ret (p_ty a :: p)
  | d_tm t d => x <- put_tm t ;; p <- put_data d ;; ret (p_tm x :: p)
  | d_sub s d => r <- put_sub s ;; p <- put_data d ;; ret (p_sub r :: p) end.
Context (T : table K).
(* What to check. The steps for the parts come first; nothing is done twice. *)
Inductive job := j_ctx (G : Ctx K) | j_ty (G : Ctx K) (A : Ty K) | j_tm (G : Ctx K) (t : Tm K) | j_sub (G : Ctx K) (s : Sub K).
Fixpoint all_ {A B} (f : A -> M B) (xs : list A) : M (list B) := match xs with [] => ret [] | x :: xs => y <- f x ;; ys <- all_ f xs ;; ret (y :: ys) end.
Definition once (s : step) (parts : M unit) : M unit := b <- did s ;; if b then ret tt else (_ <- parts ;; do_ s).
Fixpoint check (fuel : nat) (j : job) : M unit := match fuel with 0 => starve | S fuel =>
  let show (h : premise K) : M evidence := match h with
    | is_ctx D => _ <- check fuel (j_ctx D) ;; c <- put_ctx D ;; ret (v_ctx c)
    | is_ty D A => _ <- check fuel (j_ctx D) ;; _ <- check fuel (j_ty D A) ;; c <- put_ctx D ;; a <- put_ty A ;; ret (v_ty c a)
    | is_tm D t A => _ <- check fuel (j_ctx D) ;; _ <- check fuel (j_tm D t) ;; c <- put_ctx D ;; x <- put_tm t ;; ret (v_tm c x)
    | is_sub D s E => _ <- check fuel (j_ctx D) ;; _ <- check fuel (j_sub D s) ;; c <- put_ctx D ;; r <- put_sub s ;; ret (v_sub c r) end in
  let head (r : row_ K) (hs : list (premise K)) : M unit := h <- row r ;; b <- did (s_head h []) ;; if b then ret tt else (vs <- all_ show hs ;; do_ (s_head h vs)) in
  match j with
  | j_ctx G => c <- put_ctx G ;; once (s_ctx c) match G with empty => ret tt | extend G A => _ <- check fuel (j_ctx G) ;; check fuel (j_ty G A) end
  | j_ty G A => c <- put_ctx G ;; a <- put_ty A ;; once (s_ty c a) match A with
      | star => ret tt
      | arrg B t u _ | eqv B t u => _ <- check fuel (j_ty G B) ;; _ <- check fuel (j_tm G t) ;; check fuel (j_tm G u) end
  | j_tm G t => match candidate K T G t with None => ret tt | Some A =>
      c <- put_ctx G ;; x <- put_tm t ;; a <- put_ty A ;; once (s_tm c x a) match t with
      | var _ => ret tt
      | coh D B s => d <- put_ctx D ;; b <- put_ty B ;; h <- row (r_coh d b) ;;
          _ <- once (s_head h []) (_ <- check fuel (j_ctx D) ;; check fuel (j_ty D B)) ;; check fuel (j_sub G s)
      | former k d s => p <- put_data d ;; _ <- match term_rows K T k d with Some r => head (r_former k p) (given r) | None => ret tt end ;; check fuel (j_sub G s) end end
  | j_sub G s => match s with sub_empty => ret tt | sub_extend s t => _ <- check fuel (j_sub G s) ;; check fuel (j_tm G t) end end end.
Definition claims_of fuel G t A : M claim := fun m =>
  let '(q, m) := (_ <- check fuel (j_ctx G) ;; _ <- check fuel (j_tm G t) ;; c <- put_ctx G ;; x <- put_tm t ;; a <- put_ty A ;; ret (c, x, a))
    {| made_rows := made_rows m; next := next m; made_steps := []; starved := starved m |} in
  let '(c, x, a) := q in ({| steps := rev (made_steps m); claim_ctx := c; claim_tm := x; claim_ty := a |}, m).
End Produce.
Definition blank {K} : @made K := {| made_rows := []; next := 1%positive; made_steps := []; starved := false |}.
(* The definitions are given the latest first, as in Core/Registry.v. *)
Fixpoint produce_list {K} (fuel : nat) (base : table K) (es : list (K * definition)) : M (K := K) (list (K * claim)) := match es with
  | [] => ret []
  | (n, d) :: es => bind (produce_list fuel base es) (fun qs => bind (claims_of (same_name K base) (over base es) fuel (def_arity d) (def_body d) (def_result d))
      (fun q => ret (qs ++ [(n, q)]))) end.
Definition produce_with {K} (fuel : nat) (base : table K) es G t A : certificate * bool :=
  let '((qs, q), m) := bind (produce_list fuel base es) (fun qs => bind (claims_of (same_name K base) (over base es) fuel G t A) (fun q => ret (qs, q))) blank in
  ({| rows := rev (map fst (made_rows m)); defines := qs; root := q |}, starved m).
(* No fixed depth (ledger S145): a run that ran out of fuel is repeated with
   twice as much, so a job of depth d takes about log₂(d/200) + 1 runs. Fuel
   bounds the depth of a run, not its work. The 64 doublings from 200 are far
   beyond any depth a run can reach in memory. On a table whose premises never
   bottom out the doubling goes on and in practice does not return, where the
   old fixed depth stopped at 200; the kernel's rows fall in rank
   (Core/RuleDecidable.v), so its tables are not of that kind. *)
Fixpoint produce_from {K} (k fuel : nat) (base : table K) es G t A : certificate :=
  let '(c, s) := produce_with fuel base es G t A in
  match k with 0 => c | S k => if s then produce_from k (fuel + fuel) base es G t A else c end.
Definition produce {K} (base : table K) es G t A : certificate := produce_from 64 200 base es G t A.
