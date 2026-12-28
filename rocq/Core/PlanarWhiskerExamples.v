(* Evidence for S141 (notes/open-issues.md): the kernel's coherence rule accepts the
   whiskering S(h) ◃ c of a cell c by planar substitution, for every list of n places
   with any nonempty set of places that carry (h_j : a_j → x_j there), in every gap g
   of the list (0 … n), at height 1 (c : f →_g f′) for 2 ≤ n ≤ 4 and at height 2
   (d : c →_g c′) for 2 ≤ n ≤ 3 (a list has at least two places). [pat] is the pattern over x₁ … xₙ, the a_j, Z, f, f′, c and
   the h_j, and its type L(f) →_g L(f′), L := f with h put into the places that carry
   ([lpre] of Core/Structures.v); [pat2] the same one level up. Each check also checks
   that the type is a type. The coherence rule's test (not the typing) is proved for every n, at
   every height, in Core/WhiskerShape.v ([accept_pat] at height 1, [accept_every]). *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.MultimapStructures Core.Kernel Core.PlanarTree Core.ContractInduction Core.Side.
From CaTTExp Require WhiskerSide.
Import ListNotations.
Local Abbreviation K := mhead.
Local Abbreviation T := mtable.
Definition cx (As : list (Ty K)) := fold_left (@extend K) As empty.
Definition sbs (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
(* cs: which slots carry *)
Definition ps_of (cs : list bool) : list part := map (fun b : bool => if b then p_sort 0 else p_const) cs.
Definition rk (cs : list bool) i := length (filter (fun b => b) (firstn i cs)).
Definition car (cs : list bool) : list nat := filter (fun i => nth i cs false) (seq 0 (length cs)).
Definition pat (cs : list bool) (g : nat) : Ctx K * Ty K :=
  let n := length cs in let m := length (car cs) in
  let Z := n + m in
  let H := arr star (lgen m_mm n (map var (seq 0 n))) (var Z) in
  let f := var (Z + 1) in let f' := var (Z + 2) in
  let base := repeat star n ++ repeat star m ++ [star; H; H; arrg H f f' g] ++ map (fun j => arr star (var (n + j)) (var (nth j (car cs) 0))) (seq 0 m) in
  let src := map (fun i => if nth i cs false then var (n + rk cs i) else var i) (seq 0 n) in
  let hs i := var (Z + 4 + rk cs i) in
  let L t := lpre m_mm (ps_of cs) src (map var (seq 0 n)) hs (var Z) t in
  (cx base, arrg (arr star (lgen m_mm n src) (var Z)) (L f) (L f') g).
Definition ok (cs : list bool) g := let '(D, A) := pat cs g in
  andb (check_ty K T (check_premises K T 60) D A) (checks K T 60 D (coh_ m_rule D A (ids (len D))) A).
Fixpoint bools (n : nat) : list (list bool) := match n with 0 => [[]] | S k => flat_map (fun l => [true :: l; false :: l]) (bools k) end.
Definition all_ok n := forallb (fun cs => if existsb (fun b => b) cs then forallb (ok cs) (seq 0 (S n)) else true) (bools n).
Example height_one : map all_ok [2; 3; 4] = [true; true; true].
Proof. vm_compute. reflexivity. Qed.
(* height 2: base ... H H, c c' : f ->g f', d : c ->g c', then h's *)
Definition pat2 (cs : list bool) (g : nat) : Ctx K * Ty K :=
  let n := length cs in let m := length (car cs) in
  let Z := n + m in
  let H := arr star (lgen m_mm n (map var (seq 0 n))) (var Z) in
  let f := var (Z + 1) in let f' := var (Z + 2) in
  let C1 := arrg H f f' g in
  let base := repeat star n ++ repeat star m ++ [star; H; H; C1; C1; arrg C1 (var (Z+3)) (var (Z+4)) g] ++ map (fun j => arr star (var (n + j)) (var (nth j (car cs) 0))) (seq 0 m) in
  let src := map (fun i => if nth i cs false then var (n + rk cs i) else var i) (seq 0 n) in
  let hs i := var (Z + 6 + rk cs i) in
  let L t := lpre m_mm (ps_of cs) src (map var (seq 0 n)) hs (var Z) t in
  let '(D1, A1) := pat cs g in
  (* the height-1 whisker at c (and c'), as the coherence over D1 with arguments *)
  let w c := coh_ m_rule D1 A1 (sbs (map var (seq 0 (Z + 3)) ++ [c] ++ map (fun j => var (Z + 6 + j)) (seq 0 m))) in
  (cx base, arrg (arrg (arr star (lgen m_mm n src) (var Z)) (L f) (L f') g) (w (var (Z + 3))) (w (var (Z + 4))) g).
Definition ok2 (cs : list bool) g := let '(D, A) := pat2 cs g in
  andb (check_ty K T (check_premises K T 60) D A) (checks K T 60 D (coh_ m_rule D A (ids (len D))) A).
Definition all_ok2 n := forallb (fun cs => if existsb (fun b => b) cs then forallb (ok2 cs) (seq 0 (S n)) else true) (bools n).
Example height_two : map all_ok2 [2; 3] = [true; true].
Proof. vm_compute. reflexivity. Qed.

(* What the input word reads on these patterns, and that it meets the hypotheses of the
   globular theorems of Core/WhiskerReading.v: at height 1 the disk of dimension 2 with
   the type of its top cell ([top_accepted]); at height 2 the disk of dimension 3 with a
   type whose ends are unary coherences, like that of its top cell cell by cell
   ([like_top_accepted]). *)
Definition reading (DA : Ctx K * Ty K) := let '(D, A) := DA in Generic.word_reading rule (same_head (fun (e : Empty_set) _ => match e with end)) as_multimap D A.
Definition cases n := flat_map (fun cs => if existsb (fun b => b) cs then map (fun g => (cs, g)) (seq 0 (S n)) else []) (bools n).
Definition B2 : Ty K := arr (arr star (var 0) (var 1)) (var 2) (var 3).
Definition B3 : Ty K := arr B2 (var 4) (var 5).
Definition read_one '(cs, g) := match reading (pat cs g) with Some (Th, R, _) => Th = disk B2 /\ R = generic B2 | None => False end.
Definition read_two '(cs, g) := match reading (pat2 cs g) with
  | Some (Th, arrg C t u 0, _) => Th = disk B3 /\ last_gaps C = true /\ WhiskerSide.sim (read_ty (arr C t u)) (plain_ty (generic B3))
  | _ => False end.
Example reads_one : Forall read_one (cases 2 ++ cases 3 ++ cases 4).
Proof. apply Forall_forall. intros x i. vm_compute in i. repeat (destruct i as [<-|i]; [vm_compute; repeat split|]). destruct i. Qed.
Example reads_two : Forall read_two (cases 2 ++ cases 3).
Proof. apply Forall_forall. intros x i. vm_compute in i. repeat (destruct i as [<-|i]; [vm_compute; repeat split|]). destruct i. Qed.
