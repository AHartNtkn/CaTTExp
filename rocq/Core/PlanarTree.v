(* Composition of multimaps as a coherence (spec ch. 8, §8.1): the operation
   case over a planar tree without cells, and the coherence case read through
   the same trees. Built on Core/PlanarRule.v.

   A tree context has object entries and node entries (X₁ … Xₙ ▸ Y), each
   object the output of at most one node and an input of at most one node,
   with one root. [total] reads the tree off the context. The operation case
   at (X⃗ ▸ Z) asks that X⃗ be the leaves in order and Z the root, with every
   entry used; the tree with no vertex is the identity of its one object. A
   coherence of the operation case has, as its value, its tree with each
   vertex replaced by the value of its argument ([value]), so composites
   written as coherences are read like planar substitutions. The coherence
   case asks for equal values, every node used on both sides, and every
   object used.

   Cells at one vertex ([cell_case]): a chain of 2-cells between nodes of
   the same type, so whiskering a cell (or a vertical composite of cells) by
   the rest of the tree is the operation case at s ⇒ t. Not here yet: cells
   at several vertices (the input word, with gaps and the Gray tensor), the
   coherence case between cells, and dimension above 2. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule.
Import ListNotations.

(* Stated for any type K of heads, as PlanarRule.v's [accept_with]: [rule_]
   names the coherence rule's heads, [same] compares heads, [view_] reads the
   multimap heads. The names at pname follow the section. *)
Module Generic.
Section Generic.
Context {K : Type} (rule_ : coh_name -> K) (same : K -> K -> bool) (view_ : K -> option mm_name).
Inductive tr := Lf | Nd (n : nat) (cs : list tr).

Fixpoint sub_terms (s : Sub K) : list (Tm K) := match s with sub_empty => [] | sub_extend s t => sub_terms s ++ [t] end.
Definition var_of (t : Tm K) : option nat := match t with var i => Some i | _ => None end.
Fixpoint all_some {A} (xs : list (option A)) : option (list A) := match xs with
  | [] => Some [] | Some x :: xs => option_map (cons x) (all_some xs) | None :: _ => None end.
(* The input objects of a list object *)
Definition objects (t : Tm K) : option (list nat) := match t with
  | var i => Some [i]
  | former k d_nil s => match view_ k with Some (mm_list _) => all_some (map var_of (sub_terms s)) | Some mm_nil => Some [] | _ => None end
  | _ => None end.
(* A node (X⃗ ▸ Y) *)
Definition node_io (B : Ty K) : option (list nat * nat) := match B with
  | arr star x (var y) => option_map (fun xs => (xs, y)) (objects x)
  | _ => None end.

Definition mem (x : nat) (xs : list nat) := existsb (Nat.eqb x) xs.
Fixpoint count (x : nat) (xs : list nat) : nat := match xs with [] => 0 | y :: ys => (if Nat.eqb x y then 1 else 0) + count x ys end.

Definition es (G : Ctx K) := Multimap.entries G.
Definition objs (G : Ctx K) := map fst (filter (fun '(_, B) => match B with star => true | _ => false end) (es G)).
Definition all_nodes (G : Ctx K) : list (nat * (list nat * nat)) :=
  flat_map (fun '(i, B) => match node_io B with Some io => [(i, io)] | None => [] end) (es G).
(* A cell between two nodes of the same type *)
Definition cells (G : Ctx K) : list (nat * (nat * nat)) :=
  flat_map (fun '(i, B) => match B with
    | arr C (var a) (var b) => match node_io C with Some _ => [(i, (a, b))] | None => [] end
    | _ => [] end) (es G).
(* Every entry is an object or a node *)
Definition only_trees (G : Ctx K) := Nat.eqb (length (objs G) + length (all_nodes G)) (length (es G)).

(* The tree of G with the nodes in [drop] left out *)
Section Tree.
Variable G : Ctx K.
Variable drop : list nat.
Definition nodes := filter (fun '(i, _) => negb (mem i drop)) (all_nodes G).
Let objs := objs G.
Definition producer (x : nat) := find (fun '(_, (_, y)) => Nat.eqb x y) nodes.
Fixpoint grow (fuel : nat) (x : nat) : option tr := match fuel with 0 => None | S f =>
  match producer x with
  | None => Some Lf
  | Some (n, (xs, _)) => option_map (Nd n) (all_some (map (grow f) xs)) end end.
Fixpoint leaves_of (fuel : nat) (x : nat) : list nat := match fuel with 0 => [] | S f =>
  match producer x with None => [x] | Some (_, (xs, _)) => flat_map (leaves_of f) xs end end.
Fixpoint tr_nodes (t : tr) : list nat := match t with Lf => [] | Nd n cs => n :: flat_map tr_nodes cs end.
Definition all_inputs := flat_map (fun '(_, (xs, _)) => xs) nodes.
Definition all_outputs := map (fun '(_, (_, y)) => y) nodes.
Definition linear := forallb (fun x => Nat.leb (count x all_inputs) 1 && Nat.leb (count x all_outputs) 1) objs.
(* The tree, its leaves and its root *)
Definition total : option (tr * list nat * nat) :=
  if negb linear then None else
  match filter (fun x => negb (mem x all_inputs)) objs with
  | [z] => let f := S (length nodes) in
      match grow f z with
      | Some t => let ls := leaves_of f z in
          (* every node and every object is in the tree *)
          if Nat.eqb (length (tr_nodes t)) (length nodes) &&
             forallb (fun x => mem x ls || mem x all_outputs) objs then Some (t, ls, z) else None
      | None => None end
  | _ => None end.
End Tree.

Fixpoint list_eqb (xs ys : list nat) : bool := match xs, ys with
  | [], [] => true | x :: xs, y :: ys => Nat.eqb x y && list_eqb xs ys | _, _ => false end.
(* The operation case at the type (X⃗ ▸ Z) *)
Definition op_case (G0 : Ctx K) (A0 : Ty K) : bool := only_trees G0 && match node_io A0, total G0 [] with
  | Some (xs, z), Some (_, ls, root) => list_eqb xs ls && Nat.eqb z root
  | _, _ => false end.

(* Grafting: fill the leaves of t, in order, by cs *)
Fixpoint fill (t : tr) (cs : list tr) : option (tr * list tr) := match t with
  | Lf => match cs with c :: cs => Some (c, cs) | [] => None end
  | Nd n ts =>
      let fix go (ts : list tr) (cs : list tr) : option (list tr * list tr) := match ts with
        | [] => Some ([], cs)
        | t :: ts => match fill t cs with Some (t', cs) => match go ts cs with Some (ts', cs) => Some (t' :: ts', cs) | None => None end | None => None end end in
      match go ts cs with Some (ts', cs) => Some (Nd n ts', cs) | None => None end end.
(* Replace each vertex n of t by f n, grafting its children into the leaves *)
Fixpoint replace (f : nat -> option tr) (t : tr) : option tr := match t with
  | Lf => Some Lf
  | Nd n cs => match f n, all_some (map (replace f) cs) with
      | Some u, Some cs' => match fill u cs' with Some (v, []) => Some v | _ => None end
      | _, _ => None end end.

Definition is_plain (k : K) := same k (rule_ plain_name).
(* The value of a map term over G: a planar tree whose vertices are G's nodes *)
Fixpoint value (fuel : nat) (G : Ctx K) (t : Tm K) {struct fuel} : option tr := match fuel with 0 => None | S f =>
  match t with
  | var n => match lookup G n with
      | Some B => match node_io B with Some (xs, _) => Some (Nd n (repeat Lf (length xs))) | None => None end
      | None => None end
  | former k (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) s =>
      if is_plain k && op_case D A then
        match total D [] with
        | Some (tree, _, _) => let args := sub_terms s in
            replace (fun n => match nth_error args n with Some a => value f G a | None => None end) tree
        | None => None end
      else None
  | former k0 d_nil s => match view_ k0 with Some (mm_psub a b c) => let args := sub_terms s in
      match nth_error args (a + c + b + 3), nth_error args (a + c + b + 4) with
      | Some ft, Some gt => match value f G ft, value f G gt with
          | Some fv, Some gv =>
              (* g goes into the a-th leaf of f *)
              let fix nth_leaf (i : nat) (t : tr) : option (tr * nat) := match t with
                | Lf => if Nat.eqb i 0 then Some (gv, 0) else Some (Lf, i - 1)
                | Nd n cs => let fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
                    | [] => Some ([], i)
                    | c :: cs => match nth_leaf i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end in
                    match go cs i with Some (cs', j) => Some (Nd n cs', j) | None => None end end in
              match nth_leaf a fv with Some (v, _) => Some v | None => None end
          | _, _ => None end
      | _, _ => None end
      | _ => None end
  | _ => None end end.

Fixpoint tr_eqb (t u : tr) : bool := match t, u with
  | Lf, Lf => true
  | Nd n cs, Nd m ds => Nat.eqb n m && (fix go cs ds := match cs, ds with
      | [], [] => true | c :: cs, d :: ds => tr_eqb c d && go cs ds | _, _ => false end) cs ds
  | _, _ => false end.

(* The coherence case between two maps: equal trees, every node used on both
   sides, every object of the context in some type *)
Definition coh_case (G0 : Ctx K) (B : Ty K) (s t : Tm K) : bool :=
  match B, value 50 G0 s, value 50 G0 t with
  | arr star _ _, Some v, Some w =>
      only_trees G0 && tr_eqb v w &&
      forallb (fun '(n, _) => mem n (tr_nodes v) && mem n (tr_nodes w)) (all_nodes G0) &&
      forallb (fun x => mem x (flat_map (fun '(_, (xs, y)) => y :: xs) (all_nodes G0)) || mem x (match node_io B with Some (xs, y) => y :: xs | None => [] end)) (objs G0)
  | _, _, _ => false end.

(* Cells at one vertex: a chain c₁ : n₀ ⇒ n₁, …, c_k : n_{k-1} ⇒ n_k of cells
   between nodes (a globular pasting context of 2-cells at that vertex). The
   operation case at s ⇒ t asks that s be the tree with n₀ at the vertex and t
   the tree with n_k there, every entry used. *)
Fixpoint chain (fuel : nat) (cs : list (nat * (nat * nat))) (n : nat) : list nat := match fuel with 0 => [n] | S f =>
  match find (fun '(_, (a, _)) => Nat.eqb a n) cs with
  | Some (_, (_, b)) => n :: chain f cs b
  | None => [n] end end.
Definition cell_case (G0 : Ctx K) (B : Ty K) (s t : Tm K) : bool :=
  let cs := cells G0 in
  let starts := filter (fun '(_, (a, _)) => negb (existsb (fun '(_, (_, b)) => Nat.eqb a b) cs)) cs in
  match cs, starts with
  | _ :: _, [(_, (n0, _))] =>
      let path := chain (length cs) cs n0 in
      Nat.eqb (length path) (S (length cs)) &&
      Nat.eqb (length (objs G0) + length (all_nodes G0) + length cs) (length (es G0)) &&
      match node_io B, total G0 (tl path), total G0 (removelast path), value 50 G0 s, value 50 G0 t with
      | Some (xs, z), Some (ts, ls, r), Some (tg, ls', r'), Some v, Some w =>
          list_eqb xs ls && list_eqb xs ls' && Nat.eqb z r && Nat.eqb z r' && tr_eqb v ts && tr_eqb w tg
      | _, _, _, _, _ => false end
  | _, _ => false end.

Definition tree_side (G0 : Ctx K) (A0 : Ty K) : bool := match A0 with
  | arr star _ _ => op_case G0 A0
  | arr B s t => coh_case G0 B s t || cell_case G0 B s t
  | eqv B s t => coh_case G0 B s t
  | _ => false end.
Definition tree_accept (G0 : Ctx K) (A0 : Ty K) : bool :=
  globular_half_with rule_ same G0 A0 || tree_side G0 A0.
Definition tree_extra (k : K) : bool := extra_with view_ k.
End Generic.
End Generic.
Export Generic.

(* At pname *)
Local Abbreviation K := pname.
Definition objects := Generic.objects view.
Definition node_io := Generic.node_io view.
Definition objs := @Generic.objs pname.
Definition all_nodes := Generic.all_nodes view.
Definition cells := Generic.cells view.
Definition only_trees := Generic.only_trees view.
Definition nodes := Generic.nodes view.
Definition producer := Generic.producer view.
Definition grow := Generic.grow view.
Definition leaves_of := Generic.leaves_of view.
Definition all_inputs := Generic.all_inputs view.
Definition all_outputs := Generic.all_outputs view.
Definition linear := Generic.linear view.
Definition total := Generic.total view.
Definition op_case := Generic.op_case view.
Definition is_plain := Generic.is_plain rule pname_eqb.
Definition value := Generic.value rule pname_eqb view.
Definition coh_case := Generic.coh_case rule pname_eqb view.
Definition cell_case := Generic.cell_case rule pname_eqb view.
Definition tree_side := Generic.tree_side rule pname_eqb view.
Definition tree_accept := Generic.tree_accept rule pname_eqb view.
Definition tree_extra := Generic.tree_extra view.

Definition tree_rows (k : K) (ix : Data K) : option (row K) := match k with
  | rule c => coh_rows_with rule pname_eqb tree_extra tree_accept c ix
  | mmh slot_coh => None
  | mmh m => mm_rows mmh view m ix end.
Definition tree_table : table K := {|
  term_rows := tree_rows; type_rows := fun _ _ => None;
  same_name := pname_eqb; same_name_sound := pname_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
