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
   the rest of the tree is the operation case at s ⇒ t. [vertex_case]: any
   globular pasting context of cells, of any dimension, at one vertex, read
   as a CaTT context over the hom at that vertex and accepted by the
   globular rule, so whiskering by the rest of the tree is a functor.
   [leaf_case]: shapes standing together at the leaves of one vertex, a root
   with a block of its inputs filled by nullary leaves that carry globular
   contexts of cells; read, curried, as a CaTT chain, so the type is the total
   cell of the Gray tensor of the shapes in the order of the word. Not here
   yet: shapes together across vertices in other positions (the general
   input word with gaps), the coherence case between cells across vertices,
   and contexts
   where one object is the edge of several nodes (f, f′, h : (X ▸ X),
   α : f ⇒ f′ gives no f ; h ⇒ f′ ; h here): a tree context has a variable
   for each edge, as for the operation case, so these are refused
   (incomplete, not unsound). *)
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
      (* no node is the source of two cells, so the chain does not depend on
         the order of the cells; and none is the target of two, so the chain
         visits no node twice and reads the same backwards (the case is its own
         dual, Core/ContractDualPlanarCases.v) *)
      forallb (fun '(_, (a, _)) => Nat.leb (count a (map (fun '(_, (a', _)) => a') cs)) 1) cs &&
      forallb (fun '(_, (_, b)) => Nat.leb (count b (map (fun '(_, (_, b')) => b') cs)) 1) cs &&
      Nat.eqb (length (objs G0) + length (all_nodes G0) + length cs) (length (es G0)) &&
      match node_io B, total G0 (tl path), total G0 (removelast path), value 50 G0 s, value 50 G0 t with
      | Some (xs, z), Some (ts, ls, r), Some (tg, ls', r'), Some v, Some w =>
          list_eqb xs ls && list_eqb xs ls' && Nat.eqb z r && Nat.eqb z r' && tr_eqb v ts && tr_eqb w tg
      | _, _, _, _, _ => false end
  | _, _ => false end.

(* Cells at one vertex, any globular pasting context there. The vertex is
   the set of nodes that occur in the types of the higher entries; they all
   have one type (X⃗ ▸ Y), and the rest of the context is a tree with any one
   of them at the vertex. Read the vertex as a CaTT context Θ′ over x, y : ⋆
   (each node of the vertex an arrow x → y, each higher entry as it is), and
   the type through it: a map term whose value is the tree with the node n at
   the vertex is n, and a plain coherence over such a context, whose
   arguments are variables that send its rest onto this rest, is the
   coherence of its own Θ′. The type is then accepted if Θ′ and it are
   accepted by the globular rule: whiskering by the rest of the tree is a
   functor out of the hom at the vertex. *)
Definition higher (B : Ty K) : bool := match B with
  | arr star _ _ => false | arr _ _ _ | eqv _ _ _ => true | _ => false end.
Definition vnodes (G : Ctx K) : list nat :=
  map fst (filter (fun '(i, _) => existsb (fun '(_, B) => higher B && mem i (vars_ty B)) (es G)) (all_nodes G)).
Definition vpos (G : Ctx K) : list nat :=
  map fst (filter (fun '(i, B) => mem i (vnodes G) || higher B) (es G)).
Fixpoint index_of (x : nat) (xs : list nat) : option nat := match xs with
  | [] => None | y :: ys => if Nat.eqb x y then Some 0 else option_map S (index_of x ys) end.
Definition venv (G : Ctx K) (p : nat) : option nat := option_map (fun i => 2 + i) (index_of p (vpos G)).
Definition io_eqb (a b : list nat * nat) : bool := list_eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).
(* The tree with the node n at the vertex *)
Definition tree_at (G : Ctx K) (n : nat) : option tr :=
  match total G (filter (fun m => negb (Nat.eqb m n)) (vnodes G)) with Some (t, _, _) => Some t | None => None end.
Definition vertex_io (G : Ctx K) : option (list nat * nat) :=
  match vnodes G with n :: _ => match lookup G n with Some B => node_io B | None => None end | [] => None end.
Definition find_tree (G : Ctx K) (v : tr) : option nat :=
  find (fun n => match tree_at G n with Some u => tr_eqb u v | None => false end) (vnodes G).
(* The type (X⃗ ▸ Y) under the cells of a cell type *)
Fixpoint base_io (B : Ty K) : option (list nat * nat) := match B with
  | arr star _ _ => node_io B | arr C _ _ | eqv C _ _ => base_io C | _ => None end.
Fixpoint bty (fuel : nat) (G : Ctx K) (io : list nat * nat) (B : Ty K) {struct fuel} : option (Ty K) :=
  match fuel with 0 => None | S f =>
  match B with
  | arr star _ _ => match node_io B with Some io' => if io_eqb io io' then Some (arr star (var 0) (var 1)) else None | None => None end
  | arr C a b => match bty f G io C, btm f G a, btm f G b with Some C', Some a', Some b' => Some (arr C' a' b') | _, _, _ => None end
  | eqv C a b => match bty f G io C, btm f G a, btm f G b with Some C', Some a', Some b' => Some (eqv C' a' b') | _, _, _ => None end
  | _ => None end end
with btm (fuel : nat) (G : Ctx K) (t : Tm K) {struct fuel} : option (Tm K) :=
  match fuel with 0 => None | S f =>
  match t with
  | var p => option_map var (venv G p)
  | former k (d_ctx D [] (d_ty A _)) s =>
      match value 50 G t with
      | Some v => match find_tree G v with Some n => option_map var (venv G n) | None => None end
      | None =>
          if is_plain k then
            let args := sub_terms s in
            match bctx f D, vertex_io D, vnodes D with
            | Some D', Some ioD, nD :: _ =>
                match nth_error args nD, tree_at D nD with
                | Some (var m), Some tD =>
                    (* the rest of D goes onto the rest here, with m at the vertex *)
                    let rest_ok := forallb (fun '(i, _) => mem i (vpos D) || match nth_error args i with Some (var _) => true | _ => false end) (es D) &&
                      match replace (fun i => match nth_error args i with Some a => value 50 G a | None => None end) tD, tree_at G m with
                      | Some u, Some w => tr_eqb u w | _, _ => false end in
                    let ioA := match A with arr B0 _ _ | eqv B0 _ _ => base_io B0 | _ => None end in
                    match ioA with
                    | Some io =>
                        match bty f D io A, all_some (map (fun i => match nth_error args i with Some a => btm f G a | None => None end) (vpos D)) with
                        | Some A', Some args' => if rest_ok then Some (coh_ rule_ D' A' (fold_left sub_extend ([var 0; var 1] ++ args') sub_empty)) else None
                        | _, _ => None end
                    | None => None end
                | _, _ => None end
            | _, _, _ => None end
          else None end
  | _ => match value 50 G t with
      | Some v => match find_tree G v with Some n => option_map var (venv G n) | None => None end
      | None => None end end end
with bctx (fuel : nat) (G : Ctx K) {struct fuel} : option (Ctx K) :=
  match fuel with 0 => None | S f =>
  match vertex_io G with
  | Some io => option_map (fun As => fold_left extend ([star; star] ++ As) empty)
      (all_some (map (fun '(i, B) => if mem i (vnodes G) then Some (arr star (var 0) (var 1)) else bty f G io B)
        (filter (fun '(i, B) => mem i (vnodes G) || higher B) (es G))))
  | None => None end end.
Definition vertex_case (G0 : Ctx K) (A0 : Ty K) : bool :=
  let vs := vnodes G0 in
  match A0, vs, vertex_io G0 with
  | (arr B _ _ | eqv B _ _), n :: _, Some io =>
      higher A0 &&
      forallb (fun m => match lookup G0 m with Some C => match node_io C with Some io' => io_eqb io io' | None => false end | None => false end) vs &&
      Nat.eqb (length (objs G0) + length (all_nodes G0) + length (filter (fun '(_, C) => higher C) (es G0))) (length (es G0)) &&
      match total G0 (tl vs), base_io B with
      | Some (_, ls, r), Some (xs, z) =>
          list_eqb xs ls && Nat.eqb z r &&
          match bctx 60 G0, bty 60 G0 (xs, z) A0 with
          | Some G', Some A' => globular_accept G' A'
          | _, _ => false end
      | _, _ => false end
  | _, _, _ => false end.

(* Shapes standing together at the leaves of one vertex: a root m : (X⃗ ▸ Z)
   whose inputs X_i … X_{i+r−1} are filled by nullary leaves, each leaf a
   globular pasting context Θ_k of points ( ▸ X_{i+k}) and cells between
   them, the other inputs left as they are. The type is a cell between
   multimaps (L⃗, R⃗ ▸ Z), and the shapes stand together in the gap between
   L⃗ and R⃗. Curried, the tree is the chain
     u →Θ₀→ X_i →m̂→ M₁ →Θ₁→ M₂ → … →Θ_{r−1}→ M_r
   with m̂ the curried root and Θ_k (k ≥ 1) acting by evaluation, so it is a
   globular context Θ′, and a composite m ∘ ⟪p₀, …, p_{r−1}⟫ of points is the
   chain p₀ ; m̂ ; p₁ ; … ; p_{r−1}. The root may be a group too: several
   roots of one type (X⃗ ▸ Z) and cells between them, a globular context in
   the column X_i → M₁, so that there are cells at two vertices, the root and
   the leaves (for (arrow)'s c[i] and its (unit)). The type is accepted if its reading is
   accepted by the globular rule at Θ′: with directed cells that is the Gray
   tensor of the shapes in the order of the word (the total cell of
   Θ₀ ⊗ … ⊗ Θ_{r−1}). A plain coherence over such a context, with the same
   block and its root and objects sent to this one's, is read the same way. *)
Inductive slot := s_obj (k : nat) | s_root | s_entry (e : nat).
(* l_rgroup: the entries at the root, its nodes (X⃗ ▸ Z) and the cells between
   them, in the order of the context; l_root is the first of them *)
Record leaf_data := { l_root : nat; l_ins : list nat; l_out : nat; l_i : nat; l_r : nat; l_groups : list (list nat); l_rgroup : list nat }.
Definition nullary_out (G : Ctx K) (n : nat) : option nat :=
  match lookup G n with Some B => match node_io B with Some ([], y) => Some y | _ => None end | None => None end.
Definition group_of (ins : list nat) (i : nat) (G : Ctx K) (B : Ty K) : option nat :=
  match base_io B with Some ([], y) => option_map (fun j => j - i) (index_of y ins) | _ => None end.
Definition leafy (G : Ctx K) : option leaf_data :=
  let ns := all_nodes G in
  match filter (fun '(_, (xs, _)) => match xs with [] => false | _ => true end) ns with
  | (m, (xs, z)) :: others =>
      let filled := map (fun x => existsb (fun '(_, (ys, y)) => match ys with [] => Nat.eqb x y | _ => false end) ns) xs in
      let idx := map fst (filter snd (combine (seq 0 (length xs)) filled)) in
      match idx with
      | i :: _ => let r := length idx in
          if list_eqb idx (seq i r) && forallb (fun x => Nat.leb (count x xs) 1) xs && negb (mem z xs) &&
             (* every other node with inputs is at the root too *)
             forallb (fun '(_, io) => io_eqb io (xs, z)) others then
            let rg := map fst (filter (fun '(_, B) => match B with star => false | _ =>
                         match base_io B with Some io => io_eqb io (xs, z) | None => false end end) (es G)) in
            (* a root group with more than the root only when one leaf fills the last
               input: elsewhere its cells stand in a gap before an open input, which
               the types do not record yet (S127) *)
            if Nat.leb (length rg) 1 || (Nat.eqb r 1 && Nat.eqb (i + r) (length xs)) then
            let gs := map (fun k => map fst (filter (fun '(e, B) =>
                         negb (Nat.eqb e m) && match B with star => false | _ => match group_of xs i G B with Some g => Nat.eqb g k | None => false end end)
                         (es G))) (seq 0 r) in
            Some {| l_root := m; l_ins := xs; l_out := z; l_i := i; l_r := r; l_groups := gs; l_rgroup := rg |}
            else None
          else None
      | [] => None end
  | _ => None end.
(* Θ′ in order: u, X_i, Θ₀, M₁, the root group (m̂ and the cells between the
   roots), then M_{k+1}, Θ_k for k = 1 … r−1 *)
Definition layout (d : leaf_data) : list slot :=
  [s_obj 0; s_obj 1] ++ map s_entry (nth 0 (l_groups d) []) ++ [s_obj 2] ++ map s_entry (l_rgroup d) ++
  flat_map (fun k => s_obj (S (S k)) :: map s_entry (nth k (l_groups d) [])) (seq 1 (l_r d - 1)).
Definition slot_eqb a b := match a, b with
  | s_obj k, s_obj l => Nat.eqb k l | s_root, s_root => true | s_entry e, s_entry f => Nat.eqb e f | _, _ => false end.
Fixpoint slot_index (x : slot) (xs : list slot) : option nat := match xs with
  | [] => None | y :: ys => if slot_eqb x y then Some 0 else option_map S (slot_index x ys) end.
Definition lpos d x := slot_index x (layout d).
(* the objects at the ends of column k: u → X_i for k = 0, M_k → M_{k+1} after *)
Definition col d k := if Nat.eqb k 0 then (lpos d (s_obj 0), lpos d (s_obj 1)) else (lpos d (s_obj (S k)), lpos d (s_obj (S (S k)))).
Definition top_obj d := lpos d (s_obj (S (l_r d))).
Definition ovar (o : option nat) : option (Tm K) := option_map var o.
Definition lmap_ty (a b : option nat) : option (Ty K) := match a, b with Some a, Some b => Some (arr star (var a) (var b)) | _, _ => None end.
(* p₀ ; m̂ ; p₁ ; … as nested composites, with the objects of the chain *)
(* acc : o0 → o, the rest of the objects os after o and the maps ts after acc *)
Fixpoint chain_go (o0 o : Tm K) (acc : Tm K) (os ts : list (Tm K)) : option (Tm K) := match ts, os with
  | [], [] => Some acc
  | t :: ts, o' :: os => chain_go o0 o' (then_ star o0 o o' acc t) os ts
  | _, _ => None end.
Definition chain_comp (os : list (Tm K)) (ts : list (Tm K)) : option (Tm K) := match os, ts with
  | o0 :: o1 :: os, t :: ts => chain_go o0 o1 t os ts
  | _, _ => None end.
(* What leaf_case asks of the counts of a pattern G0, A0 read as d *)
Definition leaf_counts (G0 : Ctx K) (A0 : Ty K) (d : leaf_data) : bool :=
  higher A0 &&
  Nat.eqb (length (objs G0) + length (all_nodes G0) + length (filter (fun '(_, C) => higher C) (es G0))) (length (es G0)) &&
  Nat.eqb (length (layout d)) (S (S (l_r d)) + length (flat_map (fun x => x) (l_groups d)) + length (l_rgroup d)) &&
  Nat.eqb (length (flat_map (fun x => x) (l_groups d)) + length (l_rgroup d) + length (objs G0)) (length (es G0)).
Fixpoint lty (fuel : nat) (G : Ctx K) (d : leaf_data) (B : Ty K) {struct fuel} : option (Ty K) :=
  match fuel with 0 => None | S f =>
  match B with
  | arr star _ _ => match node_io B with
      | Some (xs, z) =>
          if list_eqb xs (firstn (l_i d) (l_ins d) ++ skipn (l_i d + l_r d) (l_ins d)) && Nat.eqb z (l_out d)
          then lmap_ty (lpos d (s_obj 0)) (top_obj d)
          (* a root: m̂ : X_i → M₁ *)
          else if list_eqb xs (l_ins d) && Nat.eqb z (l_out d) then lmap_ty (lpos d (s_obj 1)) (lpos d (s_obj 2))
          else match xs, index_of z (l_ins d) with
            | [], Some j => let '(a, b) := col d (j - l_i d) in if Nat.leb (l_i d) j then lmap_ty a b else None
            | _, _ => None end
      | None => None end
  | arr C a b => match lty f G d C, ltm f G d a, ltm f G d b with Some C', Some a', Some b' => Some (arr C' a' b') | _, _, _ => None end
  | eqv C a b => match lty f G d C, ltm f G d a, ltm f G d b with Some C', Some a', Some b' => Some (eqv C' a' b') | _, _, _ => None end
  | _ => None end end
with ltm (fuel : nat) (G : Ctx K) (d : leaf_data) (t : Tm K) {struct fuel} : option (Tm K) :=
  match fuel with 0 => None | S f =>
  match t with
  | var p => ovar (lpos d (s_entry p))
  | former k ix s =>
      match value 50 G t with
      | Some (Nd m cs) =>
          if mem m (l_rgroup d) && Nat.eqb (length cs) (length (l_ins d)) then
            let pts := map (fun j => match nth_error cs j with Some (Nd p []) => ovar (lpos d (s_entry p)) | _ => None end)
                           (seq (l_i d) (l_r d)) in
            let rest_ok := forallb (fun j => if andb (Nat.leb (l_i d) j) (Nat.ltb j (l_i d + l_r d)) then true
                              else match nth_error cs j with Some Lf => true | _ => false end) (seq 0 (length cs)) in
            match all_some pts, all_some (map (fun k => ovar (lpos d (s_obj k))) (seq 0 (S (S (l_r d))))), ovar (lpos d (s_entry m)) with
            | Some (p0 :: pts'), Some os, Some mh => if rest_ok then chain_comp os (p0 :: mh :: pts') else None
            | _, _, _ => None end
          else None
      | Some Lf => None
      | None =>
          match ix with
          | d_ctx D [] (d_ty A _) =>
              if is_plain k then
                let args := sub_terms s in
                match leafy D, lctx f D with
                | Some dD, Some D' =>
                    let same_shape := Nat.eqb (l_i dD) (l_i d) && Nat.eqb (l_r dD) (l_r d) && Nat.eqb (length (l_ins dD)) (length (l_ins d)) in
                    let sends := match nth_error args (l_root dD) with Some (var m) => mem m (l_rgroup d) | _ => false end &&
                      forallb (fun '(x, y) => match nth_error args x with Some (var y') => Nat.eqb y y' | _ => false end)
                              (combine (l_out dD :: l_ins dD) (l_out d :: l_ins d)) in
                    (* fail closed: the inner coherence must itself be a pattern of this case *)
                    match lty f D dD A,
                          all_some (map (fun sl => match sl with
                            | s_obj k => ovar (lpos d (s_obj k))
                            | s_root => ovar (lpos d s_root)
                            | s_entry e => match nth_error args e with Some a => ltm f G d a | None => None end end) (layout dD)) with
                    | Some A', Some args' => if same_shape && sends && leaf_counts D A dD && globular_accept D' A' then Some (coh_ rule_ D' A' (fold_left sub_extend args' sub_empty)) else None
                    | _, _ => None end
                | _, _ => None end
              else None
          | _ => None end end
  (* a CaTT coherence, such as a composite of cells: read its arguments *)
  | coh D A s =>
      (* an object argument is read off a map of D that has it as an end *)
      let args := sub_terms s in
      let one '(i, B) := match B with
        | star => match find (fun '(_, C) => match C with arr star (var a) (var b) => orb (Nat.eqb a i) (Nat.eqb b i) | _ => false end) (Multimap.entries D) with
            | Some (_, arr star (var a) (var b)) =>
                match lty f G d (subst_ty (arr star (var a) (var b)) s) with
                | Some (arr star a' b') => Some (if Nat.eqb a i then a' else b')
                | _ => None end
            | _ => None end
        | _ => match nth_error args i with Some t => ltm f G d t | None => None end end in
      option_map (fun ts => coh D A (fold_left sub_extend ts sub_empty)) (all_some (map one (Multimap.entries D)))
  end end
with lctx (fuel : nat) (G : Ctx K) {struct fuel} : option (Ctx K) :=
  match fuel with 0 => None | S f =>
  match leafy G with
  | Some d =>
      option_map (fun As => fold_left extend As empty)
        (all_some (map (fun sl => match sl with
           | s_obj _ => Some star
           | s_root => lmap_ty (lpos d (s_obj 1)) (lpos d (s_obj 2))
           | s_entry e => match lookup G e with Some B => lty f G d B | None => None end end) (layout d)))
  | None => None end end.
Definition leaf_case (G0 : Ctx K) (A0 : Ty K) : bool :=
  match leafy G0 with
  | Some d =>
      leaf_counts G0 A0 d &&
      match lctx 60 G0, lty 60 G0 d A0 with
      | Some G', Some A' => globular_accept G' A'
      | _, _ => false end
  | None => false end.

Definition tree_side (G0 : Ctx K) (A0 : Ty K) : bool := match A0 with
  | arr star _ _ => op_case G0 A0
  | arr B s t => coh_case G0 B s t || cell_case G0 B s t || vertex_case G0 A0 || leaf_case G0 A0
  | eqv B s t => coh_case G0 B s t || vertex_case G0 A0 || leaf_case G0 A0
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
  | mmh m => mm_rows mmh m ix end.
Definition tree_table : table K := {|
  term_rows := tree_rows;
  same_name := pname_eqb; same_name_sound := pname_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
