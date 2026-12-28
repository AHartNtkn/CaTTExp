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
   case asks for the same of the type of the maps under a type of cells, in any
   dimension ([coh_case]): over a tree with no cells every cell is an identity.

   Cells at one vertex ([cell_case]): a chain of 2-cells between nodes of
   the same type, so whiskering a cell (or a vertical composite of cells) by
   the rest of the tree is the operation case at s ⇒ t, in the gap its type
   names ([cell_gap]). [word_case], the input word (spec/kernel-summary.md §5,
   notes/one-pasting-rule.md §3 step 1): cells at any vertices of one tree,
   each vertex's cells, of any dimension, standing in one gap of it. The word
   is the in-order traversal of the tree, a vertex's first gap and then, for
   each input, the word of the tree there followed by the gap after it. The
   vertices that carry cells, and the vertices with no cells in a gap
   strictly between them, are the columns of a CaTT chain Θ′ = o₀, o₁, Θ₀,
   o₂, Θ₁, …, in the order of the word, and the rest of the tree whiskers the
   chain. Θ′ is put in pasting order (PasteOrder.canonical) and the globular
   rule decides; the type of the cell must name the gap of the block of
   shapes in the tree (the number of inputs after it), and a vertex whose
   cells are all of type ≡ may stand in any of its gaps. So the type of a
   cell is the total cell of the Gray tensor of the shapes in the order of
   the word: of two cells, the one later in the word is first in the source.
   Not here yet: contexts
   where one object is the edge of several nodes (f, f′, h : (X ▸ X),
   α : f ⇒ f′ gives no f ; h ⇒ f′ ; h here): a tree context has a variable
   for each edge, as for the operation case, so these are refused
   (incomplete, not unsound). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require PasteOrder.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.Multimap Core.PlanarRule.
From CaTTExp Require Core.ContractStrict.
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
(* The argument at entry n of Γ₀, which is an entry of Δ *)
Definition kept (keep s : Sub K) (n : nat) : option (Tm K) := match nth_error (sub_terms keep) n with Some (var m) => nth_error (sub_terms s) m | _ => None end.
(* The value of a map term over G: a planar tree whose vertices are G's nodes. A coherence is
   read at its contraction (Γ₀, A₀), as on the sheet (§5): Δ may have entries of type ≡, and
   the terms for them have the value of an identity, so they are not in the tree (S146). *)
Fixpoint value (fuel : nat) (G : Ctx K) (t : Tm K) {struct fuel} : option tr := match fuel with 0 => None | S f =>
  match t with
  | var n => match lookup G n with
      | Some B => match node_io B with Some (xs, _) => Some (Nd n (repeat Lf (length xs))) | None => None end
      | None => None end
  | former k (d_ctx D [] (d_ty A (d_ctx G0 [] (d_ty A0 (d_sub keep d_nil))))) s =>
      if is_plain k && op_case G0 A0 then
        match total G0 [] with
        | Some (tree, _, _) => replace (fun n => match kept keep s n with Some a => value f G a | None => None end) tree
        | None => None end
      else None
  | former k0 d_nil s => match view_ k0 with Some (mm_psub a b c) => let args := sub_terms s in
      match nth_error args (a + c + b + 3), nth_error args (a + c + b + 4) with
      | Some ft, Some gt => match value f G ft, value f G gt with
          | Some fv, Some gv =>
              (* g goes into the a-th leaf of f, and into no other: nth_leaf counts
                 down from a + 1, fills the leaf where it reaches 1, and 0 then means
                 done (before 2026-12-27 it filled every leaf from the a-th on, which
                 typed f ∘ (g, 1) ≡ f ∘ (g, g), Core/PlanarSubstValue.v) *)
              let fix nth_leaf (i : nat) (t : tr) : option (tr * nat) := match t with
                | Lf => match i with 0 => Some (Lf, 0) | S 0 => Some (gv, 0) | S j => Some (Lf, j) end
                | Nd n cs => let fix go (cs : list tr) (i : nat) : option (list tr * nat) := match cs with
                    | [] => Some ([], i)
                    | c :: cs => match nth_leaf i c with Some (c', j) => match go cs j with Some (cs', k) => Some (c' :: cs', k) | None => None end | None => None end end in
                    match go cs i with Some (cs', j) => Some (Nd n cs', j) | None => None end end in
              match nth_leaf (S a) fv with Some (v, _) => Some v | None => None end
          | _, _ => None end
      | _, _ => None end
      | _ => None end
  | _ => None end end.

(* The depth of a term, the fuel that [value] needs: each step of [value] goes into the
   arguments of a former, and a variable takes one step. [vvalue] reads a term with that
   fuel, so no term is refused for its depth (before 2026-12-27 the fuel was 50, and a
   composite of 50 or more planar substitutions had no value). *)
Fixpoint tdepth (t : Tm K) : nat := match t with former _ _ s => S (sdepth s) | _ => 1 end
with sdepth (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend r t => Nat.max (sdepth r) (tdepth t) end.
Definition vvalue (G : Ctx K) (t : Tm K) : option tr := value (tdepth t) G t.

Lemma kept_in keep s n a : kept keep s n = Some a -> In a (sub_terms s).
Proof. unfold kept. destruct (nth_error (sub_terms keep) n) as [[m| |]|]; try discriminate. apply nth_error_In. Qed.
Lemma sub_terms_depth s a : In a (sub_terms s) -> tdepth a <= sdepth s.
Proof.
  induction s as [|r IH t]; cbn [sub_terms sdepth]; [intros []|]. rewrite in_app_iff. intros [i|[<-|[]]]; [specialize (IH i)|]; lia.
Qed.
Lemma all_some_more (g h : tr -> option tr) cs cs' : (forall c w, In c cs -> g c = Some w -> h c = Some w) ->
  all_some (map g cs) = Some cs' -> all_some (map h cs) = Some cs'.
Proof.
  revert cs'. induction cs as [|c cs IH]; intros cs' e; cbn; [auto|]. destruct (g c) as [w|] eqn:gc; [|discriminate].
  rewrite (e c w (or_introl eq_refl) gc). destruct (all_some (map g cs)) as [l|] eqn:a; [|discriminate]. cbn. intros [= <-].
  now rewrite (IH l (fun c' w' i => e c' w' (or_intror i)) eq_refl).
Qed.
Lemma replace_more (g h : nat -> option tr) : (forall n w, g n = Some w -> h n = Some w) -> forall t v, replace g t = Some v -> replace h t = Some v.
Proof.
  intros e. fix IH 1. intros [|n cs] v; cbn; [auto|]. destruct (g n) as [u|] eqn:gn; [|discriminate]. rewrite (e n u gn).
  destruct (all_some (map (replace g) cs)) as [cs'|] eqn:a; [|discriminate].
  assert (a' : all_some (map (replace h) cs) = Some cs').
  { revert cs' a. induction cs as [|c cs IHc]; intros cs' a; cbn in *; [exact a|]. destruct (replace g c) as [w|] eqn:rc; [|discriminate].
    rewrite (IH c w rc). destruct (all_some (map (replace g) cs)) as [l|] eqn:al; [|discriminate]. cbn in a. injection a as <-.
    now rewrite (IHc l eq_refl). }
  now rewrite a'.
Qed.
(* More fuel, or fuel at least the depth, gives the same value *)
Lemma value_more f : forall G t v f', value f G t = Some v -> f <= f' \/ tdepth t <= f' -> value f' G t = Some v.
Proof.
  induction f as [|f IH]; intros G t v f' e le; [discriminate e|]. destruct f' as [|f'].
  { exfalso. destruct le as [le|le]; [lia|destruct t; cbn in le; lia]. }
  destruct t as [i| |k ix s]; cbn [value] in *; [exact e|discriminate e|].
  assert (sub : forall a w, In a (sub_terms s) -> value f G a = Some w -> value f' G a = Some w).
  { intros a w i ea. apply (IH G a w f' ea). destruct le as [le|le]; [left; lia|right]. cbn [tdepth] in le. pose proof (sub_terms_depth s a i). lia. }
  destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |];
    try (destruct (view_ k) as [[| |a b c]|]; try discriminate e).
  all: try discriminate e.
  all: try (destruct (nth_error (sub_terms s) (a + c + b + 3)) as [ft|] eqn:nf; [|discriminate e];
            destruct (nth_error (sub_terms s) (a + c + b + 4)) as [gt|] eqn:ng; [|discriminate e];
            destruct (value f G ft) as [fv|] eqn:vf; [|discriminate e]; destruct (value f G gt) as [gv|] eqn:vg; [|discriminate e];
            rewrite (sub ft fv (nth_error_In _ _ nf) vf), (sub gt gv (nth_error_In _ _ ng) vg); exact e).
all: revert e; destruct (is_plain k && op_case G0 A0); [|discriminate]; destruct (total G0 []) as [[[tree ?] ?]|]; [|discriminate]; apply replace_more.
  all: intros nn w; destruct (kept keep s nn) as [aa|] eqn:na; [apply sub; exact (kept_in _ _ _ _ na)|auto].
Qed.
Lemma vvalue_of f G t v : value f G t = Some v -> vvalue G t = Some v.
Proof. intros e. apply (value_more f G t v (tdepth t) e). now right. Qed.
Fixpoint tr_eqb (t u : tr) : bool := match t, u with
  | Lf, Lf => true
  | Nd n cs, Nd m ds => Nat.eqb n m && (fix go cs ds := match cs, ds with
      | [], [] => true | c :: cs, d :: ds => tr_eqb c d && go cs ds | _, _ => false end) cs ds
  | _, _ => false end.

(* The coherence case over a tree with no cells: a type of any dimension above the maps from
   the leaves to the root ([maps_under]). Its sides are not read, since there is nothing to
   compare. The row asks that the type be well formed, with coherence heads and the heads of
   PlanarRule.v's [extra_with] only, and each object is the output of at most one node and an
   input of at most one. So a map from the leaves to the root is the tree of the context, with
   every node used once; and a cell is an identity, because there is no cell to build another
   from. Before 2026-12-28 the case was for two maps only, with their values compared. It refused
   every coherence between cells. It also read contexts where an object is the edge of several
   places, such as x, y, z, f : x → y, m : (x, y ▸ z), which are no pasting contexts of the
   sheet and are refused now; a cell there is a coherence over the linear tree at repeated
   arguments (Core/PlanarSubstValue.v; notes/open-issues.md S148). *)
Fixpoint maps_under (B : Ty K) : Ty K := match B with
  | arrg star _ _ _ | star => B | arrg C _ _ _ | eqv C _ _ => maps_under C end.
Definition coh_case (G0 : Ctx K) (B : Ty K) : bool := op_case G0 (maps_under B).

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
      match node_io B, total G0 (tl path), total G0 (removelast path), vvalue G0 s, vvalue G0 t with
      | Some (xs, z), Some (ts, ls, r), Some (tg, ls', r'), Some v, Some w =>
          list_eqb xs ls && list_eqb xs ls' && Nat.eqb z r && Nat.eqb z r' && tr_eqb v ts && tr_eqb w tg
      | _, _, _, _, _ => false end
  | _, _ => false end.

(* ** The input word (spec ch. 8; spec/kernel-summary.md §5, "Planar pasting contexts").

   A vertex is an object y with the nodes (X⃗ ▸ y) and the cells above them: a
   globular pasting context Θ_y whose lowest cells are those nodes, and whose
   other cells stand in one gap g_y of (X⃗ ▸ y). The input word lists, from left
   to right, the inputs of the tree and each vertex's shape ⟦Θ_y⟧ in its gap: a
   vertex is read as its first gap, then for each of its inputs the word of the
   subtree there and the gap after that input ([word_of]). The shapes must stand
   together, with no input between them. The type is then a cell in the gap where
   they stand (Syntax.v counts it by the inputs after it), and its boundary is that
   of the total cell of the shapes in the order of the word.

   The total cell is read as the chain of the vertices in the order of the word,
   each with its Θ_y in a column of its own (notes/one-pasting-rule.md §3, step 1):
   the CaTT context Θ′ = o₀, o₁, Θ₀, o₂, Θ₁, …, o_m, Θ_{m−1}, each node of the k-th
   vertex an arrow o_k → o_{k+1}. A vertex without cells that has a gap strictly
   between two shapes is a column too, at the first such gap, with its node alone.
   The other vertices are the rest of the tree, by which the chain is whiskered.
   The type is read through the chain: a map, whose tree must be the tree of the
   context, as the composite of its nodes at the columns in order; a plain
   coherence over another tree context as the coherence over the same chain, each
   of its vertices sent to the columns that its argument covers; a CaTT coherence
   by its arguments. Θ′ is put in its pasting order (PasteOrder.v, canonical) and
   the globular rule decides. A vertex whose cells all have type ≡ has no gap of
   its own, and each of its gaps is tried. *)
Fixpoint index_of (x : nat) (xs : list nat) : option nat := match xs with
  | [] => None | y :: ys => if Nat.eqb x y then Some 0 else option_map S (index_of x ys) end.
Definition io_eqb (a b : list nat * nat) : bool := list_eqb (fst a) (fst b) && Nat.eqb (snd a) (snd b).
(* p₀ ; p₁ ; … as nested composites, with the objects of the chain:
   acc : o0 → o, the rest of the objects os after o and the maps ts after acc *)
Fixpoint chain_go (o0 o : Tm K) (acc : Tm K) (os ts : list (Tm K)) : option (Tm K) := match ts, os with
  | [], [] => Some acc
  | t :: ts, o' :: os => chain_go o0 o' (then_ star o0 o o' acc t) os ts
  | _, _ => None end.
Definition chain_comp (os : list (Tm K)) (ts : list (Tm K)) : option (Tm K) := match os, ts with
  | o0 :: o1 :: os, t :: ts => chain_go o0 o1 t os ts
  | _, _ => None end.
Definition gap_pos (n g : nat) : nat := match g with 0 => 0 | 1 => n | S (S k) => S k end.
Definition gap_valid (n g : nat) : bool := Nat.leb g 1 || Nat.ltb (g - 1) n.
(* The type of maps under the cells of a cell type, and the gap of its lowest cells *)
Fixpoint wbase (B : Ty K) : option (list nat * nat) := match B with
  | arrg star _ _ _ => node_io B | arrg C _ _ _ | eqv C _ _ => wbase C | star => None end.
Fixpoint wgap (B : Ty K) : option nat := match B with
  | arrg C _ _ g => match C with arrg star _ _ _ => Some g | _ => wgap C end
  | eqv C _ _ => wgap C | star => None end.
Definition wcell (B : Ty K) : bool := match B with star | arrg star _ _ _ => false | _ => true end.
Definition out_of (B : Ty K) : option nat := option_map snd (wbase B).
Fixpoint firsts (xs : list nat) (seen : list nat) : list nat := match xs with
  | [] => [] | x :: xs => if mem x seen then firsts xs seen else x :: firsts xs (x :: seen) end.
Fixpoint first_some {A B : Type} (f : A -> option B) (xs : list A) : option B := match xs with
  | [] => None | x :: xs => match f x with Some b => Some b | None => first_some f xs end end.

Inductive witem := w_obj | w_gap (n k : nat).
Fixpoint word_of (t : tr) : list witem := match t with
  | Lf => [w_obj]
  | Nd n cs => w_gap n 0 :: (fix go (cs : list tr) (k : nat) : list witem := match cs with
      | [] => [] | c :: cs => word_of c ++ w_gap n (S k) :: go cs (S k) end) cs 0 end.
Definition is_obj (x : witem) : bool := match x with w_obj => true | _ => false end.
Fixpoint tr_map (f : nat -> nat) (t : tr) : tr := match t with Lf => Lf | Nd n cs => Nd (f n) (map (tr_map f) cs) end.

(* The parts of a tree context: its vertices (by their outputs), the first node of
   each, and its tree with the other nodes left out *)
Record wparts := { w_tree : tr; w_leaves : list nat; w_root : nat; w_rep : nat -> nat; w_outs : list nat }.
Definition vout (G : Ctx K) (n : nat) : option nat := match lookup G n with Some B => out_of B | None => None end.
Definition rep_of (G : Ctx K) (y : nat) : option (nat * (list nat * nat)) := find (fun '(_, (_, y')) => Nat.eqb y y') (all_nodes G).
Definition in_vertex (G : Ctx K) (y : nat) : list nat :=
  map fst (filter (fun '(_, B) => match out_of B with Some y' => Nat.eqb y y' | None => false end) (es G)).
Definition has_cells (G : Ctx K) (y : nat) : bool := existsb (fun e => match lookup G e with Some B => wcell B | None => false end) (in_vertex G y).
Definition wparts_of (G : Ctx K) : option wparts :=
  let ns := all_nodes G in
  let outs := firsts (map (fun '(_, (_, y)) => y) ns) [] in
  let rep n := match vout G n with Some y => match rep_of G y with Some (r, _) => r | None => n end | None => n end in
  let drop := map fst (filter (fun '(i, _) => negb (Nat.eqb (rep i) i)) ns) in
  (* every entry is an object, a node or a cell above the nodes of a vertex, and the nodes of a vertex have one type *)
  if Nat.eqb (length (objs G) + length (filter (fun '(_, B) => match B with star => false | _ =>
        match out_of B with Some y => mem y outs | None => false end end) (es G))) (length (es G)) &&
     forallb (fun '(_, io) => match rep_of G (snd io) with Some (_, io') => io_eqb io io' | None => false end) ns
  then match total G drop with Some (t, ls, z) => Some {| w_tree := t; w_leaves := ls; w_root := z; w_rep := rep; w_outs := outs |} | None => None end
  else None.

(* The chain: its slots, and the reading of types and terms through it *)
Inductive wslot := ws_obj (j : nat) | ws_entry (e : nat).
Definition wslot_eqb (x y : wslot) : bool := match x, y with
  | ws_obj j, ws_obj k => Nat.eqb j k | ws_entry e, ws_entry f => Nat.eqb e f | _, _ => false end.
Fixpoint wslot_index (x : wslot) (xs : list wslot) : option nat := match xs with
  | [] => None | y :: ys => if wslot_eqb x y then Some 0 else option_map S (wslot_index x ys) end.
(* o₀, o₁, the entries of the vertex at column 0, o₂, those at column 1, … *)
Definition wlayout (G : Ctx K) (cols : list nat) : list wslot :=
  ws_obj 0 :: flat_map (fun j => ws_obj (S j) :: map ws_entry (match nth_error cols j with Some y => in_vertex G y | None => [] end)) (seq 0 (length cols)).
Record wenv := { e_io : list nat * nat; e_col : nat -> option nat; e_slot : nat -> option nat; e_obj : nat -> nat; e_m : nat; e_parts : wparts; e_cols : list nat }.
Definition make_env (G : Ctx K) (p : wparts) (cols : list nat) : wenv :=
  let l := wlayout G cols in
  {| e_io := (w_leaves p, w_root p); e_col := fun y => index_of y cols; e_slot := fun e => wslot_index (ws_entry e) l;
     e_obj := fun j => match wslot_index (ws_obj j) l with Some i => i | None => 0 end; e_m := length cols; e_parts := p; e_cols := cols |}.
Definition chain_of (env : wenv) (ns : list (Tm K)) : option (Tm K) :=
  match ns with [n] => Some n | _ => chain_comp (map (fun j => var (e_obj env j)) (seq 0 (S (e_m env)))) ns end.
(* Θ′ in its pasting order, with the type and the arguments renamed *)
Definition sorted_reading (Th : Ctx K) (A : Ty K) : Ctx K * Ty K * list nat :=
  let xs := PasteOrder.canonical no_name (plain_ctx Th) in
  let ren := arguments (map (fun i => var (index_in i xs)) (seq 0 (len Th))) in
  (context (map (fun x => subst_ty (entry Th x) ren) xs), subst_ty A ren, xs).
(* The fuel that [wty] needs: each step of [wty] or [wtm] goes to a part, or to a type built
   from parts, of smaller [ydepth]/[mdepth]. A former or a coherence counts its index and its
   arguments together, so a type of its context with the arguments put in
   ([subst_ty Bn s]) is still smaller; Core/PlanarWordFuel.v proves that this fuel is enough. Before 2026-12-28 the fuel
   was 60, which refused a reading nested about 59 deep (notes/open-issues.md S140). *)
Fixpoint ydepth (A : Ty K) : nat := match A with
  | star => 1 | arrg C a b _ | eqv C a b => S (Nat.max (ydepth C) (Nat.max (mdepth a) (mdepth b))) end
with mdepth (t : Tm K) : nat := match t with
  | var _ => 1 | coh D A s => S (cdepth D + ydepth A + udepth s) | former _ ix s => S (ddepth ix + udepth s) end
with cdepth (D : Ctx K) : nat := match D with empty => 0 | extend D A => S (Nat.max (cdepth D) (ydepth A)) end
with udepth (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend s t => Nat.max (udepth s) (mdepth t) end
with ddepth (ix : Data K) : nat := match ix with
  | d_nil => 0 | d_ctx D _ r => Nat.max (cdepth D) (ddepth r) | d_ty A r => Nat.max (ydepth A) (ddepth r)
  | d_tm t r => Nat.max (mdepth t) (ddepth r) | d_sub s r => Nat.max (udepth s) (ddepth r) end.
Definition wfuel (G : Ctx K) (A : Ty K) : nat := Nat.max (cdepth G) (ydepth A).
Fixpoint wty (fuel : nat) (G : Ctx K) (env : wenv) (B : Ty K) {struct fuel} : option (Ty K) :=
  match fuel with 0 => None | S f =>
  match B with
  | arrg star _ _ 0 => match node_io B with
      | Some io => if io_eqb io (e_io env) then Some (arr star (var (e_obj env 0)) (var (e_obj env (e_m env))))
          else match e_col env (snd io) with Some j => Some (arr star (var (e_obj env j)) (var (e_obj env (S j)))) | None => None end
      | None => None end
  | arrg C a b _ => match wty f G env C, wtm f G env a, wtm f G env b with Some C', Some a', Some b' => Some (arr C' a' b') | _, _, _ => None end
  | eqv C a b => match wty f G env C, wtm f G env a, wtm f G env b with Some C', Some a', Some b' => Some (eqv C' a' b') | _, _, _ => None end
  | star => None end end
with wtm (fuel : nat) (G : Ctx K) (env : wenv) (t : Tm K) {struct fuel} : option (Tm K) :=
  match fuel with 0 => None | S f =>
  match t with
  | var p => option_map var (e_slot env p)
  | _ =>
    match vvalue G t with
    | Some v =>
        (* a map: the tree of the context, and its nodes at the columns in order *)
        let p := e_parts env in
        if tr_eqb (tr_map (w_rep p) v) (w_tree p) then
          match all_some (map (fun y => match find (fun n => match vout G n with Some y' => Nat.eqb y y' | None => false end) (tr_nodes v) with
                                   Some n => option_map var (e_slot env n) | None => None end) (e_cols env)) with
          | Some ns => chain_of env ns | None => None end
        else None
    | None =>
    match t with
    (* read at its contraction (Γ₀, A₀), as [value] does: D and A are those, and s the arguments that are kept *)
    | former k (d_ctx _ [] (d_ty _ (d_ctx D [] (d_ty A (d_sub keep d_nil))))) s0 =>
        if is_plain k then
          match all_some (map (kept keep s0) (seq 0 (sub_len keep))) with None => None | Some given =>
          let s := fold_left sub_extend given sub_empty in
          let args := sub_terms s in
          let objs_here := map (e_obj env) (seq 0 (S (e_m env))) in
          match wparts_of D with
          | Some pD =>
              (* the columns from a to b that a vertex of D covers, read off the type of
                 its first node; or none, for a node without cells sent to the rest *)
              let span y := match rep_of D y with
                | Some (n, _) => match lookup D n, nth_error args n with
                    | Some Bn, Some an =>
                        match wty f G env (subst_ty Bn s) with
                        | Some (arrg star (var a) (var b) 0) =>
                            match index_of a objs_here, index_of b objs_here with Some ja, Some jb => Some (Some (ja, jb)) | _, _ => None end
                        | _ => match an with
                            | var mm => match vout G mm with
                                | Some ym => match e_col env ym with
                                    | None => if has_cells D y then None else Some None
                                    | Some _ => None end
                                | None => None end
                            | _ => None end end
                    | _, _ => None end
                | None => None end in
              match all_some (map (fun y => option_map (fun sp => (y, sp)) (span y)) (w_outs pD)) with
              | Some sps =>
                  let inside := flat_map (fun '(y, sp) => match sp with Some (a, b) => [(a, b, y)] | None => [] end) sps in
                  (* the vertices of D that cover columns, in the order of the chain, cover it with no gap *)
                  let ordered := flat_map (fun j => match find (fun '(a, _, _) => Nat.eqb a j) inside with Some c => [c] | None => [] end) (seq 0 (e_m env)) in
                  let fix tiles (j : nat) (xs : list (nat * nat * nat)) : bool := match xs with
                    | [] => Nat.eqb j (e_m env) | (a, b, _) :: xs => Nat.eqb a j && Nat.ltb a b && tiles b xs end in
                  if tiles 0 ordered && Nat.eqb (length ordered) (length inside) &&
                     (* as in word_reading: a vertex of D outside the columns has one node *)
                     forallb (fun '(y, sp) => match sp with Some _ => true | None => Nat.eqb (length (in_vertex D y)) 1 end) sps then
                    let colsD := map (fun '(_, _, y) => y) ordered in
                    let starts := map (fun '(a, _, _) => a) ordered in
                    let envD := make_env D pD colsD in
                    let lD := wlayout D colsD in
                    match all_some (map (fun sl => match sl with
                             | ws_obj _ => Some star
                             | ws_entry e => match lookup D e with Some Be => wty f D envD Be | None => None end end) lD),
                          wty f D envD A,
                          all_some (map (fun sl => match sl with
                             | ws_obj j => Some (var (e_obj env (match nth_error starts j with Some a => a | None => e_m env end)))
                             | ws_entry e => match nth_error args e with Some a => wtm f G env a | None => None end end) lD) with
                    | Some Ts, Some A', Some args' =>
                        let '(Th, A'', xs) := sorted_reading (fold_left extend Ts empty) A' in
                        if globular_accept Th A'' then
                          Some (coh_ rule_ Th A'' (arguments (map (fun x => match nth_error args' x with Some a => a | None => var 0 end) xs)))
                        else None
                    | _, _, _ => None end
                  else None
              | None => None end
          | None => None end end
        else None
    (* a CaTT coherence, such as a composite of cells: read its arguments. An object
       argument is read off a map of D that has it as an end. *)
    | coh D A s =>
        let args := sub_terms s in
        let one '(i, B) := match B with
          | star => match find (fun '(_, C) => match C with arrg star (var a) (var b) 0 => orb (Nat.eqb a i) (Nat.eqb b i) | _ => false end) (Multimap.entries D) with
              | Some (_, arrg star (var a) (var b) 0) =>
                  match wty f G env (subst_ty (arr star (var a) (var b)) s) with
                  | Some (arrg star a' b' 0) => Some (if Nat.eqb a i then a' else b')
                  | _ => None end
              | _ => None end
          | _ => match nth_error args i with Some t => wtm f G env t | None => None end end in
        option_map (fun ts => coh D A (fold_left sub_extend ts sub_empty)) (all_some (map one (Multimap.entries D)))
    | _ => None end end end end.

(* Where the shape of a vertex may stand, as the inputs of its first node before it *)
Definition shape_places (G : Ctx K) (y : nat) : option (nat * list nat) :=
  match rep_of G y with
  | Some (n, (xs, _)) =>
      let w := length xs in
      let gs := flat_map (fun e => match lookup G e with Some B => if wcell B then match wgap B with Some g => [g] | None => [] end else [] | None => [] end) (in_vertex G y) in
      match gs with
      | [] => Some (n, seq 0 (S w))
      | g :: _ => if forallb (Nat.eqb g) gs && gap_valid w g then Some (n, [w - gap_pos w g]) else None end
  | None => None end.
Fixpoint assignments (l : list (nat * list nat)) : list (list (nat * nat)) := match l with
  | [] => [[]] | (n, ks) :: l => flat_map (fun k => map (cons (n, k)) (assignments l)) ks end.
Definition shape_at (asg : list (nat * nat)) (x : witem) : bool := match x with
  | w_gap n k => existsb (fun '(n', k') => Nat.eqb n n' && Nat.eqb k k') asg | w_obj => false end.
(* The columns (vertices, in the order of the word) for the shapes placed by asg, the
   inputs after the shapes and all the inputs; None if an input stands between them *)
Definition wcolumns (G : Ctx K) (p : wparts) (asg : list (nat * nat)) : option (list nat * nat * nat) :=
  let W := word_of (w_tree p) in
  let at_ i := nth i W w_obj in
  let sh := filter (fun i => shape_at asg (at_ i)) (seq 0 (length W)) in
  match sh with
  | [] => None
  | first :: _ =>
      let last := List.last sh first in
      let between i := Nat.ltb first i && Nat.ltb i last in
      if existsb (fun i => between i && is_obj (at_ i)) (seq 0 (length W)) then None else
      let pick i := match at_ i with
        | w_gap n _ => match vout G n with
            | Some y => if shape_at asg (at_ i) || (between i && negb (has_cells G y)) then [y] else []
            | None => [] end
        | w_obj => [] end in
      Some (firsts (flat_map pick (seq first (S (last - first)))) [], length (filter is_obj (skipn last W)), length (filter is_obj W)) end.
(* The reading Θ′, A′ of a pattern, and for each entry of Θ′ the entry of G0 that it is *)
Definition word_reading (G0 : Ctx K) (A0 : Ty K) : option (Ctx K * Ty K * list (option nat)) :=
  if negb (wcell A0) then None else
  match wparts_of G0, wbase A0 with
  | Some p, Some io =>
      if negb (io_eqb io (w_leaves p, w_root p)) then None else
      match all_some (map (shape_places G0) (filter (has_cells G0) (w_outs p))) with
      | Some places =>
          first_some (fun asg =>
            match wcolumns G0 p asg with
            | Some (cols, after, n) =>
                (* a vertex outside the columns is not read, so it has one node: the
                   node that the tree keeps. Two parallel nodes there, g and g', would be
                   read as one, and f ; g ⇒ f' ; g' would be typed from f ⇒ f' (S136). *)
                if forallb (fun y => mem y cols || Nat.eqb (length (in_vertex G0 y)) 1) (w_outs p) &&
                   match wgap A0 with Some g => gap_valid n g && Nat.eqb (gap_pos n g) after | None => true end then
                  let env := make_env G0 p cols in
                  let l := wlayout G0 cols in
                  match all_some (map (fun sl => match sl with
                           | ws_obj _ => Some star
                           | ws_entry e => match lookup G0 e with Some B => wty (wfuel G0 A0) G0 env B | None => None end end) l),
                        wty (wfuel G0 A0) G0 env A0 with
                  | Some Ts, Some A' =>
                      let '(Th, A'', xs) := sorted_reading (fold_left extend Ts empty) A' in
                      if globular_accept Th A'' then
                        Some (Th, A'', map (fun x => match nth_error l x with Some (ws_entry e) => Some e | _ => None end) xs)
                      else None
                  | _, _ => None end
                else None
            | None => None end) (assignments places)
      | None => None end
  | _, _ => None end.
Definition word_case (G0 : Ctx K) (A0 : Ty K) : bool := match word_reading G0 A0 with Some _ => true | None => false end.
(* cell_case reads a chain of cells in the last gap of their vertex: the type is in the
   gap where that one stands in the tree *)
Definition cell_gap (G0 : Ctx K) (g : nat) : bool :=
  match cells G0, wparts_of G0 with
  | (_, (a, _)) :: _, Some p => match vout G0 a with
      | Some y => match rep_of G0 y with
          | Some (r, (xs, _)) =>
              let W := word_of (w_tree p) in let n := length (filter is_obj W) in
              match first_some (fun i => match nth i W w_obj with w_gap r' k => if Nat.eqb r r' && Nat.eqb k (length xs) then Some i else None | w_obj => None end) (seq 0 (length W)) with
              | Some i => gap_valid n g && Nat.eqb (gap_pos n g) (length (filter is_obj (skipn i W)))
              | None => false end
          | None => false end
      | None => false end
  | _, _ => false end.

Definition tree_side (G0 : Ctx K) (A0 : Ty K) : bool := match A0 with
  | arrg star _ _ 0 => op_case G0 A0
  | arrg B s t g => coh_case G0 B || (cell_case G0 B s t && cell_gap G0 g) || word_case G0 A0
  | eqv B _ _ => coh_case G0 B || word_case G0 A0
  | _ => false end.
(* A pattern of the globular rule: coherence heads only, in Γ₀ and A₀ and in the
   Δ and A of each coherence in them, and no cell in another gap than the last.
   There the planar rule is the globular one, literally, as on the sheet (§5,
   "With one input, T is a chain and this is §2"): the planar side does not read
   it. This is the claim (H) of notes/open-issues.md S129, by construction. *)
Definition classic (G0 : Ctx K) (A0 : Ty K) : bool :=
  ContractStrict.wm_ctx rule_ same true G0 && ContractStrict.wm_ty rule_ same true A0.
Definition tree_accept (G0 : Ctx K) (A0 : Ty K) : bool :=
  globular_half_with rule_ same G0 A0 || (negb (classic G0 A0) && tree_side G0 A0).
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
Definition coh_case := Generic.coh_case view.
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
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := mm_width view; width_subst := mm_width_subst view; width_former := mm_width_former view |}.
