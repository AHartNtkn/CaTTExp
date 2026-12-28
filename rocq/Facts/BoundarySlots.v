(* Occurrence-sensitive decomposition of the kernel boundary of a node. *)
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import BoundaryFaces.
Import ListNotations.

(* Splitting at each occurrence retains repeated children as separate slots. *)
Fixpoint list_slots {A} (xs : list A) : list (list A * A * list A) :=
  match xs with
  | [] => []
  | x :: tail => ([], x, tail) ::
      map (fun '(pre, current, post) => (x :: pre, current, post)) (list_slots tail)
  end.

Definition name_boundary (D : look) c : list (bool * nat) :=
  match D c with
  | cell _ _ _ (var a) (var b) => [(false, b); (true, a)]
  | _ => []
  end.

Definition local_boundary D c Gs : list (bool * gcell) :=
  let q := Nat.odd (sum (degree D) (firstn (gap_of (view (D c))) Gs)) in
  map (fun '(sign, name) => (xorb sign q, GN name Gs)) (name_boundary D c).

Definition embedded_boundary D c (slot : list gcell * gcell * list gcell) : list (bool * gcell) :=
  let '(pre, G, post) := slot in
  let p := sum (degree D) pre in
  let q := Nat.odd (if length pre <? gap_of (view (D c)) then p else p + dim (view (D c))) in
  map (fun '(b,H) => (xorb b q, GN c (pre ++ H :: post))) (boundary D G).

Lemma boundary_node_slots D c Gs :
  boundary D (GN c Gs) =
    local_boundary D c Gs ++ flat_map (embedded_boundary D c) (list_slots Gs).
Proof.
  cbn [boundary]. f_equal.
  - unfold local_boundary, name_boundary.
    destruct (D c) as [|Xs Z|k h B t u]; [reflexivity|reflexivity|].
    cbn [view faces gap_of]. rewrite rev_app_distr. cbn [rev app].
    destruct t as [a| | | | | | | | |]; try reflexivity.
    destruct u as [b| | | | | | | | |]; reflexivity.
  - set (h := gap_of (view (D c))). set (d := dim (view (D c))).
    lazymatch goal with |- ?walk 0 [] 0 Gs = _ => set (go := walk) end.
    assert (each : forall rest pre,
      go (length pre) pre (sum (degree D) pre) rest =
        flat_map (fun '(prefix,G,suffix) => embedded_boundary D c (pre ++ prefix, G, suffix))
          (list_slots rest)).
    { induction rest as [|G rest IH]; intros pre; [reflexivity|].
      change (go (length pre) pre (sum (degree D) pre) (G :: rest)) with
        (embedded_boundary D c (pre,G,rest) ++
          go (S (length pre)) (pre ++ [G]) (sum (degree D) pre + degree D G) rest).
      cbn [list_slots flat_map]. rewrite app_nil_r. f_equal.
      rewrite <- sum_degree_snoc.
      replace (S (length pre)) with (length (pre ++ [G])) by (rewrite length_app; cbn [length]; lia).
      rewrite IH, !flat_map_concat_map, map_map.
      f_equal. apply map_ext. intros ((left,H),right).
      now rewrite <- app_assoc. }
    exact (each Gs []).
Qed.

Lemma list_slot_shape {A} (xs pre : list A) current post :
  In (pre,current,post) (list_slots xs) -> xs = pre ++ current :: post.
Proof.
  revert pre. induction xs as [|x xs IH]; intros pre; cbn [list_slots In].
  - contradiction.
  - intros [same|inside].
    + now injection same as <- <- <-.
    + apply in_map_iff in inside as (((pre', y), post') & same & found).
      injection same as <- <- <-. cbn [app]. now rewrite (IH _ found).
Qed.

Lemma list_slots_app {A} (a b : list A) :
  list_slots (a ++ b) =
    map (fun '(prefix,x,suffix) => (prefix,x,suffix ++ b)) (list_slots a) ++
    map (fun '(prefix,x,suffix) => (a ++ prefix,x,suffix)) (list_slots b).
Proof.
  induction a as [|x a IH]; cbn [app list_slots map].
  - transitivity (map (fun x => x) (list_slots b)); [symmetry; apply map_id|].
    apply map_ext. now intros [[pre current] post].
  - f_equal. rewrite IH, map_app, !map_map.
    f_equal; apply map_ext; now intros [[prefix current] suffix].
Qed.

Lemma list_slots_map {A B} (f : A -> B) xs :
  list_slots (map f xs) =
    map (fun '(prefix,x,suffix) => (map f prefix, f x, map f suffix)) (list_slots xs).
Proof.
  induction xs as [|x xs IH]; cbn [list_slots map]; [reflexivity|].
  rewrite IH, !map_map. f_equal. apply map_ext. now intros [[prefix current] suffix].
Qed.

Lemma flat_map_mapped {A B C} (f : B -> list C) (p : A -> B) xs :
  flat_map f (map p xs) = flat_map (fun x => f (p x)) xs.
Proof. induction xs; cbn [map flat_map]; [reflexivity|now rewrite IHxs]. Qed.
