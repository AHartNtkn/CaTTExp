From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From CaTTExp.FreeStructure Require Import Syntax Pasting.
Import ListNotations.

(* Batanin trees and the Finster–Mimram pasting contexts they generate.

   A forest is a list of edges, each with the forest above it. It is written
   as a binary tree: br c rest is a first edge, with forest c above it,
   followed by the edges of rest. The context of a forest over a dangling
   cell x : A lists, for each edge, the new target y : A and the cell
   f : x -> y, then the context of the forest above f (rule pse), and goes
   back down to y (rule psd). The root is the object 0 : star.

   This file proves: the context of a forest is a pasting context; every
   pasting context is the context of exactly one forest, which [parse]
   computes. *)

Inductive forest := leaf | br (c rest : forest).

Fixpoint edges (f : forest) : nat :=
  match f with leaf => 0 | br c rest => S (edges c + edges rest) end.

Section Contexts.
Context {K : Type}.

Fixpoint gen (f : forest) (A : Ty K) (x : nat) (G : Ctx K) : Ctx K * nat :=
  match f with
  | leaf => (G, x)
  | br c rest =>
      let y := len G in
      let B := arr A (var x) (var y) in
      gen rest A y (fst (gen c B (S y) (extend (extend G A) B)))
  end.

Definition root : Ctx K := extend empty star.
Definition ctx_of (f : forest) : Ctx K := fst (gen f star 0 root).

Lemma gen_dangling f : forall A x G,
  dangling G x A -> dangling (fst (gen f A x G)) (snd (gen f A x G)) A.
Proof.
  induction f as [|c IHc rest IHr]; intros A x G d; simpl; [exact d|].
  apply IHr. exact (psd _ _ A x (len G) (IHc _ _ _ (pse G x A d))).
Qed.

Theorem ctx_of_pasting f : pasting (ctx_of f).
Proof. unfold ctx_of. eapply ps. apply gen_dangling. exact pss. Qed.

Lemma gen_len f : forall (A : Ty K) x G, len (fst (gen f A x G)) = len G + 2 * edges f.
Proof.
  induction f as [|c IHc rest IHr]; intros A x G; simpl; [lia|].
  rewrite IHr, IHc. simpl. lia.
Qed.

Lemma ctx_of_len f : len (ctx_of f) = S (2 * edges f).
Proof. unfold ctx_of. now rewrite gen_len. Qed.

(* The pasting rules as moves: true is pse, false is psd. *)
Definition state := (Ctx K * nat * Ty K)%type.

Definition step (b : bool) (s : state) : state :=
  match s with
  | (G, x, A) =>
      if b then
        (extend (extend G A) (arr A (var x) (var (len G))), S (len G),
         arr A (var x) (var (len G)))
      else match A with
           | arr B _ (var y) => (G, y, B)
           | _ => s
           end
  end.

Definition run (w : list bool) (s : state) : state :=
  fold_left (fun s b => step b s) w s.

Fixpoint word (f : forest) : list bool :=
  match f with leaf => [] | br c rest => true :: word c ++ false :: word rest end.

Lemma run_word f : forall G x A,
  run (word f) (G, x, A) = (fst (gen f A x G), snd (gen f A x G), A).
Proof.
  induction f as [|c IHc rest IHr]; intros G x A; [reflexivity|].
  unfold run. cbn [word fold_left]. rewrite fold_left_app. cbn [fold_left].
  fold (run (word c)). simpl step. rewrite IHc. simpl step.
  fold (run (word rest)). rewrite IHr. reflexivity.
Qed.

End Contexts.

(* Heights: ok h w is the height after w from h, if it never goes below 0. *)
Fixpoint ok (h : nat) (w : list bool) : option nat :=
  match w with
  | [] => Some h
  | true :: w' => ok (S h) w'
  | false :: w' => match h with 0 => None | S h' => ok h' w' end
  end.

Lemma ok_app h u v :
  ok h (u ++ v) = match ok h u with Some m => ok m v | None => None end.
Proof.
  revert h. induction u as [|[|] u IH]; intros h; simpl; [reflexivity|apply IH|].
  destruct h; [reflexivity|apply IH].
Qed.

Lemma ok_shift u : forall h m k, ok h u = Some m -> ok (h + k) u = Some (m + k).
Proof.
  induction u as [|[|] u IH]; intros h m k e; simpl in *.
  - now injection e as <-.
  - now apply (IH (S h)).
  - destruct h; [discriminate|]. now apply IH.
Qed.

Lemma first_return n : forall w h m, length w <= n -> ok (S h) w = Some m -> m <= h ->
  exists a b, w = a ++ false :: b /\ ok 0 a = Some 0 /\ ok h b = Some m.
Proof.
  induction n as [|n IH]; intros w h m bound e le.
  { destruct w; [simpl in e; injection e as <-; lia|simpl in bound; lia]. }
  destruct w as [|[|] w]; simpl in e.
  - injection e as <-. lia.
  - destruct (IH w (S h) m) as (a1 & b1 & -> & ea1 & eb1); [simpl in bound; lia|exact e|lia|].
    destruct (IH b1 h m) as (a2 & b2 & -> & ea2 & eb2);
      [simpl in bound; rewrite length_app in bound; simpl in bound; lia|exact eb1|exact le|].
    exists (true :: a1 ++ false :: a2), b2. split; [simpl; f_equal; now rewrite <- app_assoc|].
    split; [|exact eb2]. simpl. rewrite ok_app. rewrite (ok_shift a1 0 0 1 ea1 : ok 1 a1 = Some 1). simpl.
    exact ea2.
  - exists [], w. auto.
Qed.

Lemma balanced_word n : forall w, length w <= n -> ok 0 w = Some 0 -> exists f, w = word f.
Proof.
  induction n as [|n IH]; intros w bound e.
  { destruct w; [now exists leaf|simpl in bound; lia]. }
  destruct w as [|[|] w]; [now exists leaf| |discriminate].
  simpl in e. destruct (first_return (length w) w 0 0) as (a & b & -> & ea & eb); auto.
  simpl in bound. rewrite length_app in bound. simpl in bound.
  destruct (IH a) as [fa ->]; [lia|exact ea|].
  destruct (IH b) as [fb ->]; [lia|exact eb|].
  now exists (br fa fb).
Qed.

Section Complete.
Context {K : Type}.

Lemma run_snoc w b (s : state (K := K)) : run (w ++ [b]) s = step b (run w s).
Proof. unfold run. now rewrite fold_left_app. Qed.

Lemma dangling_word G x (A : Ty K) : dangling G x A ->
  exists w, run w (root, 0, star) = (G, x, A) /\ ok 0 w = Some (dim K A).
Proof.
  induction 1 as [|G x A d [w [e h]]|G f A x y d [w [e h]]].
  - exists []. auto.
  - exists (w ++ [true]). rewrite run_snoc, e, ok_app, h. auto.
  - exists (w ++ [false]). rewrite run_snoc, e, ok_app, h. auto.
Qed.

Theorem pasting_tree G : pasting G -> exists f, G = ctx_of (K := K) f.
Proof.
  intros [G0 x d]. destruct (dangling_word _ _ _ d) as [w [e h]].
  destruct (balanced_word (length w) w (le_n _) h) as [f ->].
  exists f. unfold ctx_of. rewrite run_word in e. now injection e as -> _.
Qed.

End Complete.

(* Parsing: the dimensions of the cells f, in order, are the depths of the
   edges, and the depths determine the forest. *)

Fixpoint depths (f : forest) (d : nat) : list nat :=
  match f with leaf => [] | br c rest => d :: depths c (S d) ++ depths rest d end.

Fixpoint build (fuel d : nat) (ds : list nat) : forest * list nat :=
  match fuel with
  | 0 => (leaf, ds)
  | S n =>
      match ds with
      | e :: ds' =>
          if Nat.eqb e d then
            let '(c, r1) := build n (S d) ds' in
            let '(rest, r2) := build n d r1 in (br c rest, r2)
          else (leaf, ds)
      | [] => (leaf, [])
      end
  end.

Lemma build_depths f : forall n d r, edges f < n ->
  (forall e, hd_error r = Some e -> e < d) -> build n d (depths f d ++ r) = (f, r).
Proof.
  induction f as [|c IHc rest IHr]; intros n d r bound below.
  - destruct n as [|n]; [simpl in bound; lia|]. simpl.
    destruct r as [|e r]; [reflexivity|].
    specialize (below e eq_refl). destruct (Nat.eqb_spec e d); [lia|reflexivity].
  - destruct n as [|n]; [simpl in bound; lia|]. simpl in bound |- *.
    rewrite Nat.eqb_refl, <- app_assoc.
    rewrite (IHc n (S d)); [|lia|].
    + now rewrite (IHr n d); [|lia|].
    + intros e he. destruct rest as [|c' rest']; simpl in he.
      * specialize (below e he). lia.
      * injection he as <-. lia.
Qed.

Fixpoint seconds (xs : list nat) : list nat :=
  match xs with a :: b :: rest => b :: seconds rest | _ => [] end.

Section Parse.
Context {K : Type}.

Fixpoint dims (G : Ctx K) : list nat :=
  match G with empty => [] | extend G' A => dims G' ++ [dim K A] end.

Lemma gen_dims f : forall (A : Ty K) x G,
  dims (fst (gen f A x G)) = dims G ++ flat_map (fun d => [pred d; d]) (depths f (S (dim K A))).
Proof.
  induction f as [|c IHc rest IHr]; intros A x G; simpl; [now rewrite app_nil_r|].
  rewrite IHr, IHc. simpl. rewrite flat_map_app. simpl.
  now rewrite <- !app_assoc.
Qed.

Lemma seconds_pairs ds : seconds (flat_map (fun d => [pred d; d]) ds) = ds.
Proof. induction ds as [|d ds IH]; simpl; [reflexivity|now rewrite IH]. Qed.

Definition parse (G : Ctx K) : forest :=
  fst (build (len G) 1 (seconds (tl (dims G)))).

Theorem parse_ctx_of f : parse (ctx_of f) = f.
Proof.
  unfold parse, ctx_of. rewrite gen_dims, gen_len. cbn [root dims len app tl].
  rewrite seconds_pairs. change (S (dim K star)) with 1. rewrite <- (app_nil_r (depths f 1)).
  rewrite build_depths; [reflexivity|cbn [len]; lia|discriminate].
Qed.

Corollary pasting_parse G : pasting G -> ctx_of (parse G) = G.
Proof. intros p. destruct (pasting_tree G p) as [f ->]. now rewrite parse_ctx_of. Qed.

End Parse.
