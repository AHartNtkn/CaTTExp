(* The shapes of cells, for the rules about t ≡ u (Core/Contract.v): the generic
   cell of a type with its poles, composites and units of 1-cells of a type as
   coherences, the context of a cell with a varying end, and the context of
   inverse data. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst.
Import ListNotations.

Section Cells.
Context {K : Type}.

(* A map whose cells stand in a middle gap (code g ≥ 2) has a list of inputs
   ⟪S₁ … S_m⟫ as its source: [middle_source] reads it, as the list's head and
   entries. In the generic type the entries are variables, and the head stays. *)
Definition middle_pair (B : Ty K) (t : Tm K) : option (K * Sub K) :=
  match B, t with star, former k d_nil s => Some (k, s) | _, _ => None end.
Notation middle_source B t g := (match g with 0 | 1 => None | S (S _) => middle_pair B t end) (only parsing).
Lemma middle_low (B : Ty K) (t : Tm K) g : Nat.leb g 1 = true -> middle_source B t g = None.
Proof. intros l. destruct g as [|[|g]]; [reflexivity|reflexivity|discriminate]. Qed.
Lemma middle_var (B : Ty K) i g : middle_source B (var i) g = None.
Proof. destruct g as [|[|g]]; [reflexivity|reflexivity|destruct B; reflexivity]. Qed.
Lemma middle_some (B : Ty K) (t : Tm K) g (k : K) l : middle_source B t g = Some (k, l) -> B = star /\ t = former k d_nil l /\ Nat.leb 2 g = true.
Proof. destruct g as [|[|g]]; try discriminate. unfold middle_pair. destruct B, t as [| |k' [] l']; try discriminate. now intros [= <- <-]. Qed.
Lemma middle_at k l (u : Tm K) g : Nat.leb 2 g = true -> middle_source star (former k d_nil l) g = Some (k, l).
Proof. destruct g as [|[|g]]; [discriminate|discriminate|reflexivity]. Qed.
Lemma len_fold_stars m : len (fold_left extend (repeat (@star K) m) empty) = m.
Proof.
  enough (e : forall G, len (fold_left extend (repeat (@star K) m) G) = len G + m) by (rewrite e; reflexivity).
  induction m as [|m IH]; intros G; cbn; [lia|]. rewrite IH. cbn. lia.
Qed.
Lemma sub_len_ids m : sub_len (@ids K m) = m. Proof. induction m; cbn; auto. Qed.
(* The generic type of A's shape, over its generic boundary, and A's boundary as a substitution *)
Fixpoint sphere (A : Ty K) : Ctx K * Ty K * Sub K := match A with
  | star => (empty, star, sub_empty)
  | arrg B t u g => match middle_source B t g with
      | Some (k, l) => let m := sub_len l in
          (fold_left extend (repeat star (S m)) empty, arrg star (former k d_nil (ids m)) (var m) g, sub_extend l u)
      | None => let '(P, G, s) := sphere B in
      (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g, sub_extend (sub_extend s t) u) end
  | eqv B t u => let '(P, G, s) := sphere B in
      (extend (extend P G) G, eqv G (var (len P)) (var (S (len P))), sub_extend (sub_extend s t) u) end.
(* The generic type replaces the source of a map by a variable, so it has a type only
   when the gap is the first or the last (Typing.v, gap_ok) *)
Fixpoint low_gaps (A : Ty K) : bool := match A with
  | star => true | arrg B _ _ g => Nat.leb g 1 && low_gaps B | eqv B _ _ => low_gaps B end.
(* Only the last gap: the types that the shapes of Contract*.v describe *)
Fixpoint last_gaps (A : Ty K) : bool := match A with
  | star => true | arrg B _ _ g => Nat.eqb g 0 && last_gaps B | eqv B _ _ => last_gaps B end.
Lemma last_low A : last_gaps A = true -> low_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; discriminate. Qed.
Fixpoint last_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => last_ctx G && last_gaps A end.
Lemma last_lookup G x A : last_ctx G = true -> lookup G x = Some A -> last_gaps A = true.
Proof.
  induction G as [|G IH B]; cbn; [discriminate|]. intros h. apply andb_true_iff in h as [h b].
  destruct (Nat.eqb x (len G)); [now intros [= <-]|auto].
Qed.
Lemma low_subst A s : low_gaps (subst_ty A s) = low_gaps A.
Proof. induction A as [|B IH t u g|B IH t u]; cbn; congruence. Qed.
Lemma last_subst A s : last_gaps (subst_ty A s) = last_gaps A.
Proof. induction A as [|B IH t u g|B IH t u]; cbn; congruence. Qed.
Lemma pure_last A : pure_ty A = true -> last_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; try discriminate. intros h. parts. auto. Qed.
Definition poles A := fst (fst (sphere A)).
Definition generic A := snd (fst (sphere A)).
Definition boundary A := snd (sphere A).
Lemma last_generic A : last_gaps (generic A) = last_gaps A.
Proof.
  unfold generic. induction A as [|B IH t u g|B IH t u]; [reflexivity|..]; cbn [sphere last_gaps].
  - destruct (middle_source B t g) as [[k l]|] eqn:ms.
    + now apply middle_some in ms as (-> & -> & lg).
    + destruct (sphere B) as [[P G] r]; cbn [fst snd last_gaps] in *; now rewrite IH.
  - destruct (sphere B) as [[P G] r]; cbn [fst snd last_gaps] in *; now rewrite IH.
Qed.
Lemma low_generic A : low_gaps (generic A) = low_gaps A.
Proof.
  unfold generic. induction A as [|B IH t u g|B IH t u]; [reflexivity|..]; cbn [sphere low_gaps].
  - destruct (middle_source B t g) as [[k l]|] eqn:ms.
    + now apply middle_some in ms as (-> & -> & lg).
    + destruct (sphere B) as [[P G] r]; cbn [fst snd low_gaps] in *; now rewrite IH.
  - destruct (sphere B) as [[P G] r]; cbn [fst snd low_gaps] in *; now rewrite IH.
Qed.

(* Θ, b : B, c : a ≡ b *)
Definition motive_ctx (P : Ctx K) (B : Ty K) (a : Tm K) : Ctx K := extend (extend P B) (eqv B a (var (len P))).

(* p ; q for p : x → y and q : y → z, and 1_x, as coherences over the shape of A *)
Definition then_ctx (A : Ty K) : Ctx K := let G := generic A in let n := len (poles A) in
  extend (extend (extend (extend (extend (poles A) G) G) (arr G (var n) (var (S n)))) G) (arr G (var (S n)) (var (n + 3))).
Definition then_ (A : Ty K) (x y z p q : Tm K) : Tm K := let n := len (poles A) in
  coh (then_ctx A) (arr (generic A) (var n) (var (n + 3)))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) x) y) p) z) q).
Definition unit_ (A : Ty K) (x : Tm K) : Tm K := let n := len (poles A) in
  coh (extend (poles A) (generic A)) (arr (generic A) (var n) (var n)) (sub_extend (boundary A) x).

(* a b : A, t : a → b, s s' : b → a, l : s ; t ≡ 1_b, r : t ; s' ≡ 1_a *)
Definition data_ctx (G : Ty K) : Ctx K := let n := len (poles G) in
  let a := var n in let b := var (n + 1) in let t := var (n + 2) in
  extend (extend (extend (extend (extend (extend (extend (poles G) G) G) (arr G a b)) (arr G b a)) (arr G b a))
    (eqv (arr G b b) (then_ G b a b (var (n + 3)) t) (unit_ G b))) (eqv (arr G a a) (then_ G a b a t (var (n + 4))) (unit_ G a)).
Definition data_sub A (a b t s s' l r : Tm K) : Sub K :=
  sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) a) b) t) s) s') l) r.

Definition is_star (A : Ty K) := match A with star => true | _ => false end.
End Cells.
Notation middle_source B t g := (match g with 0 | 1 => None | S (S _) => middle_pair B t end) (only parsing).
