(* The diagonal into a finite ordered product of copies of a groupoid. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Structures Core.StructureNames
  Core.BinaryProductGroupoid Core.TopGroupoid Core.Equations.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation ix := (sig_ix (prod_sig (K := K))).
Local Definition product A B := at_head st s_form false 2 2 ix (subs [A; B]).
Local Definition leg i A B := at_head st s_gen false 2 i ix (subs [A; B]).
Local Definition pair A B W f g :=
  at_head st s_lift false 2 2 ix (subs [A; B; W; f; g]).
Local Definition pair_leg i A B W f g :=
  usual_lift_cell_at st cell bare_same (@multimap Empty_set) false 2 i ix
    (subs [A; B; W; f; g]).

Local Definition product_cone : Ctx K := ctx_of [star; star; star; ob 2 0; ob 2 1].
Local Definition P := product (v 0) (v 1).
Local Definition pq := pair (v 0) (v 1) (v 2) (v 3) (v 4).
Local Definition proj_l := comp (v 2) P pq (v 0) (leg 3 (v 0) (v 1)).
Local Definition proj_r := comp (v 2) P pq (v 1) (leg 4 (v 0) (v 1)).
Local Lemma product_cone_ok :
  (ok_tm K bare_kernel product_cone pq (hom (v 2) P) *
   ok_tm K bare_kernel product_cone (pair_leg 3 (v 0) (v 1) (v 2) (v 3) (v 4))
     (eqv (hom (v 2) (v 0)) (v 3) proj_l) *
   ok_tm K bare_kernel product_cone (pair_leg 4 (v 0) (v 1) (v 2) (v 3) (v 4))
     (eqv (hom (v 2) (v 1)) (v 4) proj_r))%type.
Proof.
  repeat split; refine (snd (checks_sound K bare_kernel 30 _ _ _ _)); vm_compute; reflexivity.
Qed.

Local Lemma product_cone_at D A B W f g :
  ok_tm K bare_kernel D A star -> ok_tm K bare_kernel D B star ->
  ok_tm K bare_kernel D W star ->
  ok_tm K bare_kernel D f (hom W A) -> ok_tm K bare_kernel D g (hom W B) ->
  let P := product A B in let pq := pair A B W f g in
  (ok_tm K bare_kernel D pq (hom W P) *
   ok_tm K bare_kernel D (pair_leg 3 A B W f g)
     (eqv (hom W A) f (comp W P pq A (leg 3 A B))) *
   ok_tm K bare_kernel D (pair_leg 4 A B W f g)
     (eqv (hom W B) g (comp W P pq B (leg 4 A B))))%type.
Proof.
  intros a b w left right. cbv zeta.
  assert (args : ok_sub K bare_kernel D (subs [A; B; W; f; g]) product_cone).
  { apply ok_snoc; [|exact right]. apply ok_snoc; [|exact left].
    apply ok_snoc; [|exact w]. apply ok_snoc; [|exact b].
    apply ok_snoc; [constructor|exact a]. }
  destruct product_cone_ok as [[pair_ok left_ok] right_ok].
  repeat split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ pair_ok).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ left_ok).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ right_ok).
Qed.

Local Lemma id_at D S :
  ok_tm K bare_kernel D S star -> ok_tm K bare_kernel D (unit_ star S) (hom S S).
Proof.
  intros s. assert (args : ok_sub K bare_kernel D (subs [S]) (extend empty star)).
  { apply ok_snoc; [constructor|exact s]. }
  assert (id : ok_tm K bare_kernel (extend empty star) (unit_ star (v 0)) (hom (v 0) (v 0))).
  { refine (snd (checks_sound K bare_kernel 30 _ _ _ _)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ id).
Qed.

Local Lemma bang_at D S :
  ok_tm K bare_kernel D S star -> ok_tm K bare_kernel D (TopGroupoid.bang_ S) (hom S TopGroupoid.top_).
Proof.
  intros s. assert (args : ok_sub K bare_kernel D (subs [S]) (extend empty star)).
  { apply ok_snoc; [constructor|exact s]. }
  assert (bang : ok_tm K bare_kernel (extend empty star) (TopGroupoid.bang_ (v 0)) (hom (v 0) TopGroupoid.top_)).
  { refine (snd (checks_sound K bare_kernel 30 _ _ _ _)). vm_compute. reflexivity. }
  exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ bang).
Qed.

Definition ordered_power {D} (S : groupoid_at D) n :=
  groupoid_object (finite_groupoid_product D (repeat S n)).

Local Lemma ordered_power_succ D (base : groupoid_at D) n :
  ordered_power base (S (S n)) = product (groupoid_object base) (ordered_power base (S n)).
Proof.
  change (groupoid_object
    (binary_groupoid_at D base (finite_groupoid_product D (repeat base (S n)))) =
    product (groupoid_object base) (ordered_power base (S n))).
  unfold binary_groupoid_at. destruct product_groupoid_data. reflexivity.
Qed.

Fixpoint ordered_diagonal {D} (base : groupoid_at D) n : Tm K :=
  let X := groupoid_object base in
  match n with
  | 0 => TopGroupoid.bang_ X
  | 1 => unit_ star X
  | S (S _ as m) => pair X (ordered_power base m) X
      (unit_ star X) (ordered_diagonal base m)
  end.

Theorem ordered_diagonal_ok D (base : groupoid_at D) n :
  ok_tm K bare_kernel D (ordered_diagonal base n) (hom (groupoid_object base) (ordered_power base n)).
Proof.
  induction n as [|n IH].
  - exact (bang_at _ _ (groupoid_object_ok _ base)).
  - destruct n as [|n].
    + exact (id_at _ _ (groupoid_object_ok _ base)).
    + change (ok_tm K bare_kernel D
        (pair (groupoid_object base) (ordered_power base (S n)) (groupoid_object base)
          (unit_ star (groupoid_object base)) (ordered_diagonal base (S n)))
        (hom (groupoid_object base) (ordered_power base (S (S n))))).
      rewrite ordered_power_succ.
      exact (fst (fst (product_cone_at _ _ _ _ _ _
        (groupoid_object_ok _ base)
        (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S n))))
        (groupoid_object_ok _ base)
        (id_at _ _ (groupoid_object_ok _ base)) IH))).
Qed.

Definition ordered_diagonal_head {D} (base : groupoid_at D) n :=
  pair_leg 3 (groupoid_object base) (ordered_power base (S n)) (groupoid_object base)
    (unit_ star (groupoid_object base)) (ordered_diagonal base (S n)).

Definition ordered_diagonal_tail {D} (base : groupoid_at D) n :=
  pair_leg 4 (groupoid_object base) (ordered_power base (S n)) (groupoid_object base)
    (unit_ star (groupoid_object base)) (ordered_diagonal base (S n)).

Definition ordered_power_head {D} (base : groupoid_at D) n :=
  leg 3 (groupoid_object base) (ordered_power base (S n)).

Definition ordered_power_tail {D} (base : groupoid_at D) n :=
  leg 4 (groupoid_object base) (ordered_power base (S n)).

Theorem ordered_diagonal_step_ok D (base : groupoid_at D) n :
  let A := groupoid_object base in
  let B := ordered_power base (S n) in
  let AB := ordered_power base (S (S n)) in
  let d := ordered_diagonal base (S (S n)) in
  (ok_tm K bare_kernel D (ordered_diagonal_head base n)
     (eqv (hom A A) (unit_ star A) (comp A AB d A (ordered_power_head base n))) *
   ok_tm K bare_kernel D (ordered_diagonal_tail base n)
     (eqv (hom A B) (ordered_diagonal base (S n))
       (comp A AB d B (ordered_power_tail base n))))%type.
Proof.
  cbv zeta. rewrite ordered_power_succ.
  destruct (product_cone_at _ _ _ _ _ _
    (groupoid_object_ok _ base)
    (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S n))))
    (groupoid_object_ok _ base)
    (id_at _ _ (groupoid_object_ok _ base)) (ordered_diagonal_ok D base (S n)))
    as [[_ head] tail].
  exact (head, tail).
Qed.

Print Assumptions ordered_diagonal_ok.
Print Assumptions ordered_diagonal_step_ok.

Local Lemma product_legs_at D A B :
  ok_tm K bare_kernel D A star -> ok_tm K bare_kernel D B star ->
  (ok_tm K bare_kernel D (leg 3 A B) (hom (product A B) A) *
   ok_tm K bare_kernel D (leg 4 A B) (hom (product A B) B))%type.
Proof.
  intros a b. assert (args : ok_sub K bare_kernel D (subs [A; B]) (ctx_of [star; star])).
  { apply ok_snoc; [|exact b]. apply ok_snoc; [constructor|exact a]. }
  assert (legs :
    (ok_tm K bare_kernel (ctx_of [star; star]) (leg 3 (v 0) (v 1)) (hom P (v 0)) *
     ok_tm K bare_kernel (ctx_of [star; star]) (leg 4 (v 0) (v 1)) (hom P (v 1)))%type).
  { split; refine (snd (checks_sound K bare_kernel 30 _ _ _ _)); vm_compute; reflexivity. }
  destruct legs as [left right]. split.
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ left).
  - exact (tm_subst K bare_kernel _ _ _ args eq_refl _ _ right).
Qed.

Fixpoint ordered_power_coordinate {D} (base : groupoid_at D) n i : Tm K :=
  let X := groupoid_object base in
  match n with
  | S (S k as m) =>
      match i with
      | 0 => ordered_power_head base k
      | S j => comp (ordered_power base n) (ordered_power base m) (ordered_power_tail base k)
          X (ordered_power_coordinate base m j)
      end
  | _ => unit_ star X
  end.

Theorem ordered_power_coordinate_ok D (base : groupoid_at D) n i :
  i < n ->
  ok_tm K bare_kernel D (ordered_power_coordinate base n i) (hom (ordered_power base n) (groupoid_object base)).
Proof.
  revert i. induction n as [|n IH]; intros i bound; [exact (False_rect _ (Nat.nlt_0_r _ bound))|].
  destruct n as [|n].
  - exact (id_at _ _ (groupoid_object_ok _ base)).
  - pose proof (product_legs_at _ _ _
      (groupoid_object_ok _ base)
      (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S n))))) as [left right].
    destruct i as [|i].
    + rewrite ordered_power_succ. exact left.
    + assert (smaller : i < S n) by (now apply Nat.succ_lt_mono).
      pose proof (IH i smaller) as inner.
      set (A := groupoid_object base) in *.
      set (B := ordered_power base (S n)) in *.
      pose proof (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S n)))) as b.
      pose proof (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S (S n))))) as ab.
      assert (proj : ok_tm K bare_kernel D (ordered_power_tail base n) (hom (ordered_power base (S (S n))) B)).
      { rewrite ordered_power_succ. exact right. }
      exact (snd (good_cmp D
        (mp (ordered_power base (S (S n))) B (ordered_power_tail base n))
        (mp B A (ordered_power_coordinate base (S n) i))
        ((ab, b), proj) ((b, groupoid_object_ok _ base), inner) eq_refl)).
Qed.
Print Assumptions ordered_power_coordinate_ok.

Local Definition diagonal_tail_path {D} (base : groupoid_at D) n i lower :=
  let A := groupoid_object base in
  let B := ordered_power base (S n) in
  let AB := ordered_power base (S (S n)) in
  let d := mp A AB (ordered_diagonal base (S (S n))) in
  let tail := mp AB B (ordered_power_tail base n) in
  let r := mp B A (ordered_power_coordinate base (S n) i) in
  let shorter := mp A B (ordered_diagonal base (S n)) in
  let start := eqn A A (unit_ star A) (tm (cmp shorter r)) lower in
  let tail_law := eqn A B (tm shorter) (tm (cmp d tail)) (ordered_diagonal_tail base n) in
  pf (path cell start [post_ cell tail_law r; assoc cell d tail r]).

Fixpoint ordered_diagonal_coordinate {D} (base : groupoid_at D) n i : Tm K :=
  match n with
  | S (S k as m) =>
      match i with
      | 0 => ordered_diagonal_head base k
      | S j => diagonal_tail_path base k j (ordered_diagonal_coordinate base m j)
      end
  | _ => pf (turn cell (one_l cell (id_ (groupoid_object base))))
  end.

Theorem ordered_diagonal_coordinate_ok D (base : groupoid_at D) n i :
  ok_ctx K bare_kernel D -> i < n ->
  let A := groupoid_object base in
  let B := ordered_power base n in
  let d := ordered_diagonal base n in
  let r := ordered_power_coordinate base n i in
  ok_tm K bare_kernel D (ordered_diagonal_coordinate base n i)
    (eqv (hom A A) (unit_ star A) (comp A B d A r)).
Proof.
  intros context. revert i. induction n as [|n IH]; intros i bound.
  - exact (False_rect _ (Nat.nlt_0_r _ bound)).
  - destruct n as [|n].
    + exact (good_turn D context
        (one_l cell (id_ (groupoid_object base)))
        (fst (fst (good_one_l D (id_ (groupoid_object base)) (good_id D _ (groupoid_object_ok _ base)))))).
    + destruct i as [|i].
      * exact (fst (ordered_diagonal_step_ok D base n)).
      * assert (smaller : i < S n) by (now apply Nat.succ_lt_mono).
        set (A := groupoid_object base).
        set (B := ordered_power base (S n)).
        set (AB := ordered_power base (S (S n))).
        set (d := mp A AB (ordered_diagonal base (S (S n)))).
        set (tail := mp AB B (ordered_power_tail base n)).
        set (r := mp B A (ordered_power_coordinate base (S n) i)).
        set (shorter := mp A B (ordered_diagonal base (S n))).
        pose proof (groupoid_object_ok _ base) as a.
        pose proof (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S n)))) as b.
        pose proof (groupoid_object_ok _ (finite_groupoid_product D (repeat base (S (S n))))) as ab.
        assert (r_ok : goodm D r).
        { exact ((b, a), ordered_power_coordinate_ok D base (S n) i smaller). }
        assert (d_ok : goodm D d).
        { exact ((a, ab), ordered_diagonal_ok D base (S (S n))). }
        assert (tail_ok : goodm D tail).
        { split; [exact (ab, b)|].
          unfold tail, AB, B. cbn [tm]. rewrite ordered_power_succ.
          exact (snd (product_legs_at _ _ _ a b)). }
        set (tail_law := eqn A B (tm shorter) (tm (cmp d tail)) (ordered_diagonal_tail base n)).
        assert (tail_law_ok : good D tail_law) by exact (snd (ordered_diagonal_step_ok D base n)).
        set (start := eqn A A (unit_ star A) (tm (cmp shorter r))
          (ordered_diagonal_coordinate base (S n) i)).
        assert (start_ok : good D start) by exact (IH i smaller).
        pose proof (good_post D context tail_law r tail_law_ok r_ok eq_refl) as post.
        pose proof (good_thn D context start _ start_ok post eq_refl eq_refl eq_refl) as first.
        pose proof (good_assoc D d tail r d_ok tail_ok r_ok eq_refl eq_refl) as assoc_ok.
        exact (good_thn D context _ _ first assoc_ok eq_refl eq_refl eq_refl).
Qed.
Print Assumptions ordered_diagonal_coordinate_ok.
