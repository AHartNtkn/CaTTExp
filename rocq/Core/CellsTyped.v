(* The shapes of Core/Cells.v are typed, over any table whose side conditions
   accept composites and units. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells.
Import ListNotations.

Lemma eq_yes n : Nat.eqb n n = true. Proof. apply Nat.eqb_refl. Qed.
Lemma eq_no n m : n <> m -> Nat.eqb n m = false. Proof. apply Nat.eqb_neq. Qed.
Ltac decide_eqs := repeat match goal with |- context [Nat.eqb ?a ?b] =>
  first [rewrite (eq_no a b) by lia | replace a with b by lia; rewrite (eq_yes b)] end.

Section Weaken.
Context {K : Type} (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T).
Local Notation ok_sub := (ok_sub K T).
Lemma lookup_wk (G : Ctx K) A i B : lookup G i = Some B -> lookup (extend G A) i = Some B.
Proof. intros found. cbn [lookup]. pose proof (lookup_below G i B found). destruct (Nat.eqb_spec i (len G)); [lia|exact found]. Qed.
Lemma lookup_last (G : Ctx K) A : lookup (extend G A) (len G) = Some A.
Proof. cbn [lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma wk_sub G A : ok_ctx G -> ok_sub (extend G A) (ids (len G)) G.
Proof. apply (ids_into K T). intros i B. apply lookup_wk. Qed.
Lemma wk_ty G A B : ok_ctx G -> ok_ty G B -> ok_ty (extend G A) B.
Proof.
  intros wf d. pose proof (ty_subst K T G _ _ (wk_sub G A wf) (ctx_scope K T G wf) B d) as moved.
  now rewrite (proj1 (subst_ids _)) in moved.
Qed.
Lemma wk_next G A B : ok_ctx G -> ok_ty G A -> ok_ty G B -> ok_ty (extend G A) B.
Proof. intros wf _. now apply wk_ty. Qed.
Lemma wk_tm G A t B : ok_ctx G -> ok_tm G t B -> ok_tm (extend G A) t B.
Proof.
  intros wf d. pose proof (tm_subst K T G _ _ (wk_sub G A wf) (ctx_scope K T G wf) t B d) as moved.
  now rewrite (proj1 (subst_ids _)), (proj1 (proj2 (subst_ids _))) in moved.
Qed.
Lemma wk_sub_any G A s D : ok_ctx G -> ok_ctx D -> ok_sub G s D -> ok_sub (extend G A) s D.
Proof.
  intros wf wd d. pose proof (sub_subst K T G _ _ (wk_sub G A wf) (ctx_scope K T G wf) s D d (ctx_scope K T D wd)) as moved.
  now rewrite (proj2 (proj2 (subst_ids _))) in moved.
Qed.
End Weaken.

Section Typed.
Context {K : Type} (T : table K).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T).
Local Notation ok_sub := (ok_sub K T).

Lemma generic_shape A : generic (generic A) = @generic K A /\ poles (generic A) = @poles K A /\
  boundary (generic A) = @ids K (len (poles A)).
Proof.
  unfold generic, poles, boundary. pose proof (sphere_idem_at false A) as e. destruct (sphere A) as [[P G] r]. cbn [fst snd]. now rewrite e.
Qed.
Lemma poles_step P H s G B t u : ok_ctx P -> ok_ty P H -> ok_sub G s P -> subst_ty H s = B -> ok_tm G t B -> ok_tm G u B ->
  let P2 := extend (extend P H) H in let s2 := sub_extend (sub_extend s t) u in
  (ok_ctx P2 * ok_ty P2 H * ok_tm P2 (var (len P)) H * ok_tm P2 (var (S (len P))) H * ok_sub G s2 P2 *
   (subst_ty H s2 = B) * (sub_lookup s2 (len P) = t) * (sub_lookup s2 (S (len P)) = u))%type.
Proof.
  intros wf ty args back dt du P2 s2. pose proof (proj2 (sub_scope K T _ _ _ args)) as length.
  assert (wf1 : ok_ctx (extend P H)) by (now constructor).
  assert (e1 : subst_ty H (sub_extend s t) = B) by (rewrite (proj1 unused); [exact back|rewrite length; exact (ty_scope K T _ _ ty)]).
  repeat split.
  - constructor; [exact wf1|now apply wk_ty].
  - apply wk_ty; [exact wf1|now apply wk_ty].
  - constructor. apply lookup_wk, lookup_last.
  - constructor. exact (lookup_last (extend P H) H).
  - constructor; [constructor; [exact args|now rewrite back]|]. now rewrite e1.
  - unfold s2. rewrite (proj1 unused); [exact e1|]. cbn [sub_len]. rewrite length.
    exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ (ty_scope K T _ _ ty)).
  - unfold s2. cbn [sub_lookup sub_len]. rewrite length. destruct (Nat.eqb_spec (len P) (S (len P))); [lia|]. now rewrite Nat.eqb_refl.
  - unfold s2. cbn [sub_lookup sub_len]. now rewrite length, Nat.eqb_refl.
Qed.
Lemma has_arrows_generic A : has_arrows (generic A) = @has_arrows K A.
Proof. unfold generic. destruct A as [|B t u|B t u]; intros; cbn [sphere_at]; try destruct_sphere B; now split. Qed.
Lemma gap_generic B g : Nat.leb g 1 = true -> gap_ok (width K T) B g = true -> gap_ok (width K T) (generic B) g = true.
Proof.
  intros low. unfold generic. destruct B as [|B t u g'|B t u]; auto.
  - destruct (sphere_arrg_cases false B t u g') as [(k & ix & l & e & _) | ->]; [discriminate|].
    destruct B as [|B0 t0 u0 g0|B0 t0 u0].
    + cbn [sphere_at fst snd gap_ok]. intros _. apply Nat.leb_le in low. apply Nat.leb_le. lia.
    + destruct (sphere_arrg_cases (match g' with S (S _) => true | _ => false end) B0 t0 u0 g0) as [(k & ix & l & _ & -> & -> & ->) | ->];
        [cbn [fst snd gap_ok]; auto|destruct_sphere B0; cbn [fst snd gap_ok]; auto].
    + cbn [sphere_at]. destruct_sphere B0. cbn [fst snd gap_ok]. auto.
  - cbn [sphere_at]. destruct_sphere B. cbn [fst snd gap_ok]. auto.
Qed.
(* With arrows in the last gap, every gap is the last *)
(* A typed type reads lists where sphere_at does (Cells.v, lists_at): under a cell in
   a middle gap the source has two inputs or more, so it is a former
   (Typing.v, width_former). *)
Lemma typed_lists_at G A : ok_ty G A -> lists_at false A = true /\ (forall g, gap_ok (width K T) A (S (S g)) = true -> lists_at true A = true).
Proof.
  revert G. induction A as [|B IH t u g'|B IH t u]; intros G d.
  - split; [reflexivity|intros; reflexivity].
  - assert (dB : ok_ty G B) by (inversion d; assumption).
    assert (gB : forall g0, g' = S (S g0) -> gap_ok (width K T) B g' = true) by (intros g0 ->; inversion d; assumption).
    destruct (IH G dB) as [l0 l1]. split.
    + unfold lists_at in *. cbn [mid_srcs_at]. destruct g' as [|[|g0]]; [exact l0|exact l0|]. exact (l1 g0 (gB g0 eq_refl)).
    + intros g e. unfold lists_at in *. destruct B as [|B0 t0 u0 g0|B0 t0 u0].
      * cbn [gap_ok] in e. apply Nat.leb_le in e. pose proof (width_former K T t ltac:(lia)) as f. cbn [mid_srcs_at forallb]. destruct t; try contradiction. reflexivity.
      * cbn [gap_ok] in e. apply Nat.eqb_eq in e. subst g'. cbn [mid_srcs_at]. exact (l1 g (gB g eq_refl)).
      * cbn [gap_ok] in e. apply Nat.eqb_eq in e. subst g'. cbn [mid_srcs_at]. exact (l1 g (gB g eq_refl)).
  - assert (dB : ok_ty G B) by (inversion d; assumption). destruct (IH G dB) as [l0 l1]. split; [exact l0|]. intros g e. discriminate.
Qed.
(* With one input to every source, every gap is the first or the last *)
Lemma typed_low (narrow : forall t, width K T t <= 1) G A : ok_ty G A -> low_gaps A = true.
Proof.
  revert G. induction A as [|B IH t u g|B IH t u]; intros G d; [reflexivity| |inversion d; subst; cbn; eauto].
  assert (dB : ok_ty G B) by (inversion d; assumption). pose proof (IH G dB) as lB. cbn [low_gaps]. rewrite lB, andb_true_r.
  destruct g as [|[|g]]; [reflexivity|reflexivity|exfalso]. inversion d as [| | |? ? ? ? ? gB]; subst.
  destruct B as [|B0 t0 u0 g0|B0 t0 u0]; cbn [gap_ok] in gB; try discriminate.
  destruct B0; [apply Nat.leb_le in gB; pose proof (narrow t0); lia|..];
    apply Nat.eqb_eq in gB; subst g0; cbn [low_gaps] in lB; apply andb_true_iff in lB as [l _]; discriminate.
Qed.
Lemma typed_lists G A : ok_ty G A -> lists_at false A = true. Proof. intros d. exact (proj1 (typed_lists_at G A d)). Qed.
Lemma low_of_arrows G A : has_arrows A = true -> ok_ty G A -> low_gaps A = true.
Proof.
  induction A as [|B IH t u g|B IH t u]; intros sh d; [reflexivity| |discriminate].
  destruct g; [|discriminate]. inversion d; subst. cbn [low_gaps]. now apply IH.
Qed.
Lemma sphere_ok G A : ok_ty G A -> low_gaps A = true ->
  (ok_ctx (poles A) * ok_ty (poles A) (generic A) * ok_sub G (boundary A) (poles A) * (subst_ty (generic A) (boundary A) = A))%type.
Proof.
  induction A as [|B IH t u gg|B IH t u]; intros d low; [repeat constructor|..]; cbn [low_gaps] in low.
  - apply andb_true_iff in low as [glow low].
    assert (parts : (ok_ty G B * ok_tm G t B * ok_tm G u B)%type) by (inversion d; subst; auto).
    destruct parts as [[dB dt] du].
    assert (top : ((gg = 0 /\ has_arrows B = true) + (gap_ok (width K T) B gg = true))%type) by (inversion d; subst; [left; auto|right; auto]).
    destruct (IH dB low) as [[[wf ty] args] back]. pose proof (has_arrows_generic B) as same_arrows.
    assert (gH : ((gg = 0 /\ has_arrows (generic B) = true) + (gap_ok (width K T) (generic B) gg = true))%type).
    { destruct top as [[-> sh]|gp]; [left; split; [reflexivity|congruence]|right; now apply gap_generic]. }
    unfold poles, generic, boundary in *; cbn [sphere_at];
      replace (match gg with S (S _) => true | _ => false end) with false by (destruct gg as [|[|]]; [reflexivity|reflexivity|discriminate]);
      destruct (sphere B) as [[P H] s]; cbn [fst snd] in *.
    destruct (poles_step P H s G B t u wf ty args back dt du) as [[[[[[[a b] c] e] f] g7] h] i].
    refine (((a, _), f), _); [|cbn [subst_ty subst_tm]; congruence].
    destruct gH as [[-> sh]|gp].
    + constructor; assumption.
    + destruct gg as [|g]; [|now constructor].
      destruct top as [[_ sh]|_]; [constructor; congruence || assumption|].
      inversion d; subst. constructor; congruence || assumption.
  - assert (parts : (ok_ty G B * ok_tm G t B * ok_tm G u B)%type) by (inversion d; subst; auto).
    destruct parts as [[dB dt] du].
    destruct (IH dB low) as [[[wf ty] args] back].
    unfold poles, generic, boundary in *; cbn [sphere_at]; destruct (sphere B) as [[P H] s]; cbn [fst snd] in *.
    destruct (poles_step P H s G B t u wf ty args back dt du) as [[[[[[[a b] c] e] f] g7] h] i].
    refine (((a, _), f), _); [|cbn [subst_ty subst_tm]; congruence]. now constructor.
Qed.

(* What a row needs at its generic arguments: that its arity and result are typed *)
Lemma by_row G k ix r s A : term_rows K T k ix = Some r -> ok_ty (arity r) (result r) -> ok_ctx (arity r) -> ok_all K T (premises r) ->
  ok_sub G s (arity r) -> subst_ty (result r) s = A -> ok_tm G (former k ix s) A.
Proof. intros found ty wf all args <-. apply (ok_former K T G k ix r s found); [|exact args]. constructor; [now constructor|exact all]. Qed.
Lemma eqv_ok G A t u : ok_ctx G -> ok_tm G t A -> ok_tm G u A -> ok_ty G (eqv A t u).
Proof. intros wf a b. constructor; auto. now apply (typed_type K T G t). Qed.
Lemma arr_ok G A t u : has_arrows A = true -> ok_ctx G -> ok_tm G t A -> ok_tm G u A -> ok_ty G (arr A t u).
Proof. intros wf a b. constructor; auto. now apply (typed_type K T G t). Qed.
Lemma last_ok (G : Ctx K) A : ok_tm (extend G A) (var (len G)) A.
Proof. constructor. apply lookup_last. Qed.
Lemma sub_last (s : Sub K) t n : sub_len s = n -> sub_lookup (sub_extend s t) n = t.
Proof. intros <-. cbn [sub_lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma sub_before (s : Sub K) t n : n < sub_len s -> sub_lookup (sub_extend s t) n = sub_lookup s n.
Proof. intros below. cbn [sub_lookup]. destruct (Nat.eqb_spec n (sub_len s)); [lia|reflexivity]. Qed.

(* Γ ⊢ a : A gives refl_a : a ≡ a. *)
Lemma ids_through n (s : Sub K) : sub_len s = n -> compose (ids n) s = s.
Proof. intros <-. apply compose_ids. Qed.
Lemma ids_past n (s : Sub K) t : n <= sub_len s -> compose (ids n) (sub_extend s t) = compose (ids n) s.
Proof. intros le. apply unused. now apply ids_in. Qed.
Lemma sub_length G s D : ok_sub G s D -> sub_len s = len D.
Proof. intros d. exact (proj2 (sub_scope K T _ _ _ d)). Qed.
Ltac ids_off := rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))).

(* A cell in a middle gap (Cells.v, sphere_at): its generic type keeps the source's
   former at the inputs X₁ … X_m. The type is typed when the rows of the formers
   with two inputs or more take m objects, as the lists of maps do. *)
Definition wide_rows : Prop := forall k ix r l, term_rows K T k ix = Some r -> 2 <= width K T (former k ix l) ->
  arity r = fold_left extend (repeat star (len (arity r))) empty.
(* and the number of inputs is the former's own, not its arguments' *)
Definition wide_keep : Prop := forall k ix l, 2 <= width K T (former k ix l) -> width K T (former k ix l) <= width K T (former k ix (ids (sub_len l))).
Definition wide_lists : Prop := wide_rows /\ wide_keep.
Lemma fold_stars_S n (G : Ctx K) : fold_left extend (repeat star (S n)) G = extend (fold_left extend (repeat star n) G) star.
Proof.
  revert G. induction n as [|n IH]; intros G; [reflexivity|].
  change (fold_left extend (repeat star (S (S n))) G) with (fold_left extend (repeat star (S n)) (extend G star)). rewrite IH. reflexivity.
Qed.
Lemma stars_ok n : ok_ctx (fold_left extend (repeat star n) empty).
Proof. induction n as [|n IH]; [constructor|]. rewrite fold_stars_S. constructor; [exact IH|constructor]. Qed.
Lemma gap_ok_arrg B t u g' g : gap_ok (width K T) (arrg B t u g') g = if is_star B then Nat.leb g (Nat.max 1 (width K T t)) else Nat.eqb g g'.
Proof. destruct B; reflexivity. Qed.
Lemma is_star_generic mid (B : Ty K) : is_star (snd (fst (sphere_at mid B))) = is_star B.
Proof.
  destruct B as [|B t u g|B t u]; [reflexivity| |cbn [sphere_at]; destruct (sphere_at mid B) as [[P H] s]; reflexivity].
  destruct (sphere_arrg_cases mid B t u g) as [(k & ix & l & _ & _ & _ & ->) | ->]; [reflexivity|]. destruct (sphere_at _ B) as [[P H] s]. reflexivity.
Qed.
(* The sources read as lists keep their inputs in the generic type *)
Lemma gap_generic_at mid (B : Ty K) g : wide_keep -> (match g with S (S _) => mid = true | _ => True end) -> gap_ok (width K T) B g = true ->
  gap_ok (width K T) (snd (fst (sphere_at mid B))) g = true.
Proof.
  intros keep mg. destruct B as [|B t u g'|B t u]; [auto| |cbn [sphere_at]; destruct (sphere_at mid B) as [[P H] s]; auto].
  destruct (mid && is_star B) eqn:ms.
  - apply andb_true_iff in ms as [-> sB]. destruct B; try discriminate. cbn [gap_ok]. intros e. apply Nat.leb_le in e.
    destruct t as [i|D A0 r|k ix l]; cbn [sphere_at fst snd gap_ok]; apply Nat.leb_le.
    1,2: destruct (Nat.le_gt_cases 2 (width K T (var i))) as [w2|w1] || destruct (Nat.le_gt_cases 2 (width K T (coh D A0 r))) as [w2|w1];
      [pose proof (width_former K T _ w2) as f; contradiction|lia].
    destruct (Nat.le_gt_cases 2 (width K T (former k ix l))) as [w2|w1]; [pose proof (keep k ix l w2)|]; lia.
  - assert (step : sphere_at mid (arrg B t u g') = let '(P, G0, s) := sphere_at (match g' with S (S _) => true | _ => mid end) B in
      (extend (extend P G0) G0, arrg G0 (var (len P)) (var (S (len P))) g', sub_extend (sub_extend s t) u)) by (destruct mid, B; try discriminate; reflexivity).
    rewrite step. pose proof (is_star_generic (match g' with S (S _) => true | _ => mid end) B) as hs. destruct (sphere_at _ B) as [[P H] s]. cbn [fst snd] in *.
    rewrite !gap_ok_arrg, hs. destruct (is_star B) eqn:sB; [|auto]. intros e. apply Nat.leb_le in e. apply Nat.leb_le.
    destruct g as [|[|g]]; try lia. subst mid. discriminate.
Qed.
Lemma sphere_mid_ok G k ix l u g : wide_lists -> ok_ty G (arrg star (former k ix l) u g) -> 2 <= width K T (former k ix l) ->
  let m := sub_len l in let P := fold_left extend (repeat star (S m)) empty in let H := arrg star (former k ix (ids m)) (var m) g in
  (ok_ctx P * ok_ty P H * ok_sub G (sub_extend l u) P * (subst_ty H (sub_extend l u) = arrg star (former k ix l) u g))%type.
Proof.
  intros wl d w m P H.
  assert (parts : ((g = 0) * (has_arrows (@star K) = true) * ok_tm G (former k ix l) star * ok_tm G u star)%type) by (inversion d; subst; [auto|discriminate]).
  destruct parts as [[[-> sh] dt] du].
  inversion dt as [| |G0 k0 ix0 r s0 found all args e0 e1 e2]; subst.
  assert (res : result r = star) by (destruct (result r); try discriminate; reflexivity).
  pose proof (proj1 wl k ix r l found w) as ar. pose proof (sub_length _ _ _ args) as L. fold m in L.
  assert (wS : ok_sub (fold_left extend (repeat star (S m)) empty) (ids m) (arity r)).
  { rewrite ar. replace (len (arity r)) with m by (unfold m; lia). rewrite fold_stars_S.
    replace (ids m) with (@ids K (len (fold_left extend (repeat (@star K) m) empty))) by (now rewrite len_fold_stars).
    apply ids_into; [intros i A0; apply lookup_wk|apply stars_ok]. }
  assert (dF : ok_tm P (former k ix (ids m)) star).
  { replace (@star K) with (subst_ty (result r) (ids m)) by (now rewrite res). exact (ok_former K T _ k ix r _ found all wS). }
  assert (dV : ok_tm P (var m) star).
  { constructor. unfold P. rewrite fold_stars_S.
    replace (lookup _ m) with (lookup (extend (fold_left extend (repeat (@star K) m) empty) star) (len (fold_left extend (repeat (@star K) m) empty))) by (now rewrite len_fold_stars).
    apply lookup_last. }
  repeat split.
  - apply stars_ok.
  - constructor; [exact sh|constructor|exact dF|exact dV].
  - unfold P. rewrite fold_stars_S. constructor; [|exact du]. rewrite ar, <- L in args. exact args.
  - unfold H, m. cbn [subst_ty subst_tm sub_lookup]. rewrite Nat.eqb_refl, ids_past, ids_through by lia. rewrite ?res. reflexivity.
Qed.
(* Every typed type has a typed generic type at the shared reading *)
Lemma sphere_ok_at mid G (A : Ty K) : wide_lists -> ok_ty G A -> (mid = true -> {g | gap_ok (width K T) A (S (S g)) = true}) ->
  let '(P, H, s) := sphere_at mid A in (ok_ctx P * ok_ty P H * ok_sub G s P * (subst_ty H s = A))%type.
Proof.
  intros wl. revert mid. induction A as [|B IH t u gg|B IH t u]; intros mid d pm; [repeat constructor|..].
  - assert (parts : (ok_ty G B * ok_tm G t B * ok_tm G u B)%type) by (inversion d; subst; auto).
    destruct parts as [[dB dt] du].
    destruct (mid && is_star B) eqn:ms.
    + apply andb_true_iff in ms as [-> sB]. destruct B; try discriminate.
      destruct (pm eq_refl) as [g0 e]. cbn [gap_ok] in e. apply Nat.leb_le in e.
      assert (w2 : 2 <= width K T t) by lia. pose proof (width_former K T t w2) as f. destruct t as [| |k ix l]; try contradiction.
      exact (sphere_mid_ok G k ix l u gg wl d w2).
    + assert (step : sphere_at mid (arrg B t u gg) = let '(P, G0, s) := sphere_at (match gg with S (S _) => true | _ => mid end) B in
        (extend (extend P G0) G0, arrg G0 (var (len P)) (var (S (len P))) gg, sub_extend (sub_extend s t) u)) by (destruct mid, B; try discriminate; reflexivity).
      rewrite step. set (mid' := match gg with S (S _) => true | _ => mid end).
      assert (top : ((gg = 0 /\ has_arrows B = true) + (gap_ok (width K T) B gg = true))%type) by (inversion d; subst; [left; auto|right; auto]).
      assert (pm' : mid' = true -> {g | gap_ok (width K T) B (S (S g)) = true}).
      { unfold mid'. destruct gg as [|[|g0]]; [| |intros _; exists g0; destruct top as [[e _]|gp]; [discriminate|exact gp]];
          intros hm; destruct (pm hm) as [g1 e]; rewrite gap_ok_arrg in e; destruct (is_star B) eqn:sB;
          try (subst mid; discriminate); discriminate. }
      assert (mg : match gg with S (S _) => mid' = true | _ => True end) by (unfold mid'; destruct gg as [|[|]]; auto).
      pose proof (gap_generic_at mid' B gg (proj2 wl) mg) as gG. pose proof (IH mid' dB pm') as hB.
      assert (sa : forall mm, has_arrows (snd (fst (sphere_at mm B))) = has_arrows B).
      { intros mm. destruct B as [|B0 t0 u0 [|g0]|B0 t0 u0]; try reflexivity.
        - destruct (sphere_arrg_cases mm B0 t0 u0 0) as [(? & ? & ? & _ & _ & _ & ->) | ->]; [reflexivity|]. destruct (sphere_at _ B0) as [[? ?] ?]; reflexivity.
        - destruct (sphere_arrg_cases mm B0 t0 u0 (S g0)) as [(? & ? & ? & _ & _ & _ & ->) | ->]; [reflexivity|]. destruct (sphere_at _ B0) as [[? ?] ?]; reflexivity.
        - cbn [sphere_at]. destruct (sphere_at mm B0) as [[? ?] ?]; reflexivity. }
      specialize (sa mid'). destruct (sphere_at mid' B) as [[P H] s]. cbn [fst snd] in *. destruct hB as [[[wf ty] args] back].
      destruct (poles_step P H s G B t u wf ty args back dt du) as [[[[[[[a b] c] e] f] g7] h] i].
      refine (((a, _), f), _); [|cbn [subst_ty subst_tm]; congruence].
      destruct top as [[-> sh]|gp].
      * constructor; [congruence|assumption..].
      * destruct gg as [|g]; [|constructor; [now apply gG|assumption..]].
        inversion d; subst. constructor; [congruence|assumption..].
  - assert (parts : (ok_ty G B * ok_tm G t B * ok_tm G u B)%type) by (inversion d; subst; auto).
    destruct parts as [[dB dt] du].
    assert (pm' : mid = true -> {g | gap_ok (width K T) B (S (S g)) = true}) by (intros hm; destruct (pm hm) as [g e]; discriminate).
    pose proof (IH mid dB pm') as hB. cbn [sphere_at]. destruct (sphere_at mid B) as [[P H] s]. destruct hB as [[[wf ty] args] back].
    destruct (poles_step P H s G B t u wf ty args back dt du) as [[[[[[[a b] c] e] f] g7] h] i].
    refine (((a, _), f), _); [|cbn [subst_ty subst_tm]; congruence]. now constructor.
Qed.
Lemma sphere_ok_wide G (A : Ty K) : wide_lists -> ok_ty G A ->
  (ok_ctx (poles A) * ok_ty (poles A) (generic A) * ok_sub G (boundary A) (poles A) * (subst_ty (generic A) (boundary A) = A))%type.
Proof. intros wl d. pose proof (sphere_ok_at false G A wl d ltac:(discriminate)) as h. unfold poles, generic, boundary. destruct (sphere A) as [[P H] s]. exact h. Qed.

(* A substitution into Θ, b : B, c : a ≡ b *)
Lemma motive_sub G P B a s b c : ok_ty P B -> ok_tm P a B -> ok_sub G s P -> ok_tm G b (subst_ty B s) ->
  ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) -> ok_sub G (sub_extend (sub_extend s b) c) (motive_ctx P B a).
Proof.
  intros ty da args db dc. pose proof (sub_length _ _ _ args) as length. constructor; [now constructor|].
  cbn [subst_ty subst_tm]. rewrite (sub_last _ _ _ length).
  rewrite (proj1 unused) by (rewrite length; exact (ty_scope K T _ _ ty)).
  now rewrite (proj1 (proj2 unused)) by (rewrite length; exact (tm_scope K T _ _ _ da)).
Qed.
Lemma motive_ok P B a : ok_ctx P -> ok_ty P B -> ok_tm P a B -> ok_ctx (motive_ctx P B a).
Proof.
  intros wf ty da. assert (wf1 : ok_ctx (extend P B)) by now constructor.
  constructor; [exact wf1|]. apply eqv_ok; [exact wf1|now apply wk_tm|apply last_ok].
Qed.
Fixpoint all_arrows (A : Ty K) : bool := match A with star => true | arr B _ _ => all_arrows B | _ => false end.
Lemma all_last A : all_arrows A = true -> last_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; discriminate. Qed.
Lemma arrows_below G A : has_arrows A = true -> ok_ty G A -> all_arrows A = true.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; intros shape d; try discriminate; [reflexivity|]. inversion d; subst. cbn. auto.
Qed.
Lemma pure_sphere A : all_arrows A = true -> pure_ctx (@poles K A) = true /\ pure_ty (@generic K A) = true.
Proof.
  unfold poles, generic. induction A as [|B IH t u [|n]|B IH t u]; cbn; try discriminate; try (intros; discriminate); [now split|]. intros below.
  specialize (IH below). destruct (sphere B) as [[P H] s]. cbn [fst snd] in *. destruct IH as [a b]. cbn. now rewrite a, b.
Qed.
Hypothesis unit_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (extend (poles A) (generic A)) = true /\
  coherence_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) ||
  operation_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Hypothesis then_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (then_ctx A) = true /\
  coherence_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) || operation_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) = true.

Ltac by_lookup := constructor; cbn [lookup len]; decide_eqs; reflexivity.

Section Shape.
Context (G : Ctx K) (A : Ty K) (wfG : ok_ctx G) (shape : has_arrows A = true) (dA : ok_ty G A).
Local Notation lowA := (low_of_arrows G A shape dA).
Local Notation P := (poles A). Local Notation H := (generic A). Local Notation n := (len (@poles K A)).
Lemma parts_ok : (ok_ctx P * ok_ty P H * ok_sub G (boundary A) P * (subst_ty H (boundary A) = A) * (has_arrows H = true))%type.
Proof.
  destruct (sphere_ok G A dA lowA) as [[[a b] c] d]. repeat split; auto.
  now rewrite has_arrows_generic.
Qed.
Lemma bl : sub_len (@boundary K A) = n. Proof. exact (sub_length _ _ _ (snd (fst (fst parts_ok)))). Qed.
Lemma inH k : n <= k -> ty_in k H = true.
Proof. intros le. apply (proj1 (in_more _ _ le)). exact (ty_scope K T _ _ (snd (fst (fst (fst parts_ok))))). Qed.
Lemma H_sub r t : n <= sub_len r -> subst_ty H (sub_extend r t) = subst_ty H r.
Proof. intros le. apply unused. now apply inH. Qed.
End Shape.
Ltac subs L := cbn [subst_ty subst_tm sub_lookup sub_len]; rewrite ?L; decide_eqs.

Lemma then_ok G A x y z p q : ok_ctx G -> has_arrows A = true -> ok_ty G A -> ok_tm G x A -> ok_tm G y A -> ok_tm G z A ->
  ok_tm G p (arr A x y) -> ok_tm G q (arr A y z) -> ok_tm G (then_ A x y z p q) (arr A x z).
Proof.
  intros wfG shape dA dx dy dz dp dq. destruct (parts_ok G A shape dA) as [[[[wf ty] args] back] shapeH].
  pose proof (bl G A shape dA) as L. pose proof (H_sub G A shape dA) as off. pose proof (arrows_below G A shape dA) as below.
  destruct (pure_sphere A below) as [pc pt]. destruct (then_shape A below) as [ps op].
  assert (full : arr A x z = subst_ty (arr (generic A) (var (len (poles A))) (var (len (poles A) + 3)))
     (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) x) y) p) z) q)).
  { cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs L. }
  rewrite full. unfold then_.
  assert (w1 : ok_ctx (extend (poles A) (generic A))) by now constructor.
  assert (w2 : ok_ctx (extend (extend (poles A) (generic A)) (generic A))) by (constructor; [exact w1|now apply wk_ty]).
  assert (t2 : ok_ty (extend (extend (poles A) (generic A)) (generic A)) (generic A)) by (now apply wk_ty; [|apply wk_ty]).
  assert (w3 : ok_ctx (extend (extend (extend (poles A) (generic A)) (generic A)) (arr (generic A) (var (len (poles A))) (var (S (len (poles A))))))).
  { constructor; [exact w2|]. constructor; [exact shapeH|exact t2|by_lookup|by_lookup]. }
  assert (t3 := wk_ty T _ (arr (generic A) (var (len (poles A))) (var (S (len (poles A))))) _ w2 t2).
  assert (w4 := ok_extend K T _ _ w3 t3). assert (t4 := wk_ty T _ (generic A) _ w3 t3).
  assert (w5 : ok_ctx (then_ctx A)).
  { constructor; [exact w4|]. constructor; [exact shapeH|exact t4|by_lookup|by_lookup]. }
  apply ok_coh; try assumption.
  - unfold then_ctx. cbn. now rewrite pc, pt.
  - cbn. now rewrite pt.
  - unfold then_ctx. constructor; [exact shapeH|exact (wk_ty T _ _ _ w4 t4)|by_lookup|by_lookup].
  - unfold then_ctx. repeat (constructor; [|]); try exact args;
      cbn [subst_ty]; rewrite ?off by (cbn [sub_len]; lia); rewrite ?back; subs L; assumption.
Qed.
Lemma unit_ok G A x : ok_ctx G -> has_arrows A = true -> ok_ty G A -> ok_tm G x A -> ok_tm G (unit_ A x) (arr A x x).
Proof.
  intros wfG shape dA dx. destruct (parts_ok G A shape dA) as [[[[wf ty] args] back] shapeH].
  pose proof (bl G A shape dA) as L. pose proof (H_sub G A shape dA) as off. pose proof (arrows_below G A shape dA) as below.
  destruct (pure_sphere A below) as [pc pt]. destruct (unit_shape A below) as [ps op].
  assert (full : arr A x x = subst_ty (arr (generic A) (var (len (poles A))) (var (len (poles A)))) (sub_extend (boundary A) x)).
  { cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs L. }
  rewrite full. unfold unit_. assert (w1 : ok_ctx (extend (poles A) (generic A))) by now constructor.
  apply ok_coh; try assumption.
  - cbn. now rewrite pc, pt.
  - cbn. now rewrite pt.
  - constructor; [exact shapeH|now apply wk_ty|by_lookup|by_lookup].
  - constructor; [exact args|now rewrite back].
Qed.

(* Composites and units at the generic type, under a substitution that extends A's boundary *)
Definition over (A : Ty K) (s : Sub K) : Prop := compose (ids (len (poles A))) s = boundary A.
Lemma over_start G A : has_arrows A = true -> ok_ty G A -> over A (boundary A).
Proof. intros shape d. apply ids_through. exact (bl G A shape d). Qed.
Lemma over_more A s t : over A s -> len (poles A) <= sub_len s -> over A (sub_extend s t).
Proof. intros o le. unfold over. now rewrite ids_past. Qed.
Lemma then_subst A x y z p q s : over A s -> subst_tm (then_ (generic A) x y z p q) s =
  then_ A (subst_tm x s) (subst_tm y s) (subst_tm z s) (subst_tm p s) (subst_tm q s).
Proof.
  intros o. unfold then_, then_ctx. destruct (generic_shape A) as [-> [-> ->]]. cbn [subst_tm compose]. now rewrite o.
Qed.
Lemma unit_subst A x s : over A s -> subst_tm (unit_ (generic A) x) s = unit_ A (subst_tm x s).
Proof. intros o. unfold unit_. destruct (generic_shape A) as [-> [-> ->]]. cbn [subst_tm compose]. now rewrite o. Qed.
(* The context of inverse data *)
Section Inverse.
Context (G : Ctx K) (A : Ty K) (wfG : ok_ctx G) (shape : has_arrows A = true) (dA : ok_ty G A).
Local Notation lowA := (low_of_arrows G A shape dA).
Local Notation H := (generic A). Local Notation n := (len (@poles K A)).
Lemma data_ctx_ok : (ok_ctx (data_ctx H) * ok_ty (data_ctx H) H * (len (data_ctx H) = (n + 7)%nat) *
  ok_tm (data_ctx H) (var n) H * ok_tm (data_ctx H) (var (n + 1)%nat) H *
  ok_tm (data_ctx H) (var (n + 2)%nat) (arr H (var n) (var (n + 1)%nat)))%type.
Proof.
  destruct (parts_ok G A shape dA) as [[[[wf ty] _] _] shapeH]. destruct (generic_shape A) as [e1 [e2 _]].
  unfold data_ctx. rewrite e2.
  assert (w1 := ok_extend K T _ _ wf ty). assert (t1 := wk_next T _ _ _ wf ty ty).
  assert (w2 := ok_extend K T _ _ w1 t1). assert (t2 := wk_next T _ _ _ w1 t1 t1).
  match goal with |- context [extend (extend (extend (poles A) H) H) ?X] => assert (a2 : ok_ty (extend (extend (poles A) H) H) X)
    by (constructor; [exact shapeH|exact t2|by_lookup|by_lookup]) end.
  assert (w3 := ok_extend K T _ _ w2 a2). assert (t3 := wk_next T _ _ _ w2 a2 t2).
  match goal with |- context [extend (extend ?E (arr H (var (n + 1)) (var n))) (arr H (var (n + 1)) (var n))] =>
    assert (a3 : ok_ty E (arr H (var (n + 1)) (var n))) by (constructor; [exact shapeH|exact t3|by_lookup|by_lookup]) end.
  assert (w4 := ok_extend K T _ _ w3 a3). assert (t4 := wk_next T _ _ _ w3 a3 t3). assert (a4 := wk_next T _ _ _ w3 a3 a3).
  assert (w5 := ok_extend K T _ _ w4 a4). assert (t5 := wk_next T _ _ _ w4 a4 t4).
  match goal with |- context [extend ?E (eqv (arr H (var (n + 1)) (var (n + 1))) ?X ?Y)] =>
    assert (a5 : ok_ty E (eqv (arr H (var (n + 1)) (var (n + 1))) X Y))
      by (apply eqv_ok; [exact w5|apply then_ok; try assumption; by_lookup|apply unit_ok; try assumption; by_lookup]) end.
  assert (w6 := ok_extend K T _ _ w5 a5). assert (t6 := wk_next T _ _ _ w5 a5 t5).
  match goal with |- context [extend ?E (eqv (arr H (var n) (var n)) ?X ?Y)] =>
    assert (a6 : ok_ty E (eqv (arr H (var n) (var n)) X Y))
      by (apply eqv_ok; [exact w6|apply then_ok; try assumption; by_lookup|apply unit_ok; try assumption; by_lookup]) end.
  assert (w7 := ok_extend K T _ _ w6 a6). assert (t7 := wk_next T _ _ _ w6 a6 t6).
  repeat split; [exact w7|exact t7|cbn; lia|by_lookup|by_lookup|by_lookup].
Qed.
Context (a b t s s' l r : Tm K) (da : ok_tm G a A) (db : ok_tm G b A) (dt : ok_tm G t (arr A a b))
  (ds : ok_tm G s (arr A b a)) (ds' : ok_tm G s' (arr A b a))
  (dl : ok_tm G l (eqv (arr A b b) (then_ A b a b s t) (unit_ A b))) (dr : ok_tm G r (eqv (arr A a a) (then_ A a b a t s') (unit_ A a))).
Local Notation sub := (data_sub A a b t s s' l r).
Lemma data_sub_ok : (ok_sub G sub (data_ctx H) * over A sub * (subst_ty H sub = A) * (sub_len sub = (n + 7)%nat))%type.
Proof.
  destruct (parts_ok G A shape dA) as [[[[wf ty] args] back] shapeH]. destruct (generic_shape A) as [e1 [e2 _]].
  pose proof (bl G A shape dA) as L. pose proof (H_sub G A shape dA) as off. pose proof (over_start G A shape dA) as o.
  unfold data_sub. repeat split.
  - unfold data_ctx. rewrite e2. repeat (constructor; [|]); try exact args; cbn [subst_ty];
      rewrite ?then_subst, ?unit_subst by (repeat apply over_more; cbn [sub_len]; try lia; exact o);
      rewrite ?off by (cbn [sub_len]; lia); rewrite ?back; subs L; assumption.
  - repeat apply over_more; cbn [sub_len]; try lia; exact o.
  - now rewrite !off by (cbn [sub_len]; lia).
  - cbn [sub_len]. lia.
Qed.
End Inverse.
End Typed.

(* a cell type built from a type with arrows is in the last gap *)
Ltac solve_last := match goal with |- last_gaps ?A = true => assert_fails (is_evar A); try (has_evar A; fail 2) end;
  repeat match goal with |- context [last_gaps ?X] => is_var X; unfold X end; rewrite ?last_subst, ?last_generic; cbn [last_gaps Nat.eqb andb]; rewrite ?last_subst, ?last_generic;
  first [assumption | reflexivity | match goal with h : has_arrows ?W = true, d : Typing.ok_ty _ _ _ ?W |- last_gaps ?W = true => exact (all_last W (arrows_below _ _ W h d)) end].
(* Each source read as a list is one: from typing, from first and last gaps, through
   substitution and generic types *)
Create HintDb lists.
Ltac lists_tac := solve [assumption
  | apply low_lists; solve [assumption | apply last_low; solve [assumption | auto with lists] | auto with lists | reflexivity]
  | eapply typed_lists; eassumption
  | apply lists_subst; lists_tac
  | apply (lists_generic_at false); lists_tac
  | reflexivity].

