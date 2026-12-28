(* DRAFT, never compiled. Work on it stopped on 2026-12-28. What the comment below says
   holds is what was meant to be proved. *)
(* The model in truth values: an object is a proposition, a map X → Y is a proof that
   X implies Y, and any two parallel maps are joined by exactly one cell of each kind.

   It is the smallest model in which ⊤ → ∅ has no cell. It says nothing about cells
   between maps, and it has no descent: gluing the family ⊤ over ⊤ to the family ⊥
   over ⊤ along ⊥ would give a family over ⊤ that is both. So it cannot be a model of
   the whole table. What it is for: its rows hold with nothing assumed about
   ω-categories, so the rules that hold here are consistent together, and what
   Core/Model.v asks of a model can be met.

   Here: the operation (eqv), contraction (con) and (con-β), and the multimap rows,
   for any type of heads. One axiom of Rocq's library is used, that equivalent
   propositions are equal. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia Logic.PropExtensionality.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Contract Core.Multimap Core.Model.
Import ListNotations.

(* The types: ⋆, and one for each proposition *)
Definition related (B : option Prop) (r : Prop) : option Prop := match B with None => Some r | Some _ => Some True end.
Definition truth {K : Type} (object : K -> Data K -> sdata Prop (option Prop) -> list Prop -> Prop) : @structure K := {|
  V := Prop; D := option Prop; star_ := None;
  arrg_ B t u _ := related B (t -> u); eqv_ B t u := related B (t <-> u);
  has v A := match A with None => True | Some P => P /\ v = True end;
  default := True; coh_ _ _ _ _ _ := True; head_ := object |}.

Section Truth.
Context {K : Type} (object : K -> Data K -> sdata Prop (option Prop) -> list Prop -> Prop).
Local Abbreviation M := (truth object).
Local Abbreviation ty := (r_ty M). Local Abbreviation tm := (r_tm M). Local Abbreviation cx := (r_ctx M).

Lemma cells_true A p v w : A <> star -> has M v (ty A p) -> has M w (ty A p) -> v = w.
Proof.
  destruct A as [|B t u g|B t u]; [contradiction|..]; intros _; cbn [r_ty truth has arrg_ eqv_];
    destruct (ty B p); cbn [related]; intros [_ ->] [_ ->]; reflexivity.
Qed.
(* Every cell above the maps is there. *)
Lemma cells_above B t u p : B <> star -> has M True (ty (eqv B t u) p) /\ forall g, has M True (ty (arrg B t u g) p).
Proof.
  intros high. assert (e : exists P, ty B p = Some P) by (destruct B as [|B' ? ? ?|B' ? ?]; [contradiction|..]; cbn [r_ty truth arrg_ eqv_]; destruct (ty B' p); eexists; reflexivity).
  destruct e as [P e]. cbn [r_ty truth has arrg_ eqv_] in *. rewrite e. cbn. auto.
Qed.
Lemma same_ends B t u p v : has M v (ty (eqv B t u) p) -> has M (tm t p) (ty B p) -> has M (tm u p) (ty B p) -> tm t p = tm u p.
Proof.
  intros c ht hu. destruct B as [|B' a b g|B' a b]; [|eapply cells_true; [|exact ht|exact hu]; discriminate..].
  apply propositional_extensionality. exact (proj1 c).
Qed.

Context (cell : coh_name -> K) (same : K -> K -> bool) (same_sound : forall a b, same a b = true -> a = b).
Context (object_cell : forall c ix d p, object (cell c) ix d p = True).
Context (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Local Abbreviation rows := (coh_rows_with cell same extra accept).
Definition row_true (k : K) (ix : Data K) (r : row K) : Prop := Forall (holds M) (given r) ->
  forall p, cx (arity r) p -> has M (head_ M k ix (r_data M ix) p) (ty (result r) p).

(* What [contractible] finds *)
Lemma contractible_shape E G B u : contractible same E = Some (G, B, u) -> tm_in (len G) u = true /\
  (E = extend (extend G B) (eqv B u (var (len G))) \/ E = extend (extend G B) (eqv B (var (len G)) u)).
Proof.
  destruct (eqb_sound K same same_sound) as [sty [stm _]].
  destruct E as [|[|G' B'] [|? ? ? ?|C l r]]; try discriminate. cbn [contractible].
  destruct (eqb_ty K same C B') eqn:e; [|discriminate]. apply sty in e as ->.
  destruct (eqb_tm K same r (var (len G')) && tm_in (len G') l) eqn:e.
  - intros [= <- <- <-]. apply andb_true_iff in e as [e i]. apply stm in e as ->. auto.
  - destruct (eqb_tm K same l (var (len G')) && tm_in (len G') r) eqn:f; [|discriminate].
    intros [= <- <- <-]. apply andb_true_iff in f as [f i]. apply stm in f as ->. auto.
Qed.
(* A telescope that contracts has one point over each point of Γ. *)
Lemma one_point E G B u p : contractible same E = Some (G, B, u) -> holds M (is_ctx E) -> holds M (is_sub G (start cell same G B u) E) ->
  cx E p -> exists c y g, p = c :: y :: g /\ cx G g /\ r_sub M (start cell same G B u) g = p.
Proof.
  intros found [closed good] [_ [_ point]] q. specialize (point closed). destruct (contractible_shape E G B u found) as [inside shape].
  assert (e : exists l r, E = extend (extend G B) (eqv B l r)) by (destruct shape as [->| ->]; eauto). destruct e as [l [r e]].
  rewrite e in q. destruct p as [|c [|y g]]; try (cbn in q; tauto). destruct q as [[qg hy] hc].
  exists c, y, g. split; [reflexivity|]. split; [exact qg|]. pose proof (point g qg) as at_start.
  pose proof (point_length M G g qg) as lg. unfold start in *. cbn [r_sub] in *. rewrite <- lg, r_ids_all in *.
  rewrite e in at_start, good. destruct at_start as [[_ hu] hr]. destruct good as [_ good]. specialize (good (y :: g) (conj qg hy)). destruct good as [_ [hl hr']].
  assert (at_y : tm u g = y).
  { pose proof (same_ends B l r (y :: g) c hc hl hr') as eq. rewrite lg in shape.
    destruct shape as [s|s]; rewrite e in s; injection s as -> ->; cbn [r_tm at_level] in eq; rewrite lg, Nat.eqb_refl in eq;
      rewrite (proj1 (proj2 (reading_unused M))) in eq by (rewrite lg; exact inside); congruence. }
  rewrite at_y in *. f_equal. eapply cells_true; [|exact hr|exact hc]. discriminate.
Qed.
Theorem con_true co ix r : rows (con_name co) ix = Some r -> row_true (cell (con_name co)) ix r.
Proof.
  intros found prem p q. cbn [truth head_]. rewrite object_cell. revert found.
  destruct ix as [|E [|] [| |C [| | | |]| |]| | |]; try discriminate. cbn [coh_rows_with].
  destruct (contractible same E) as [[[G B] u]|] eqn:shape; [|discriminate].
  destruct (eqb_ty K same C star) eqn:cell_type; [discriminate|]. cbn [negb].
  assert (high : C <> star) by (intros ->; discriminate cell_type).
  assert (high0 : subst_ty C (start cell same G B u) <> star) by (destruct C; [contradiction|discriminate..]).
  intros [= <-]. destruct co; cbn [premises arity result given] in *.
  - exact (proj1 (cells_above _ _ _ p high0)).
  - inversion prem as [|? ? _ prem']; subst. inversion prem' as [|? ? hC prem'']; subst. inversion prem'' as [|? ? hs _]; subst.
    destruct p as [|c p]; [contradiction|]. destruct q as [q hc]. destruct hC as [good [inC _]].
    destruct (one_point E G B u p shape good hs q) as [c' [y [g [ep [qg es]]]]].
    pose proof (point_length M E p q) as lp. pose proof (point_length M G g qg) as lg. destruct hs as [_ [[inS lS] _]].
    rewrite (proj1 (reading_unused M)) by (rewrite lp; exact inC).
    assert (in0 : ty_in (len G) (subst_ty C (start cell same G B u)) = true) by (apply (proj1 (subst_in (len G))); [now rewrite lS|exact inS]).
    subst p. rewrite !(proj1 (reading_unused M)) in hc by (cbn [length]; rewrite lg; first [exact in0|exact (proj1 (in_more (len G) (S (len G)) (Nat.le_succ_diag_r _)) _ in0)]).
    rewrite (proj1 (reading_subst M)) in hc by (rewrite lS; exact inC). rewrite es in hc.
    destruct (ty C (c' :: y :: g)) as [P|]; [|exact I]. split; [exact (proj1 hc)|reflexivity].
Qed.
Theorem eqv_true co ix r : rows (eqv_name co) ix = Some r -> row_true (cell (eqv_name co)) ix r.
Proof.
  intros found prem p q. cbn [truth head_]. rewrite object_cell. revert found.
  destruct ix as [| |G [| | | |]| |]; try discriminate. cbn [coh_rows_with].
  destruct (_ && _); [|discriminate]. intros [= <-]. destruct co; cbn [arity result] in *.
  - apply cells_above. discriminate.
  - destruct G as [|B t u g|B t u]; [|apply cells_above; discriminate..].
    cbn in q. repeat (destruct p as [|? p]; try tauto). cbn. tauto.
Qed.
End Truth.
