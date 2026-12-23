(* T_≈ and the values of SurfaceValue.v (notes/drafts/surface-normal-form-converse.md §5).

   The clauses of ≈ are a parameter. If a clause relates only terms that have the same value
   wherever both are at home, then so does a step ([step_sound]), a term typed in T_≈ is at
   home at the value of its type ([typed_home]), and two terms related by ≈ have the same
   value in every environment that fits their context ([approx_sound]).

   With no clauses at all this is about the kernel: [kernel_home]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.SurfaceTheory.
From CaTTExp Require Import Surface.Values Core.SurfaceValue.
Import ListNotations.

Section Sound.
Context {K : Type} (T : table K) (rule_name : K -> option bool).
(* A row of the coherence rule has the context of its index as arity, and the type of its index as result *)
Hypothesis rule_rows : forall k b D ms A d r, rule_name k = Some b -> term_rows K T k (d_ctx D ms (d_ty A d)) = Some r -> arity r = D /\ result r = A /\ is_arrow A.
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation sub_home := (sub_home rule_name).
Local Abbreviation args_home := (args_home rule_name). Local Abbreviation ctx_home := (ctx_home rule_name). Local Abbreviation goods := (Forall good).

Lemma args_len D l h : args_home D l h -> length l = len D /\ length h = len D.
Proof. revert l h. induction D as [|D IH A]; intros [|f l] [|g h]; cbn; try easy. intros [a _]. destruct (IH _ _ a). split; congruence. Qed.
Lemma args_fits D s r : goods r -> args_home D (sub_value s r) (sub_home s r) -> fits D (bind D (sub_value s r)).
Proof. intros g h. apply args_len in h as [h _]. rewrite sub_value_len in h. now apply sub_fits. Qed.

(* The equations of evaluation *)
Lemma value_arr A t u g r : ty_value (arrg A t u g) r = ty_value A r ++ [(tm_value t r (ty_value A r), tm_value u r (ty_value A r))]. Proof. reflexivity. Qed.
Lemma value_eqv A t u r : ty_value (eqv A t u) r = ty_value A r ++ [(tm_value t r (ty_value A r), tm_value u r (ty_value A r))]. Proof. reflexivity. Qed.
Lemma home_ends A t u r B : (exists g, B = arrg A t u g) \/ B = eqv A t u -> ty_home B r <-> ty_home A r /\ tm_home t r (ty_value A r) /\ tm_home u r (ty_value A r). Proof. intros [[g ->] | ->]; reflexivity. Qed.
Lemma bind_cons D A s t r : bind (extend D A) (sub_value (sub_extend s t) r) = let a := bind D (sub_value s r) in (ty_value A a, tm_value t r (ty_value A a)) :: a. Proof. reflexivity. Qed.
Lemma args_cons D A s t r : args_home (extend D A) (sub_value (sub_extend s t) r) (sub_home (sub_extend s t) r) <->
  args_home D (sub_value s r) (sub_home s r) /\ tm_home t r (ty_value A (bind D (sub_value s r))). Proof. reflexivity. Qed.

(* ** An entry that comes later does not matter *)
Lemma entry_below r i c : entry r i = Some c -> i < length r.
Proof. induction r as [|d r IH]; cbn; [discriminate|]. destruct (Nat.eqb_spec i (length r)); [lia|]. intros h. apply IH in h. lia. Qed.
Lemma head_none k ix s : head rule_name (former k ix s) = None -> (forall r p, tm_value (former k ix s) r p = fill p) /\ (forall r p, tm_home (former k ix s) r p).
Proof.
  cbn. destruct (rule_name k) as [b|]; [|now split]. destruct ix as [|D0 ms d|A0 d|v d|v d]; try (now destruct b); destruct d as [|D' ms' d|A0 d|v d|v d]; try (now destruct b).
Qed.
(* A term of the coherence rule sees the environment only through its arguments *)
Lemma args_enough t b D A s s' r r' p : head rule_name t = Some (b, D, A, s) -> s = s' ->
  (forall D, bind D (sub_value s r') = bind D (sub_value s r) /\ (args_home D (sub_value s r) (sub_home s r) -> args_home D (sub_value s r') (sub_home s r'))) ->
  tm_value t r' p = tm_value t r p /\ (tm_home t r p -> tm_home t r' p).
Proof.
  intros h _ all. destruct (all D) as [e o]. rewrite !(value_head rule_name t b D A s) by exact h. rewrite !(home_head rule_name t b D A s) by exact h. unfold head_home. rewrite e.
  split; [reflexivity|]. intros (x & y & z & w & u). repeat split; auto.
Qed.
Lemma value_weaken c r :
  (forall A, ty_in (length r) A = true -> ty_value A (c :: r) = ty_value A r /\ (ty_home A r -> ty_home A (c :: r))) /\
  (forall t, tm_in (length r) t = true -> forall p, tm_value t (c :: r) p = tm_value t r p /\ (tm_home t r p -> tm_home t (c :: r) p)) /\
  (forall s, sub_in (length r) s = true -> forall D, bind D (sub_value s (c :: r)) = bind D (sub_value s r) /\
    (args_home D (sub_value s r) (sub_home s r) -> args_home D (sub_value s (c :: r)) (sub_home s (c :: r)))).
Proof.
  apply syntax_ind.
  - easy.
  - intros A IA t It u Iu ? h. cbn [ty_in] in h. apply andb_true_iff in h as [ha h]. apply andb_true_iff in h as [ht hu]. destruct (IA ha) as [ea oa]. cbn. rewrite ea, (proj1 (It ht _)), (proj1 (Iu hu _)).
    split; [reflexivity|]. intros (x & y & z). split; [now apply oa|]. split; [now apply It|now apply Iu].
  - intros A IA t It u Iu h. cbn [ty_in] in h. apply andb_true_iff in h as [ha h]. apply andb_true_iff in h as [ht hu]. destruct (IA ha) as [ea oa]. cbn. rewrite ea, (proj1 (It ht _)), (proj1 (Iu hu _)).
    split; [reflexivity|]. intros (x & y & z). split; [now apply oa|]. split; [now apply It|now apply Iu].
  - intros i h p. cbn [tm_in] in h. apply Nat.ltb_lt in h. cbn. destruct (Nat.eqb_spec i (length r)); [lia|]. now split.
  - intros D A s Is h p. cbn [tm_in] in h. apply (args_enough _ true D A s s); auto.
  - intros k ix s Is h p. cbn [tm_in] in h. destruct (head rule_name (former k ix s)) as [[[[b D] A] q]|] eqn:e.
    + assert (q = s) as -> by (cbn in e; destruct (rule_name k); [|discriminate]; destruct ix as [|D0 ms d|A0 d|v d|v d]; try discriminate; destruct d as [|D' ms' d|A0 d|v d|v d]; try discriminate; now injection e).
      apply (args_enough _ b D A s s); auto.
    + destruct (head_none k ix s e) as [x y]. split; [now rewrite !x|]. intros _. apply y.
  - intros _ [|D A]; now split.
  - intros s Is t It h [|D A]; [now split|]. cbn [sub_in] in h. apply andb_true_iff in h as [hs ht]. destruct (Is hs D) as [e o]. cbn. rewrite e, (proj1 (It ht _)).
    split; [reflexivity|]. intros [x y]. split; [now apply o|now apply It].
Qed.
Lemma fits_entry G r i A : ctx_in G = true -> ctx_home G -> fits G r -> lookup G i = Some A -> exists c, entry r i = Some c /\ fst c = ty_value A r /\ ty_home A r.
Proof.
  revert r. induction G as [|G IH B]; intros [|c r]; cbn [lookup]; try easy. cbn [ctx_in]. intros h [hG hB] (f & e & g). apply andb_true_iff in h as [cl clB].
  pose proof (fits_len rule_name G r f) as size. rewrite <- size in clB. cbn [entry]. rewrite size. destruct (Nat.eqb_spec i (len G)) as [->|ne].
  - intros [= <-]. exists c. destruct (proj1 (value_weaken c r) B clB) as [x y]. repeat split; [now rewrite x|]. apply y, hB, f.
  - intros found. destruct (IH r cl hG f found) as (d & a & b & o). exists d. assert (clA : ty_in (length r) A = true) by (rewrite size; apply (proj1 (in_more i (len G) (Nat.lt_le_incl _ _ (lookup_below G i A found)))); now apply (lookup_in G)).
    destruct (proj1 (value_weaken c r) A clA) as [x y]. repeat split; [exact a|now rewrite x|now apply y].
Qed.

(* ** Contexts that are related entry by entry *)
Fixpoint ctx_same (D E : Ctx K) : Prop := match D, E with
  | empty, empty => True | extend D A, extend E B => ctx_same D E /\ (dim A = dim B /\ forall a, fits D a -> ty_value A a = ty_value B a) | _, _ => False end.
Lemma same_fits D E a : ctx_same D E -> fits D a -> fits E a.
Proof.
  revert E a. induction D as [|D IH A]; intros [|E B] [|c a]; cbn; try easy. intros [s [_ e]] (f & x & g). split; [now apply IH|]. split; [now rewrite <- e|exact g].
Qed.
Lemma same_generic D E : ctx_same D E -> generic_env D = generic_env E /\ dims D = dims E.
Proof.
  revert E. induction D as [|D IH A]; intros [|E B]; try easy. intros [s [d e]]. destruct (IH E s) as [x y]. pose proof (e _ (generic_fits rule_name D)) as t.
  split; [|cbn; now rewrite y, d].
  change ((ty_value A (generic_env D), leaf (generic (length (generic_env D)) (length (ty_value A (generic_env D))))) :: generic_env D =
    (ty_value B (generic_env E), leaf (generic (length (generic_env E)) (length (ty_value B (generic_env E))))) :: generic_env E). now rewrite <- x, <- t.
Qed.

(* ** Steps *)
Context (P : Tm K -> Tm K -> Prop) (comparable : K -> Data K -> Data K -> Prop).
Definition clause_sound : Prop := forall t u r p, P t u -> goods r -> tm_home t r p -> tm_home u r p -> tm_value t r p = tm_value u r p.
Hypothesis clauses : clause_sound.
Definition same_ty A B := forall r, goods r -> ty_home A r -> ty_home B r -> ty_value A r = ty_value B r.
Definition same_ctx D E := ctx_home D -> ctx_home E -> ctx_same D E.
Definition same_index d e : Prop := match d, e with
  | d_ctx D _ d, d_ctx E _ e => same_ctx D E /\ match d, e with d_ty A _, d_ty B _ => dim A = dim B /\ same_ty A B | d_ty _ _, _ | _, d_ty _ _ => False | _, _ => True end
  | d_ty A _, d_ty B _ => dim A = dim B /\ same_ty A B | d_ctx _ _ _, _ | _, d_ctx _ _ _ | d_ty _ _, _ | _, d_ty _ _ => False | _, _ => True end.
(* The two sides of the coherence rule *)
Lemma head_same b D E A B s s' r p : goods r -> ctx_same D E -> dim A = dim B -> same_ty A B -> bind D (sub_value s r) = bind E (sub_value s' r) ->
  head_home rule_name D A s r p -> head_home rule_name E B s' r p -> head_value rule_name b D A (bind D (sub_value s r)) p = head_value rule_name b E B (bind E (sub_value s' r)) p.
Proof.
  intros g same d ab e (hD & hA & _ & args & eq) (hE & hB & _ & args' & eq'). unfold head_value. destruct b; [|reflexivity]. rewrite eq, eq', e.
  destruct (same_generic D E same) as [ge de]. rewrite de, ge.
  pose proof (generic_fits rule_name E) as fE. replace (ty_value B (generic_env E)) with (ty_value A (generic_env E)); [reflexivity|].
  apply ab; [now apply fits_good in fE|rewrite <- ge; apply hA, generic_fits|now apply hB].
Qed.
Theorem step_sound :
  (forall A B, step_ty K P comparable A B -> dim A = dim B /\ same_ty A B) /\
  (forall t u, step_tm K P comparable t u -> forall r p, goods r -> tm_home t r p -> tm_home u r p -> tm_value t r p = tm_value u r p) /\
  (forall D E, step_ctx K P comparable D E -> same_ctx D E) /\
  (forall s s', step_sub K P comparable s s' -> forall D E r, goods r -> ctx_same D E -> args_home D (sub_value s r) (sub_home s r) -> args_home E (sub_value s' r) (sub_home s' r) ->
    bind D (sub_value s r) = bind E (sub_value s' r)) /\
  (forall d e, step_data K P comparable d e -> same_index d e).
Proof.
  apply step_ind.
  - now split.
  - intros A B t t' u u' gp _ [d IA] _ It _ Iu. split; [cbn; congruence|]. intros r g h h'. apply (home_ends A t u) in h as (hA & ht & hu); [|eauto]. apply (home_ends B t' u') in h' as (hB & ht' & hu'); [|eauto]. rewrite ?value_arr, ?value_eqv. pose proof (IA r g hA hB) as q. rewrite <- q in *. now rewrite (It r _ g ht ht'), (Iu r _ g hu hu').
  - intros A B t t' u u' _ [d IA] _ It _ Iu. split; [cbn; congruence|]. intros r g h h'. apply (home_ends A t u) in h as (hA & ht & hu); [|auto]. apply (home_ends B t' u') in h' as (hB & ht' & hu'); [|auto]. rewrite ?value_arr, ?value_eqv. pose proof (IA r g hA hB) as q. rewrite <- q in *. now rewrite (It r _ g ht ht'), (Iu r _ g hu hu').
  - intros t u c r p g ht hu. now apply clauses.
  - intros t u c r p g ht hu. symmetry. now apply clauses.
  - reflexivity.
  - intros D E A B s s' _ ID _ [d IA] _ Is r p g ht hu. apply (home_head rule_name (coh D A s) true D A s r p eq_refl) in ht. apply (home_head rule_name (coh E B s') true E B s' r p eq_refl) in hu.
    rewrite (value_head rule_name (coh D A s) true D A s r p eq_refl), (value_head rule_name (coh E B s') true E B s' r p eq_refl). pose proof ht as (hD & _ & _ & a & _). pose proof hu as (hE & _ & _ & a' & _).
    pose proof (ID hD hE) as same. now apply head_same; auto.
  - intros k ix iy s s' _ Ix _ _ Is r p g ht hu. destruct (head rule_name (former k ix s)) as [[[[b D] A] q]|] eqn:h.
    + destruct (head rule_name (former k iy s')) as [[[[b' E] B] q']|] eqn:h'.
      * rewrite (value_head rule_name _ _ _ _ _ _ _ h), (value_head rule_name _ _ _ _ _ _ _ h'). apply (home_head rule_name _ _ _ _ _ _ _ h) in ht. apply (home_head rule_name _ _ _ _ _ _ _ h') in hu.
        cbn in h, h'. destruct (rule_name k) as [b0|]; [|discriminate]. destruct ix as [|D0 ms d|A0 d|v d|v d]; try discriminate; destruct d as [|D' ms' d|A0 d|v d|v d]; try discriminate.
        destruct iy as [|E0 ms' e|B0 e|v e|v e]; try discriminate; destruct e as [|E' ms'' e|B0 e|v e|v e]; try discriminate. injection h as <- -> -> ->. injection h' as <- -> -> ->.
        destruct Ix as [ID [d1 IA]]. pose proof ht as (hD & _ & _ & a & _). pose proof hu as (hE & _ & _ & a' & _). pose proof (ID hD hE) as same. apply head_same; auto.
      * exfalso. cbn in h, h'. destruct (rule_name k) as [b0|]; [|discriminate]. destruct ix as [|D0 ms d|A0 d|v d|v d]; try discriminate; destruct d as [|D' ms' d|A0 d|v d|v d]; try discriminate.
        destruct iy as [|E0 ms' e|B0 e|v e|v e]; cbn in Ix; try easy; destruct e as [|E' ms'' e|B0 e|v e|v e]; cbn in Ix; try easy; discriminate.
    + destruct (head rule_name (former k iy s')) as [[[[b' E] B] q']|] eqn:h'.
      * exfalso. cbn in h, h'. destruct (rule_name k) as [b0|]; [|discriminate]. destruct iy as [|D0 ms d|A0 d|v d|v d]; try discriminate; destruct d as [|D' ms' d|A0 d|v d|v d]; try discriminate.
        destruct ix as [|E0 ms' e|B0 e|v e|v e]; cbn in Ix; try easy; destruct e as [|E' ms'' e|B0 e|v e|v e]; cbn in Ix; try easy; discriminate.
      * now rewrite (proj1 (head_none _ _ _ h)), (proj1 (head_none _ _ _ h')).
  - intros _ _. exact I.
  - intros D E A B _ ID _ [d IA] [hD hA] [hE hB]. pose proof (ID hD hE) as same. cbn. split; [exact same|]. split; [exact d|]. intros a f.
    apply IA; [now apply fits_good in f|now apply hA|apply hB; now apply (same_fits D)].
  - intros [|D A] [|E B] r _; cbn; try easy.
  - intros s s' t u _ Is _ It [|D A] [|E B] r g same a a'; try easy. destruct same as [same [d e]]. apply args_cons in a as [a ht]. apply args_cons in a' as [a' hu]. rewrite !bind_cons. cbv zeta.
    pose proof (Is D E r g same a a') as eq. rewrite <- eq in *. pose proof (e _ (args_fits D s r g a)) as q. rewrite <- q in *. now rewrite (It r _ g ht hu).
  - exact I.
  - intros D E ms d e _ ID _ Id. cbn. split; [exact ID|]. destruct d, e; cbn in Id; try exact I; easy.
  - intros A B d e _ IA _ _. exact IA.
  - intros. exact I.
  - intros. exact I.
Qed.

(* ** Typing *)
Definition premise_home (h : premise K) : Prop := match h with is_ty D A => ctx_home D /\ (ctx_in D = true /\ forall a, fits D a -> ty_home A a) | _ => True end.
Local Abbreviation sf_ctx := (sf_ctx K T P comparable). Local Abbreviation sf_ty := (sf_ty K T P comparable). Local Abbreviation sf_tm := (sf_tm K T P comparable).
Local Abbreviation sf_sub := (sf_sub K T P comparable). Local Abbreviation sf_premise := (sf_premise K T P comparable). Local Abbreviation sf_all := (sf_all K T P comparable).
Fixpoint typed_ctx G (d : sf_ctx G) {struct d} : ctx_home G
with typed_ty G A (d : sf_ty G A) {struct d} : ctx_in G = true -> ctx_home G -> forall r, fits G r -> ty_home A r
with typed_tm G t A (d : sf_tm G t A) {struct d} : ctx_in G = true -> ctx_home G -> forall r, fits G r -> ty_home A r /\ tm_home t r (ty_value A r)
with typed_sub G s D (d : sf_sub G s D) {struct d} : ctx_in G = true -> ctx_home G -> ctx_home D -> forall r, fits G r -> args_home D (sub_value s r) (sub_home s r)
with typed_premise h (d : sf_premise h) {struct d} : premise_home h
with typed_all hs (d : sf_all hs) {struct d} : match hs with h :: _ => premise_home h | [] => True end.
Proof.
  - destruct d as [|G A w a]; [exact I|]. pose proof (typed_ctx G w) as hG. split; [exact hG|]. exact (typed_ty G A a (sf_ctx_scope K T P comparable G w) hG).
  - destruct d as [G|G A t u h a x y|G A t u a x y|G A t u g gk a x y]; intros cl hG r f; [exact I|..];
      (split; [exact (typed_ty G A a cl hG r f)|split; [exact (proj2 (typed_tm G t A x cl hG r f))|exact (proj2 (typed_tm G u A y cl hG r f))]]).
  - destruct d as [G i A found|G D A t u s p1 p2 p3 p4 wd ty args|G k ix r0 s found all args|G t A B x b ab]; intros cl hG r f.
    + destruct (fits_entry G r i A cl hG f found) as (c & e & eq & h). split; [exact h|]. now exists c.
    + pose proof (typed_ctx D wd) as hD. pose proof (typed_ty D _ ty (sf_ctx_scope K T P comparable D wd) hD) as hA. pose proof (typed_sub G s D args cl hG hD r f) as a.
      pose proof (fits_good rule_name G r f) as g. pose proof (args_fits D s r g a) as fD. pose proof (args_len _ _ _ a) as [size _]. rewrite sub_value_len in size.
      destruct (proj1 (subst_value rule_name D s r size) (arr A t u) (hA _ fD)) as [e o]. split; [exact (o a)|]. rewrite e. cbn. repeat split; auto.
      all: apply hA; assumption.
    + pose proof (typed_all _ all) as (hD & clD & hA). pose proof (typed_sub G s _ args cl hG hD r f) as a.
      pose proof (fits_good rule_name G r f) as g. pose proof (args_fits _ s r g a) as fD. pose proof (args_len _ _ _ a) as [size _]. rewrite sub_value_len in size.
      destruct (proj1 (subst_value rule_name _ s r size) (result r0) (hA _ fD)) as [e o]. split; [exact (o a)|]. rewrite e.
      destruct (head rule_name (former k ix s)) as [[[[b D] A] q]|] eqn:h.
      * apply (home_head rule_name _ _ _ _ _ _ _ h). cbn in h. destruct (rule_name k) as [b0|] eqn:rk; [|discriminate]. destruct ix as [|D0 ms d|A0 d|v d|v d]; try discriminate; destruct d as [|D' ms' d|A0 d|v d|v d]; try discriminate.
        injection h as -> -> -> ->. destruct (rule_rows _ _ _ _ _ _ _ rk found) as (eD & eA & ar). rewrite eD, eA in *. repeat split; auto.
      * apply (head_none _ _ _ h).
    + destruct (typed_tm G t A x cl hG r f) as [hA ht]. pose proof (typed_ty G B b cl hG r f) as hB. split; [exact hB|]. pose proof (fits_good rule_name G r f) as g.
      now rewrite <- (proj2 (proj1 step_sound A B ab) r g hA hB).
  - destruct d as [G|G s D t A ds x]; intros cl hG hD r f; [exact I|]. destruct hD as [hD hA]. pose proof (typed_sub G s D ds cl hG hD r f) as a. split; [exact a|].
    pose proof (fits_good rule_name G r f) as g. pose proof (args_fits D s r g a) as fD. pose proof (args_len _ _ _ a) as [size _]. rewrite sub_value_len in size.
    rewrite <- (proj1 (proj1 (subst_value rule_name D s r size) A (hA _ fD))). exact (proj2 (typed_tm G t _ x cl hG r f)).
  - destruct d as [D w|D A w a|D t A w x|D s E w ds]; try exact I. pose proof (typed_ctx D w) as hD. pose proof (sf_ctx_scope K T P comparable D w) as cl. split; [exact hD|]. split; [exact cl|]. exact (typed_ty D A a cl hD).
  - destruct d as [|h hs x all]; [exact I|]. exact (typed_premise h x).
Qed.
Theorem typed_home G t A r : sf_ctx G -> sf_tm G t A -> fits G r -> ty_home A r /\ tm_home t r (ty_value A r).
Proof. intros w d f. exact (typed_tm G t A d (sf_ctx_scope K T P comparable G w) (typed_ctx G w) r f). Qed.
Theorem approx_sound G A t u r : sf_ctx G -> approx K T P comparable G A t u -> fits G r -> tm_value t r (ty_value A r) = tm_value u r (ty_value A r).
Proof.
  intros w a f. pose proof (fits_good rule_name G r f) as g.
  assert (start : forall v u, approx K T P comparable G A v u -> inhabited (sf_tm G v A)) by (intros v v' x; destruct x; assumption).
  induction a as [t [d]|t u v [d] one rest IH]; [reflexivity|]. rewrite <- IH. destruct (start _ _ rest) as [d'].
  apply (proj1 (proj2 step_sound) t u one); [exact g|exact (proj2 (typed_home G t A r w d f))|exact (proj2 (typed_home G u A r w d' f))].
Qed.
End Sound.

(* ** The kernel: no clauses *)
Section Kernel.
Context {K : Type} (T : table K) (rule_name : K -> option bool).
Hypothesis rule_rows : forall k b D ms A d r, rule_name k = Some b -> term_rows K T k (d_ctx D ms (d_ty A d)) = Some r -> arity r = D /\ result r = A /\ is_arrow A.
Local Abbreviation nothing := (fun _ _ : Tm K => False).
Local Abbreviation all := (fun (_ : K) (_ _ : Data K) => True).
Lemma nothing_sound : clause_sound rule_name nothing. Proof. intros t u r p []. Qed.
Theorem kernel_home G t A r : ok_ctx K T G -> ok_tm K T G t A -> fits rule_name G r -> ty_home rule_name A r /\ tm_home rule_name t r (ty_value rule_name A r).
Proof. intros w d. apply (typed_home T rule_name rule_rows nothing all nothing_sound); [now apply T_ctx|now apply T_tm]. Qed.
Theorem kernel_ty_home G A r : ok_ctx K T G -> ok_ty K T G A -> fits rule_name G r -> ty_home rule_name A r.
Proof.
  intros w d f. pose proof (T_ctx K T nothing all G w) as w'. exact (typed_ty T rule_name rule_rows nothing all nothing_sound G A (T_ty K T nothing all G A d) (sf_ctx_scope K T nothing all G w') (typed_ctx T rule_name rule_rows nothing all nothing_sound G w') r f).
Qed.
Theorem kernel_ctx_home G : ok_ctx K T G -> ctx_home rule_name G.
Proof. intros w. exact (typed_ctx T rule_name rule_rows nothing all nothing_sound G (T_ctx K T nothing all G w)). Qed.
Theorem kernel_args_home G s D r : ok_ctx K T G -> ok_ctx K T D -> ok_sub K T G s D -> fits rule_name G r -> args_home rule_name D (sub_value rule_name s r) (sub_home rule_name s r).
Proof.
  intros w wd d f. pose proof (T_ctx K T nothing all G w) as w'. apply (typed_sub T rule_name rule_rows nothing all nothing_sound G s D (T_sub K T nothing all G s D d) (sf_ctx_scope K T nothing all G w')); auto; now apply kernel_ctx_home.
Qed.
End Kernel.
