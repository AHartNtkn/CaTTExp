(* The rules for ≡ in any context, from the rows of Core/Cells.v *)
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
Context {K : Type} (cell : cell_name -> K) (T : table K).
Hypothesis rows : forall c ix, term_rows K T (cell c) ix = cell_rows cell (same_name K T) (coherence_case K T) c ix.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T).
Local Notation ok_sub := (ok_sub K T).

Lemma generic_shape A : generic (generic A) = @generic K A /\ poles (generic A) = @poles K A /\
  boundary (generic A) = @ids K (len (poles A)).
Proof.
  unfold generic, poles, boundary. induction A as [|B IH t u|B IH t u|k ix s]; cbn [sphere]; [now repeat split| | |now repeat split].
  1,2: destruct (sphere B) as [[P G] s] eqn:at_B; cbn [fst snd] in *; cbn [sphere];
    destruct (sphere G) as [[P' G'] s'] eqn:at_G; cbn [fst snd] in *; destruct IH as [-> [-> ->]]; now repeat split.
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
Lemma has_arrows_generic A : of_cells A = true -> has_arrows (generic A) = @has_arrows K A /\ of_cells (generic A) = true.
Proof. unfold generic. destruct A as [|B t u|B t u|]; intros; cbn [sphere]; try destruct (sphere B) as [[? ?] ?]; now split. Qed.
Lemma arrows_cells A : has_arrows A = true -> @of_cells K A = true.
Proof. now destruct A. Qed.
Lemma sphere_ok G A : of_cells A = true -> ok_ty G A ->
  (ok_ctx (poles A) * ok_ty (poles A) (generic A) * ok_sub G (boundary A) (poles A) * (subst_ty (generic A) (boundary A) = A))%type.
Proof.
  induction A as [|B IH t u|B IH t u|k ix s]; intros shape d; [repeat constructor|..|discriminate].
  1,2: inversion d; subst; assert (cells : of_cells B = true) by (now destruct B);
    destruct (IH cells ltac:(assumption)) as [[[wf ty] args] back]; destruct (has_arrows_generic B cells) as [same_arrows all_cells];
    unfold poles, generic, boundary in *; cbn [sphere]; destruct (sphere B) as [[P H] s]; cbn [fst snd] in *;
    destruct (poles_step P H s G B t u wf ty args back ltac:(assumption) ltac:(assumption)) as [[[[[[[a b] c] e] f] g] h] i];
    repeat split; [exact a|constructor; congruence || assumption|exact f|cbn [subst_ty subst_tm]; congruence].
Qed.

(* What a row needs at its generic arguments: that its arity and result are typed *)
Lemma by_row G k ix r s A : term_rows K T k ix = Some r -> ok_ty (arity r) (result r) -> ok_ctx (arity r) -> ok_all K T (premises r) ->
  ok_sub G s (arity r) -> subst_ty (result r) s = A -> ok_tm G (former k ix s) A.
Proof. intros found ty wf all args <-. apply (ok_former K T G k ix r s found); [|exact args]. constructor; [now constructor|exact all]. Qed.
Lemma eqv_ok G A t u : of_cells A = true -> ok_ctx G -> ok_tm G t A -> ok_tm G u A -> ok_ty G (eqv A t u).
Proof. intros cells wf a b. constructor; auto. now apply (typed_type K T G t). Qed.
Lemma arr_ok G A t u : has_arrows A = true -> ok_ctx G -> ok_tm G t A -> ok_tm G u A -> ok_ty G (arr A t u).
Proof. intros cells wf a b. constructor; auto. now apply (typed_type K T G t). Qed.
Lemma last_ok (G : Ctx K) A : ok_tm (extend G A) (var (len G)) A.
Proof. constructor. apply lookup_last. Qed.
Lemma sub_last (s : Sub K) t n : sub_len s = n -> sub_lookup (sub_extend s t) n = t.
Proof. intros <-. cbn [sub_lookup]. now rewrite Nat.eqb_refl. Qed.
Lemma sub_before (s : Sub K) t n : n < sub_len s -> sub_lookup (sub_extend s t) n = sub_lookup s n.
Proof. intros below. cbn [sub_lookup]. destruct (Nat.eqb_spec n (sub_len s)); [lia|reflexivity]. Qed.

(* Γ ⊢ a : A gives refl_a : a ≡ a. *)
Theorem refl_ok G A a : of_cells A = true -> ok_ty G A -> ok_tm G a A -> ok_tm G (refl cell A a) (eqv A a a).
Proof.
  intros cells d da. destruct (sphere_ok G A cells d) as [[[wf ty] args] back]. destruct (generic_shape A) as [e1 [e2 _]].
  pose proof (proj2 (sub_scope K T _ _ _ args)) as length.
  eapply by_row.
  - rewrite rows. cbn [cell_rows]. rewrite e1, e2. now rewrite (proj1 (eqb_refl K (same_name K T) name_refl)).
  - cbn [arity result]. apply eqv_ok; [now apply has_arrows_generic|now constructor|apply last_ok..].
  - cbn [arity]. now constructor.
  - cbn [premises]. repeat constructor; assumption.
  - cbn [arity]. constructor; [exact args|now rewrite back].
  - cbn [result subst_ty subst_tm]. rewrite (sub_last _ _ _ length).
    rewrite (proj1 unused), back; [reflexivity|]. rewrite length. exact (ty_scope K T _ _ ty).
Qed.

(* Substitutions that begin with the identity *)
Lemma ids_through n (s : Sub K) : sub_len s = n -> compose (ids n) s = s.
Proof. intros <-. apply compose_ids. Qed.
Lemma ids_past n (s : Sub K) t : n <= sub_len s -> compose (ids n) (sub_extend s t) = compose (ids n) s.
Proof. intros le. apply unused. now apply ids_in. Qed.
Lemma sub_length G s D : ok_sub G s D -> sub_len s = len D.
Proof. intros d. exact (proj2 (sub_scope K T _ _ _ d)). Qed.
Ltac ids_off := rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))).

(* A substitution into Θ, b : B, c : a ≡ b *)
Lemma motive_sub G P B a s b c : ok_ty P B -> ok_tm P a B -> ok_sub G s P -> ok_tm G b (subst_ty B s) ->
  ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) -> ok_sub G (sub_extend (sub_extend s b) c) (motive_ctx P B a).
Proof.
  intros ty da args db dc. pose proof (sub_length _ _ _ args) as length. constructor; [now constructor|].
  cbn [subst_ty subst_tm]. rewrite (sub_last _ _ _ length).
  rewrite (proj1 unused) by (rewrite length; exact (ty_scope K T _ _ ty)).
  now rewrite (proj1 (proj2 unused)) by (rewrite length; exact (tm_scope K T _ _ _ da)).
Qed.
Lemma motive_ok P B a : of_cells B = true -> ok_ctx P -> ok_ty P B -> ok_tm P a B -> ok_ctx (motive_ctx P B a).
Proof.
  intros cells wf ty da. assert (wf1 : ok_ctx (extend P B)) by now constructor.
  constructor; [exact wf1|]. apply eqv_ok; [exact cells|exact wf1|now apply wk_tm|apply last_ok].
Qed.
Lemma at_base_ok P B a A : of_cells B = true -> ok_ctx P -> ok_ty P B -> ok_tm P a B -> ok_ty (motive_ctx P B a) A ->
  ok_ty P (at_base cell P B a A).
Proof.
  intros cells wf ty da motive. eapply ty_subst; [|exact (ctx_scope K T _ (motive_ok _ _ _ cells wf ty da))|exact motive].
  apply motive_sub; [exact ty|exact da|now apply ids_into| |]; ids_off; [exact da|now apply refl_ok].
Qed.

(* Induction: d : A[a, refl] gives a term of A[b, c] for every c : a ≡ b. *)
Theorem ind_ok G P B a A s d b c :
  is_star A = false -> of_cells B = true -> ok_ctx P -> ok_ty P B -> ok_tm P a B -> ok_ty (motive_ctx P B a) A ->
  ok_sub G s P -> ok_tm G d (subst_ty (at_base cell P B a A) s) -> ok_tm G b (subst_ty B s) ->
  ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm G (ind cell P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof.
  intros proper cells wf ty da motive args dd db dc. pose proof (at_base_ok _ _ _ _ cells wf ty da motive) as base.
  pose proof (sub_length _ _ _ args) as length. set (H := at_base cell P B a A) in *.
  pose proof (ty_scope K T _ _ ty) as inB. pose proof (tm_scope K T _ _ _ da) as ina.
  assert (wf1 : ok_ctx (extend P H)) by now constructor.
  assert (wf2 : ok_ctx (extend (extend P H) B)) by (constructor; [exact wf1|now apply wk_ty]).
  assert (wf3 : ok_ctx (extend (extend (extend P H) B) (eqv B a (var (len P + 1))))).
  { constructor; [exact wf2|]. apply eqv_ok; [exact cells|exact wf2|now apply wk_tm; [|apply wk_tm]|].
    replace (len P + 1) with (len (extend P H)) by (cbn; lia). apply last_ok. }
  unfold ind. eapply by_row.
  - rewrite rows. cbn [cell_rows ind_ix]. now rewrite proper, cells.
  - cbn [arity result]. eapply ty_subst; [|exact (ctx_scope K T _ (motive_ok _ _ _ cells wf ty da))|exact motive].
    apply motive_sub; [exact ty|exact da|now apply wk_sub_any, wk_sub_any, wk_sub_any, ids_into| |]; ids_off.
    + replace (len P + 1) with (len (extend P H)) by (cbn; lia). apply wk_tm; [exact wf2|apply last_ok].
    + replace (len P + 2) with (len (extend (extend P H) B)) by (cbn; lia). apply last_ok.
  - exact wf3.
  - cbn [premises]. constructor; [now constructor|]. constructor; [now constructor|]. constructor; [|constructor].
    constructor; [now apply motive_ok|exact motive].
  - cbn [arity]. constructor; [constructor; [constructor; [exact args|exact dd]|]|]; cbn [subst_ty subst_tm].
    + now rewrite (proj1 unused) by now rewrite length.
    + rewrite (sub_last _ _ (len P + 1)) by (cbn; lia).
      rewrite !(proj1 unused), !(proj1 (proj2 unused)); cbn [sub_len]; rewrite ?length; try assumption;
        now apply (in_more (len P) (S (len P)) (Nat.le_succ_diag_r _)).
  - cbn [result]. rewrite (proj1 assoc) by (cbn [sub_len]; rewrite ids_len; exact (ty_scope K T _ _ motive)).
    cbn [compose subst_tm]. rewrite !ids_past by (cbn [sub_len]; lia). rewrite (ids_through _ _ length).
    rewrite (sub_last _ c (len P + 2)) by (cbn; lia). rewrite sub_before by (cbn; lia).
    now rewrite (sub_last _ b (len P + 1)) by (cbn; lia).
Qed.
(* Its computation cell *)
Theorem ind_comp_ok G P B a A s d :
  of_cells A = true -> is_star A = false -> of_cells B = true -> ok_ctx P -> ok_ty P B -> ok_tm P a B -> ok_ty (motive_ctx P B a) A ->
  ok_sub G s P -> ok_tm G d (subst_ty (at_base cell P B a A) s) ->
  ok_tm G (ind_comp cell P B a A s d) (eqv (subst_ty (at_base cell P B a A) s)
    (ind cell P B a A s d (subst_tm a s) (subst_tm (refl cell B a) s)) d).
Proof.
  intros cellsA proper cells wf ty da motive args dd. pose proof (at_base_ok _ _ _ _ cells wf ty da motive) as base.
  pose proof (sub_length _ _ _ args) as length.
  pose proof (ty_scope K T _ _ ty) as inB. pose proof (tm_scope K T _ _ _ da) as ina.
  pose proof (refl_ok P B a cells ty da) as dr. pose proof (tm_scope K T _ _ _ dr) as inr.
  assert (wf1 : ok_ctx (extend P (at_base cell P B a A))) by now constructor.
  unfold ind_comp. eapply by_row.
  - rewrite rows. cbn [cell_rows ind_ix]. now rewrite proper, cells, cellsA.
  - cbn [arity result]. apply eqv_ok; [unfold at_base; now rewrite of_cells_subst|exact wf1| |apply last_ok].
    replace (at_base cell P B a A) with (subst_ty A (sub_extend (sub_extend (ids (len P)) a) (refl cell B a))) at 2 by reflexivity.
    apply ind_ok; try assumption; [now apply wk_sub_any, ids_into|..]; ids_off;
      [apply last_ok|now apply wk_tm|now apply wk_tm].
  - exact wf1.
  - cbn [premises]. constructor; [now constructor|]. constructor; [now constructor|]. constructor; [|constructor].
    constructor; [now apply motive_ok|exact motive].
  - cbn [arity]. now constructor.
  - cbn [result subst_ty subst_tm ind compose]. unfold ind. cbn [subst_tm compose].
    rewrite (sub_last _ _ _ length), ids_past, (ids_through _ _ length) by lia.
    rewrite (proj1 unused) by (rewrite length; exact (ty_scope K T _ _ base)).
    rewrite !(proj1 (proj2 unused)) by (rewrite length; assumption). reflexivity.
Qed.

(* Composites and units, as coherences. The table must accept their shapes. *)
Fixpoint all_arrows (A : Ty K) : bool := match A with star => true | arr B _ _ => all_arrows B | _ => false end.
Lemma arrows_below G A : has_arrows A = true -> ok_ty G A -> all_arrows A = true.
Proof.
  induction A as [|B IH t u|B IH t u|k ix s]; intros shape d; try discriminate; [reflexivity|]. inversion d; subst. cbn. auto.
Qed.
Lemma pure_sphere A : all_arrows A = true -> pure_ctx (@poles K A) = true /\ pure_ty (@generic K A) = true.
Proof.
  unfold poles, generic. induction A as [|B IH t u|B IH t u|k ix s]; cbn; try discriminate; [now split|]. intros below.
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
Local Notation P := (poles A). Local Notation H := (generic A). Local Notation n := (len (@poles K A)).
Lemma parts_ok : (ok_ctx P * ok_ty P H * ok_sub G (boundary A) P * (subst_ty H (boundary A) = A) * (has_arrows H = true))%type.
Proof.
  destruct (sphere_ok G A (arrows_cells A shape) dA) as [[[a b] c] d]. repeat split; auto.
  destruct (has_arrows_generic A (arrows_cells A shape)) as [-> _]. exact shape.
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

(* |c| : a → b for c : a ≡ b *)
Lemma bar_ok G A a b c : ok_ctx G -> has_arrows A = true -> ok_ty G A -> ok_tm G a A -> ok_tm G b A -> ok_tm G c (eqv A a b) ->
  ok_tm G (bar cell A a b c) (arr A a b).
Proof.
  intros wfG shape dA da db dc. destruct (parts_ok G A shape dA) as [[[[wf ty] args] back] shapeH].
  pose proof (bl G A shape dA) as L. pose proof (H_sub G A shape dA) as off.
  assert (w1 : ok_ctx (extend (poles A) (generic A))) by now constructor.
  assert (base : ok_tm (extend (poles A) (generic A)) (var (len (poles A))) (generic A)) by by_lookup.
  assert (motive : ok_ty (motive_ctx (extend (poles A) (generic A)) (generic A) (var (len (poles A))))
    (arr (generic A) (var (len (poles A))) (var (S (len (poles A)))))).
  { assert (w := motive_ok _ _ _ (arrows_cells _ shapeH) w1 (wk_ty T _ _ _ wf ty) base). unfold motive_ctx in *.
    constructor; [exact shapeH|repeat apply wk_ty; auto; now inversion w|by_lookup|by_lookup]. }
  assert (from : ok_sub G (sub_extend (boundary A) a) (extend (poles A) (generic A))) by (constructor; [exact args|now rewrite back]).
  assert (full : arr A a b = subst_ty (arr (generic A) (var (len (poles A))) (var (S (len (poles A)))))
    (sub_extend (sub_extend (sub_extend (boundary A) a) b) c)).
  { cbn [subst_ty]. rewrite !off by (cbn [sub_len]; lia). rewrite back. now subs L. }
  rewrite full. unfold bar. apply ind_ok; try assumption; try reflexivity.
  - now apply arrows_cells.
  - now apply wk_ty.
  - replace (subst_ty _ _) with (arr A a a); [now apply unit_ok|]. unfold at_base. cbn [subst_ty len].
    rewrite !off by (cbn [sub_len ids]; rewrite ?ids_len; lia). cbn [ids]. rewrite off by (rewrite ids_len; lia). ids_off. rewrite off, back by lia.
    cbn [subst_tm sub_lookup sub_len]. rewrite !ids_len. decide_eqs. cbn [subst_tm sub_lookup]. rewrite L. now decide_eqs.
  - now rewrite off, back by lia.
  - rewrite off, back by lia. now subs L.
Qed.

(* Composites, units and |c| at the generic type, under a substitution that extends A's boundary *)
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
Lemma bar_subst A a b c s : over A s -> subst_tm (bar cell (generic A) a b c) s = bar cell A (subst_tm a s) (subst_tm b s) (subst_tm c s).
Proof.
  intros o. unfold bar, ind. cbn [subst_tm compose]. rewrite (unit_subst _ _ _ o). destruct (generic_shape A) as [-> [-> ->]]. now rewrite o.
Qed.

(* The context of inverse data *)
Section Inverse.
Context (G : Ctx K) (A : Ty K) (wfG : ok_ctx G) (shape : has_arrows A = true) (dA : ok_ty G A).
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
      by (apply eqv_ok; [reflexivity|exact w5|apply then_ok; try assumption; by_lookup|apply unit_ok; try assumption; by_lookup]) end.
  assert (w6 := ok_extend K T _ _ w5 a5). assert (t6 := wk_next T _ _ _ w5 a5 t5).
  match goal with |- context [extend ?E (eqv (arr H (var n) (var n)) ?X ?Y)] =>
    assert (a6 : ok_ty E (eqv (arr H (var n) (var n)) X Y))
      by (apply eqv_ok; [reflexivity|exact w6|apply then_ok; try assumption; by_lookup|apply unit_ok; try assumption; by_lookup]) end.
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
(* (path) with inverse data, and its comparison cell |path(t)| ≡ t *)
Theorem path_ok : ok_tm G (path cell A a b t s s' l r) (eqv A a b).
Proof.
  destruct data_ctx_ok as [[[[[w tH] _] ta] tb] _]. destruct data_sub_ok as [[[ds0 o] back] L].
  destruct (parts_ok G A shape dA) as [[[[wf ty] _] _] shapeH]. destruct (generic_shape A) as [e1 [e2 _]].
  unfold path. eapply by_row.
  - rewrite rows. cbn [cell_rows]. rewrite e1, e2, (proj1 (eqb_refl K (same_name K T) name_refl)), shapeH. reflexivity.
  - cbn [arity result]. apply eqv_ok; [now apply arrows_cells|assumption..].
  - exact w.
  - cbn [premises]. repeat constructor; assumption.
  - exact ds0.
  - cbn [result subst_ty subst_tm]. rewrite back. pose proof (bl G A shape dA) as L0. unfold data_sub. now subs L0.
Qed.
End Inverse.
Theorem path_co_ok G A a b t s s' l r : ok_ctx G -> has_arrows A = true -> ok_ty G A ->
  ok_tm G a A -> ok_tm G b A -> ok_tm G t (arr A a b) -> ok_tm G s (arr A b a) -> ok_tm G s' (arr A b a) ->
  ok_tm G l (eqv (arr A b b) (then_ A b a b s t) (unit_ A b)) -> ok_tm G r (eqv (arr A a a) (then_ A a b a t s') (unit_ A a)) ->
  ok_tm G (path_co cell A a b t s s' l r) (eqv (arr A a b) (bar cell A a b (path cell A a b t s s' l r)) t).
Proof.
  intros wfG shape dA da db dt ds ds' dl dr.
  destruct (data_ctx_ok G A shape dA) as [[[[[w tH] ln] ta] tb] tt]. destruct (data_sub_ok G A shape dA a b t s s' l r da db dt ds ds' dl dr) as [[[ds0 o] back] L].
  destruct (parts_ok G A shape dA) as [[[[wf ty] _] _] shapeH]. destruct (generic_shape A) as [e1 [e2 _]].
  pose proof (bl G A shape dA) as L0. unfold path_co. eapply by_row.
  - rewrite rows. cbn [cell_rows]. rewrite e1, e2, (proj1 (eqb_refl K (same_name K T) name_refl)), shapeH. reflexivity.
  - cbn [arity result]. apply eqv_ok; [reflexivity|exact w| |exact tt].
    apply bar_ok; try assumption. eapply by_row.
    + rewrite rows. cbn [cell_rows]. rewrite e1, e2, (proj1 (eqb_refl K (same_name K T) name_refl)), shapeH. reflexivity.
    + cbn [arity result]. apply eqv_ok; [now apply arrows_cells|assumption..].
    + exact w.
    + cbn [premises]. repeat constructor; assumption.
    + cbn [arity]. rewrite <- ln. now apply ids_into.
    + cbn [result]. apply subst_ids.
  - exact w.
  - cbn [premises]. repeat constructor; assumption.
  - exact ds0.
  - cbn [result subst_ty]. rewrite back, (bar_subst _ _ _ _ _ o). cbn [subst_tm]. rewrite (ids_through _ _ L).
    unfold path, data_sub. now subs L0.
Qed.

(* (path) at a coherence in the coherence case, and its comparison cell *)
Section Coherence.
Context (D : Ctx K) (B : Ty K) (u v : Tm K) (ps : pasting K T D = true) (pc : pure_ctx D = true) (pt : pure_ty (arr B u v) = true)
  (case : coherence_case K T D B u v = true) (wD : ok_ctx D) (dB : ok_ty D (arr B u v)).
Lemma coh_here : ok_tm D (coh D (arr B u v) (ids (len D))) (arr B u v).
Proof.
  rewrite <- (proj1 (subst_ids (len D)) (arr B u v)) at 2. apply ok_coh; try assumption; [now rewrite case|now apply ids_into].
Qed.
Theorem coh_path_ok G s : ok_sub G s D -> ok_tm G (coh_path cell D (arr B u v) s) (subst_ty (eqv B u v) s).
Proof.
  intros args. inversion dB; subst. pose proof coh_here. unfold coh_path. eapply by_row.
  - rewrite rows. cbn [cell_rows]. now rewrite case.
  - cbn [arity result]. apply eqv_ok; [now apply arrows_cells|assumption..].
  - exact wD.
  - cbn [premises]. repeat constructor; assumption.
  - exact args.
  - reflexivity.
Qed.
Theorem coh_path_co_ok G s : ok_sub G s D ->
  ok_tm G (coh_path_co cell D (arr B u v) s) (subst_ty (eqv (arr B u v) (bar cell B u v (coh_path cell D (arr B u v) (ids (len D))))
    (coh D (arr B u v) (ids (len D)))) s).
Proof.
  intros args. inversion dB; subst. pose proof coh_here. unfold coh_path_co. eapply by_row.
  - rewrite rows. cbn [cell_rows]. now rewrite case.
  - cbn [arity result]. apply eqv_ok; [reflexivity|exact wD| |assumption]. apply bar_ok; try assumption.
    rewrite <- (proj1 (subst_ids (len D)) (eqv B u v)). apply coh_path_ok. now apply ids_into.
  - exact wD.
  - cbn [premises]. repeat constructor; assumption.
  - exact args.
  - reflexivity.
Qed.
End Coherence.
End Typed.
