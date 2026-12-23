(* The map |·| on cells of type ≡ is invertible (spec chapter 3 §3.3; Lemma E⁺ of
   notes/invertible-cells-by-coherence.md). For c : x ≡_B y and a variable c′ : x ≡_B y,
   the map p ↦ |p| from the type c ≡ c′ to the type |c| ≡ |c′| has an inverse g on both
   sides, by terms over the variables c′, q and c′, p. So this holds after every
   substitution, for all c′, p and q at once.

   Core/ArrowProperty.v gives a term g₀(c′, q) with |g₀(c′, q)| ≡ q, over the variables
   c′ and q. Take g(c′, q) := e⁻¹ ; g₀(c′, q), with e := g₀(c, |refl|). Then |g| ≡ q still
   holds, since |e| ≡ |refl| ≡ refl, and g(c′, |p|) ≡ p follows by induction on p, since
   at p = refl it is e⁻¹ ; e. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater Core.ArrowLaws Core.SameArrow Core.ContractPair Core.ArrowProperty.
From CaTTExp Require Core.Variables.
Import ListNotations.

Section Inverse.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Hypothesis unit_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (extend (poles A) (generic A)) = true /\
  coherence_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) ||
  operation_case K T (extend (poles A) (generic A)) (generic A) (var n) (var n) = true.
Hypothesis then_shape : forall A, all_arrows A = true -> let n := len (@poles K A) in
  pasting K T (then_ctx A) = true /\
  coherence_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) || operation_case K T (then_ctx A) (generic A) (var n) (var (n + 3)) = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell). Local Notation div := (ArrowLaws.div cell).
Local Notation above := (above T). Local Notation fixes := (fixes T). Local Notation same := (same T).
Local Notation arrow_cell := (arrow_cell cell).
Local Notation by_ind := (by_ind cell T rows name_refl).

#[local] Hint Extern 2 (last_gaps _ = true) => solve_last : core.
Ltac typ := repeat first [ assumption | reflexivity | match goal with
  | |- last_gaps _ = true => solve_last
  | |- Typing.ok_tm _ _ _ (ArrowLaws.div _ ?W _ _ _ _ _) (eqv ?W _ _) => apply (div_here cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (Contract.refl_ _ ?W _) (eqv ?W _ _) => apply (refl_here cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (ArrowProperty.arrow_cell _ ?W _ _ _ _ _) (eqv (arr ?W _ _) _ _) => apply (arrow_cell_ok cell T rows name_refl)
  | |- Typing.ok_tm _ _ ?M (arrow_of _ ?W _ _ _) _ => apply (arrow_ok cell T rows name_refl); [apply (refl_any cell T rows name_refl M W)|..]
  | |- Typing.ok_ty _ _ _ (eqv _ _ _) => apply eqv_ok
  | |- Typing.ok_ty _ _ _ (arr _ _ _) => apply arr_ok
  | a : SameArrow.above _ ?G ?M, d : Typing.ok_tm _ _ ?G ?t ?A |- Typing.ok_tm _ _ ?M ?t ?A => exact (snd (fst a) t A d)
  | a : SameArrow.above _ ?G ?M, d : Typing.ok_ty _ _ ?G ?A |- Typing.ok_ty _ _ ?M ?A => exact (snd a A d)
  | a : SameArrow.above _ _ ?M |- Typing.ok_ctx _ _ ?M => exact (fst (fst a))
  end ].
Ltac push := repeat first [ progress cbn [subst_ty] | match goal with
  | |- context [subst_tm (refl_ ?W ?u) ?s] => rewrite (refl_subst cell W u s) by lists_tac
  | |- context [subst_tm (arrow_of cell ?W ?x ?y ?z) ?s] => rewrite (arrow_subst_any cell W x y z s) by lists_tac
  | dW : Typing.ok_ty _ _ ?G ?W |- context [subst_tm (div ?W ?x ?y ?z ?p ?q) ?s] => rewrite (div_subst cell T rows name_refl G W dW ltac:(solve_last) x y z p q s)
  | h : has_arrows ?W = true, dW : Typing.ok_ty _ _ ?G ?W |- context [subst_tm (arrow_cell ?W ?x ?y ?c ?d ?p) ?s] => rewrite (arrow_cell_subst cell T rows name_refl G W h dW x y c d p s)
  | f : SameArrow.fixes _ ?G ?s, d : Typing.ok_tm _ _ ?G ?t ?A |- context [subst_tm ?t ?s] => rewrite (fst f t A d)
  | f : SameArrow.fixes _ ?G ?s, d : Typing.ok_ty _ _ ?G ?A |- context [subst_ty ?A ?s] => rewrite (snd f A d)
  end ].

Lemma sub_above G M s D : above G M -> ok_sub G s D -> ok_sub M s D.
Proof. intros a d. induction d; constructor; auto. now apply a. Qed.
Lemma ids_fixed G s : ok_ctx G -> fixes G s -> compose (ids (len G)) s = ids (len G).
Proof.
  intros w f. pose proof (ctx_scope K T _ w) as inG. apply Variables.sub_ext; [now rewrite compose_len|]. rewrite compose_len, ids_len. intros i lt.
  rewrite Variables.compose_at by now rewrite ids_len.
  assert (e : sub_lookup (@ids K (len G)) i = var i) by (clear -lt; induction (len G) as [|m IH]; [lia|]; cbn [ids sub_lookup]; rewrite ids_len; destruct (Nat.eqb_spec i m); [now subst|apply IH; lia]).
  rewrite e. destruct (lookup G i) as [A|] eqn:at_.
  - now apply (fst f _ A); constructor.
  - exfalso. clear -lt at_. induction G as [|G IH A]; cbn [len lookup] in *; [lia|]. destruct (Nat.eqb_spec i (len G)); [discriminate|apply IH; [lia|exact at_]].
Qed.

(* |e⁻¹ ; r| is |e|⁻¹ ; |r| *)
Section Images.
Context (G : Ctx K) (B : Ty K) (x y : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B) (dy : ok_tm G y B).
Local Notation C := (eqv B x y). Local Notation W := (arr B x y). Local Notation ar := (arrow_of cell B x y). Local Notation im := (arrow_cell B x y).
Lemma arrow_div c c1 c' e r : ok_tm G c C -> ok_tm G c1 C -> ok_tm G c' C -> ok_tm G e (eqv C c c1) -> ok_tm G r (eqv C c c') ->
  same G (eqv W (ar c1) (ar c')) (im c1 c' (div C c c1 c' e r)) (div W (ar c) (ar c1) (ar c') (im c c1 e) (im c c' r)).
Proof.
  intros dc d1 dc' de dr. assert (dW : ok_ty G W) by typ. assert (dC : ok_ty G C) by typ. assert (dt : ok_tm G (ar c) W) by typ.
  assert (b0 : same G (eqv W (ar c) (ar c)) (im c c (div C c c c (refl_ C c) (refl_ C c))) (div W (ar c) (ar c) (ar c) (im c c (refl_ C c)) (im c c (refl_ C c)))).
  { assert (r0 := t_refl cell T rows name_refl G C wG dC ltac:(solve_last) c dc). apply (t_same cell T rows name_refl G W wG dW ltac:(solve_last) (ar c)); [exact dt|..].
    - eapply t_arrow; eauto. apply t_div; auto.
    - apply t_div; auto; eapply t_arrow; eauto. }
  destruct b0 as [b0 e0].
  destruct (by_ind G C c (fun c' r => eqv (eqv W (ar c) (ar c')) (im c c' (div C c c c' (refl_ C c) r)) (div W (ar c) (ar c) (ar c') (im c c (refl_ C c)) (im c c' r))) b0 c' r) as [b1 e1]; auto; [intros; typ|intros; now push|].
  apply (by_ind G C c (fun c1 e => eqv (eqv W (ar c1) (ar c')) (im c1 c' (div C c c1 c' e r)) (div W (ar c) (ar c1) (ar c') (im c c1 e) (im c c' r))) b1 c1 e); auto; [intros; typ|intros; now push].
Qed.
End Images.

Section At.
Context (G : Ctx K) (B : Ty K) (x y c : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B) (dy : ok_tm G y B) (dc : ok_tm G c (eqv B x y)).
Local Notation C := (eqv B x y). Local Notation W := (arr B x y). Local Notation ar := (arrow_of cell B x y). Local Notation im := (arrow_cell B x y). Local Notation n := (len G).
(* over c′ : x ≡ y: the type c ≡ c′ and the type |c| ≡ |c′| *)
Definition cells_at : Ty K := eqv C c (var n).
Definition images_at : Ty K := eqv W (ar c) (ar (var n)).
Definition cells : Ctx K := extend (extend G C) cells_at.
Definition images : Ctx K := extend (extend G C) images_at.
Definition put c' q : Sub K := sub_extend (sub_extend (ids n) c') q.
Lemma sides : above G cells * above G images * ok_tm cells (var n) C * ok_tm images (var n) C * ok_tm cells (var (S n)) cells_at * ok_tm images (var (S n)) images_at.
Proof.
  assert (dC : ok_ty G C) by typ. assert (a1 : above G (extend G C)) by (apply above_more; [now apply above_here|exact dC]).
  assert (v0 : ok_tm (extend G C) (var n) C) by apply last_ok. assert (t1 : ok_ty (extend G C) cells_at) by (unfold cells_at; typ). assert (t2 : ok_ty (extend G C) images_at) by (unfold images_at; typ).
  assert (w1 := fst (fst a1)). repeat split; try (apply (above_more T G (extend G C)); assumption); try (apply wk_tm; assumption); apply (last_ok T (extend G C)).
Qed.
Lemma put_ok M c' q : above G M -> ok_tm M c' C -> ok_tm M q (eqv W (ar c) (ar c')) -> ok_sub M (put c' q) images.
Proof.
  intros a d1 d2. assert (f : fixes G (sub_extend (ids n) c')) by (apply fixes_more; [apply fixes_ids|rewrite ids_len; lia]). assert (dC : ok_ty G C) by typ.
  unfold put, images. constructor; [constructor; [apply (sub_above G M); [exact a|now apply ids_into]|]|].
  - now rewrite (snd (fixes_ids T G) C dC).
  - unfold images_at. push. replace (subst_tm (var n) (sub_extend (ids n) c')) with c'; [exact d2|]. cbn [subst_tm]. symmetry. apply sub_last. apply ids_len.
Qed.
Lemma put_typed M c' q t F : above G M -> ok_tm M c' C -> ok_tm M q (eqv W (ar c) (ar c')) -> ok_tm images t F -> ok_tm M (subst_tm t (put c' q)) (subst_ty F (put c' q)).
Proof. intros a d1 d2 d. apply (tm_subst K T images); auto; [now apply put_ok|]. apply (ctx_scope K T). exact (fst (fst (snd (fst (fst (fst (fst sides))))))). Qed.
Lemma put_fixes c' q : fixes G (put c' q).
Proof. unfold put. repeat apply fixes_more; [apply fixes_ids|..]; cbn [sub_len]; rewrite ids_len; lia. Qed.
Lemma put_var0 c' q : subst_tm (var n) (put c' q) = c'.
Proof. unfold put. cbn [subst_tm sub_lookup sub_len]. rewrite ids_len, Nat.eqb_refl. now destruct (Nat.eqb_spec n (S n)); [lia|]. Qed.
Lemma put_var1 c' q : subst_tm (var (S n)) (put c' q) = q.
Proof. unfold put. cbn [subst_tm]. apply sub_last. cbn [sub_len]. now rewrite ids_len. Qed.
Lemma put_natural t F c' q s : ok_tm images t F -> fixes G s -> subst_tm (subst_tm t (put c' q)) s = subst_tm t (put (subst_tm c' s) (subst_tm q s)).
Proof.
  intros d f. pose proof (tm_scope K T _ _ _ d) as inside. rewrite (proj1 (proj2 assoc)) by (unfold put; cbn [sub_len]; rewrite ids_len; exact inside).
  unfold put. cbn [compose]. now rewrite ids_fixed.
Qed.

Theorem arrow_cell_inverse : { g & { k & { h & ok_tm images g cells_at *
  ok_tm images k (eqv images_at (im c (var n) g) (var (S n))) *
  ok_tm cells h (eqv cells_at (subst_tm g (put (var n) (im c (var n) (var (S n))))) (var (S n))) }%type } }.
Proof.
  assert (dW : ok_ty G W) by typ. assert (dC : ok_ty G C) by typ. assert (dt : ok_tm G (ar c) W) by typ. assert (here := above_here T G wG).
  destruct sides as [[[[[aN aM] n0] m0] n1] m1]. unfold cells_at, images_at in n1, m1. set (N := cells) in *. set (M := images) in *.
  assert (wM := fst (fst aM)). assert (wN := fst (fst aN)). assert (cM : ok_tm M c C) by typ. assert (cN : ok_tm N c C) by typ. assert (tM : ok_ty M W) by typ. assert (CM : ok_ty M C) by typ. assert (CN : ok_ty N C) by typ.
  assert (bM : ok_ty M B) by typ. assert (xM : ok_tm M x B) by typ. assert (yM : ok_tm M y B) by typ.
  destruct (arrow_cell_onto cell T rows name_refl unit_shape then_shape M B x wM hB bM xM y c (var n) (var (S n)) yM cM m0 m1) as [g0 [k0 [dg0 dk0]]].
  (* g₀ and its comparison at any c′ and q *)
  assert (tg : forall M' c' q, above G M' -> ok_tm M' c' C -> ok_tm M' q (eqv W (ar c) (ar c')) -> ok_tm M' (subst_tm g0 (put c' q)) (eqv C c c')).
  { intros M' c' q a d1 d2. pose proof (put_typed M' c' q g0 _ a d1 d2 dg0) as d. cbn [subst_ty] in d. assert (f := put_fixes c' q). rewrite put_var0, (fst f _ _ dc), (snd f _ dB), (fst f _ _ dx), (fst f _ _ dy) in d. exact d. }
  assert (tk : forall M' c' q, above G M' -> ok_tm M' c' C -> ok_tm M' q (eqv W (ar c) (ar c')) -> same M' (eqv W (ar c) (ar c')) (im c c' (subst_tm g0 (put c' q))) q).
  { intros M' c' q a d1 d2. pose proof (put_typed M' c' q k0 _ a d1 d2 dk0) as d. assert (f := put_fixes c' q). revert d. push. rewrite put_var0, put_var1. intros d. eexists. exact d. }
  set (rho := im c c (refl_ C c)). assert (dr : ok_tm G rho (eqv W (ar c) (ar c))) by (unfold rho; typ).
  set (e := subst_tm g0 (put c rho)). assert (de : ok_tm G e (eqv C c c)) by (unfold e; now apply tg).
  set (g := fun c' q => div C c c c' e (subst_tm g0 (put c' q))).
  assert (gn : forall s c' q, fixes G s -> subst_tm (g c' q) s = g (subst_tm c' s) (subst_tm q s)).
  { intros s c' q f. unfold g. push. now rewrite (put_natural g0 _ c' q s dg0 f). }
  assert (m1' : ok_tm M (subst_tm g0 (put (var n) (var (S n)))) (eqv C c (var n))) by (apply tg; auto).
  exists (g (var n) (var (S n))).
  assert (part : same M images_at (im c (var n) (g (var n) (var (S n)))) (var (S n))).
  { unfold images_at, g. set (r := subst_tm g0 (put (var n) (var (S n)))) in *. assert (eM : ok_tm M e (eqv C c c)) by typ. assert (tcM : ok_tm M (ar c) W) by typ. assert (tvM : ok_tm M (ar (var n)) W) by typ.
    assert (s1 := arrow_div M B x y wM hB bM xM yM c c (var n) e r cM cM m0 eM m1').
    assert (s2 : same M (eqv W (ar c) (ar c)) (im c c e) (refl_ W (ar c))).
    { apply (s_trans cell T rows name_refl M W wM ltac:(solve_last) (ar c) (ar c) _ rho); try typ; [apply tk; auto; typ|].
      apply (arrow_cell_refl cell T rows name_refl M B hB bM); auto. }
    assert (s3 := tk M (var n) (var (S n)) aM m0 m1). fold r in s3.
    apply (s_trans cell T rows name_refl M W wM ltac:(solve_last) (ar c) (ar (var n)) _ (div W (ar c) (ar c) (ar (var n)) (im c c e) (im c (var n) r))); typ.
    apply (s_trans cell T rows name_refl M W wM ltac:(solve_last) (ar c) (ar (var n)) _ (div W (ar c) (ar c) (ar (var n)) (refl_ W (ar c)) (var (S n)))); typ.
    - apply (cong_div cell T rows name_refl M W wM tM ltac:(solve_last)); typ.
    - apply (div_comp cell T rows name_refl M W tM ltac:(solve_last) (ar c) (ar (var n))); typ. }
  destruct part as [k dk].
  assert (eN : ok_tm N e (eqv C c c)) by typ.
  destruct (diagonal cell T rows name_refl N C wN CN ltac:(solve_last) c c e cN cN eN) as [d0 dd0].
  assert (eCN : ok_ty N (eqv C c c)) by typ.
  destruct (SameArrow.sym cell T rows name_refl N (eqv C c c) wN eCN ltac:(solve_last) (refl_ C c) (div C c c c e e) ltac:(typ) ltac:(typ) (existT _ d0 dd0)) as [d1 dd1].
  destruct (by_ind N C c (fun c' p => eqv (eqv C c c') (g c' (im c c' p)) p) d1 (var n) (var (S n))) as [h dh]; auto.
  { intros M' c' p a d2 d3. assert (a' : above G M') by exact (above_trans T G N M' aN a). unfold g. typ. apply tg; typ. }
  { intros s c' p f. assert (f' : fixes G s) by (split; intros; [apply (fst f _ A); now apply aN|apply (snd f); now apply aN]). push. rewrite gn by exact f'. now push. }
  exists k, h. split; [split; [unfold cells_at, g; typ|exact dk]|]. unfold cells_at. rewrite gn by apply put_fixes. rewrite put_var0, put_var1. exact dh.
Qed.
End At.
End Inverse.
Print Assumptions arrow_cell_inverse.
