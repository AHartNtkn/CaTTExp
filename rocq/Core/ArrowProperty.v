(* Lemma E⁺ (spec chapter 3 §3.3; notes/invertible-cells-by-coherence.md): for c, c′ : a ≡_B b and q : |c| ≡ |c′| there is
   p : c ≡ c′ whose image under |·| is q, up to a cell. So two elements (c, h : |c| ≡ t)
   and (c′, h′) of Inv(t) are joined, by p and a cell over p. That |·| from
   c ≡ c′ to |c| ≡ |c′| has an inverse on both sides, so that the joins are joined too, is in
   Core/ArrowInverse.v. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater Core.ArrowLaws Core.SameArrow Core.ContractPair.
Import ListNotations.

(* The image of p : c ≡ c′ under |·|, by induction on p. It commutes with every substitution. *)
Section Image.
Context {K : Type} (cell : coh_name -> K).
Local Notation refl_ := (refl_ cell).
Definition image_ctx (W : Ty K) : Ctx K := let G := generic W in let n := len (poles W) in extend (extend (extend (poles W) G) G) (eqv G (var n) (var (S n))).
Definition image_ty (W : Ty K) : Ty K := let G := generic W in let n := len (poles W) in
  eqv (arr G (var n) (var (S n))) (arrow_of cell G (var n) (var (S n)) (var (n + 2))) (arrow_of cell G (var n) (var (S n)) (var (n + 3))).
Definition arrow_cell (W : Ty K) (x y c c' p : Tm K) : Tm K := let G := generic W in let n := len (poles W) in
  J cell (image_ctx W) (eqv G (var n) (var (S n))) (var (n + 2)) (image_ty W) (sub_extend (sub_extend (sub_extend (boundary W) x) y) c) (refl_ (arr W x y) (arrow_of cell W x y c)) c' p.
Context (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Context (G : Ctx K) (W : Ty K) (hW : has_arrows W = true) (dW : ok_ty G W).
Let lW : last_gaps W = true := all_last W (arrows_below T G W hW dW).
Let lH : last_gaps (generic W) = true := eq_trans (last_generic W) lW.
Local Notation H := (generic W). Local Notation n := (len (poles W)). Local Notation F := (image_ctx W). Local Notation Q := (eqv H (var n) (var (S n))).
Lemma image_facts : ok_ctx F * ok_ty F Q * ok_tm F (var (n + 2)) Q * ok_ty (motive_ctx F Q (var (n + 2))) (image_ty W) * (has_arrows H = true).
Proof.
  destruct (fork_ok T G W dW lW) as [[[[w t] vx] vz] vp]. change (extend (extend (extend (poles W) H) H) (eqv H (var n) (var (S n)))) with F in *.
  pose proof (has_arrows_generic W) as hH. assert (hH' : has_arrows H = true) by congruence.
  assert (dQ : ok_ty F Q) by (constructor; auto). pose proof (motive_ok T F Q (var (n + 2)) w dQ vp) as wM. unfold motive_ctx in *. inversion wM as [|? ? w1 t1]; subst.
  assert (up : forall t0 A0, ok_tm F t0 A0 -> ok_tm (extend (extend F Q) (eqv Q (var (n + 2)) (var (len F)))) t0 A0) by (intros; apply wk_tm; auto; apply wk_tm; auto).
  assert (y : ok_tm (extend (extend F Q) (eqv Q (var (n + 2)) (var (len F)))) (var (n + 3)) Q) by (apply wk_tm; [exact w1|]; replace (n + 3) with (len F) by (cbn; lia); apply last_ok).
  assert (tH : ok_ty (extend (extend F Q) (eqv Q (var (n + 2)) (var (len F)))) H) by (apply wk_ty; auto; apply wk_ty; auto).
  repeat split; auto. unfold image_ty. pose proof (refl_any cell T rows name_refl _ H t (eq_trans (last_generic W) lW)) as good.
  apply eqv_ok; [exact wM|apply (arrow_ok cell T rows name_refl); auto..].
Qed.
Theorem arrow_cell_ok x y c c' p : ok_ctx G -> ok_tm G x W -> ok_tm G y W -> ok_tm G c (eqv W x y) -> ok_tm G c' (eqv W x y) -> ok_tm G p (eqv (eqv W x y) c c') ->
  ok_tm G (arrow_cell W x y c c' p) (eqv (arr W x y) (arrow_of cell W x y c) (arrow_of cell W x y c')).
Proof.
  intros wG dx dy dc dc' dp. destruct image_facts as [[[[w dQ] vp] dM] hH]. destruct (gens T G W dW lW) as [_ back]. pose proof (L T G W dW lW) as l. pose proof (fork_sub T G W dW lW x y c dx dy dc) as args.
  change (extend (extend (extend (poles W) H) H) (eqv H (var n) (var (S n)))) with F in args.
  assert (eQ : subst_ty Q (sub_extend (sub_extend (sub_extend (boundary W) x) y) c) = eqv W x y).
  { cbn [subst_ty]. rewrite !(off T G W dW lW) by (cbn [sub_len]; lia). rewrite back. now subs l. }
  assert (e : forall c1 p1, subst_ty (image_ty W) (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary W) x) y) c) c1) p1) = eqv (arr W x y) (arrow_of cell W x y c) (arrow_of cell W x y c1)).
  { intros. unfold image_ty. cbn [subst_ty]. rewrite !arrow_subst_any by lists_tac. rewrite !(off T G W dW lW) by (cbn [sub_len]; lia). rewrite back. now subs l. }
  rewrite <- (e c' p). unfold arrow_cell. apply (J_ok cell T rows name_refl F Q (var (n + 2)) (image_ty W) w dQ vp eq_refl dM lH lH); [exact args| |now rewrite eQ|].
  - assert (e2 : subst_ty (at_refl cell F Q (var (n + 2)) (image_ty W)) (sub_extend (sub_extend (sub_extend (boundary W) x) y) c) = eqv (arr W x y) (arrow_of cell W x y c) (arrow_of cell W x y c)).
    { unfold at_refl. rewrite (proj1 assoc) by (cbn [sub_len]; rewrite ids_len; exact (ty_scope K T _ _ dM)). cbn [compose]. rewrite ids_through by (cbn [sub_len]; rewrite l; cbn; lia). rewrite e. now subs l. }
    rewrite e2. apply (refl_ok cell T rows name_refl); auto; [apply arr_ok; auto|]. apply (arrow_ok cell T rows name_refl); auto. exact (refl_any cell T rows name_refl G W dW lW).
  - rewrite eQ. now subs l.
Qed.
Lemma arrow_cell_subst x y c c' p s : subst_tm (arrow_cell W x y c c' p) s = arrow_cell (subst_ty W s) (subst_tm x s) (subst_tm y s) (subst_tm c s) (subst_tm c' s) (subst_tm p s).
Proof.
  destruct image_facts as [[[[w dQ] vp] dM] hH]. pose proof (arrow_subst_any cell W x y c s ltac:(lists_tac)) as ea. pose proof (refl_subst cell (arr W x y) (arrow_of cell W x y c) s ltac:(lists_tac)) as er. cbn [subst_ty] in er. rewrite ea in er.
  assert (e1 : image_ctx (subst_ty W s) = F) by (unfold image_ctx; now rewrite generic_subst, poles_subst by lists_tac). assert (e2 : image_ty (subst_ty W s) = image_ty W) by (unfold image_ty; now rewrite generic_subst, poles_subst by lists_tac).
  unfold arrow_cell. rewrite e1, e2. rewrite generic_subst, poles_subst, boundary_subst by lists_tac. unfold J, ind, via.
  rewrite (contracted cell T F Q (var (n + 2)) (image_ty W) w dQ vp dM (refl_typed_at cell T F Q (var (n + 2)) (refl_any cell T rows name_refl F Q dQ lH) (last_low _ lH) dQ vp)). cbn [subst_tm compose]. now rewrite er.
Qed.
(* |·| takes refl to refl *)
Theorem arrow_cell_refl x y c : ok_ctx G -> ok_tm G x W -> ok_tm G y W -> ok_tm G c (eqv W x y) ->
  { t & ok_tm G t (eqv (eqv (arr W x y) (arrow_of cell W x y c) (arrow_of cell W x y c)) (arrow_cell W x y c c (refl_ (eqv W x y) c)) (refl_ (arr W x y) (arrow_of cell W x y c))) }.
Proof.
  intros wG dx dy dc. destruct image_facts as [[[[w dQ] vp] dM] hH]. destruct (gens T G W dW lW) as [_ back]. pose proof (L T G W dW lW) as l. pose proof (fork_sub T G W dW lW x y c dx dy dc) as args.
  change (extend (extend (extend (poles W) H) H) (eqv H (var n) (var (S n)))) with F in args. set (s := sub_extend (sub_extend (sub_extend (boundary W) x) y) c) in *.
  assert (eQ : subst_ty Q s = eqv W x y) by (unfold s; cbn [subst_ty]; rewrite !(off T G W dW lW) by (cbn [sub_len]; lia); rewrite back; now subs l).
  assert (ev : subst_tm (var (n + 2)) s = c) by (unfold s; now subs l).
  assert (e2 : subst_ty (at_refl cell F Q (var (n + 2)) (image_ty W)) s = eqv (arr W x y) (arrow_of cell W x y c) (arrow_of cell W x y c)).
  { unfold at_refl. rewrite (proj1 assoc) by (cbn [sub_len]; rewrite ids_len; exact (ty_scope K T _ _ dM)). cbn [compose]. rewrite ids_through by (unfold s; cbn [sub_len]; rewrite l; cbn; lia). rewrite ev.
    unfold s, image_ty. cbn [subst_ty]. rewrite !arrow_subst_any by lists_tac. rewrite !(off T G W dW lW) by (cbn [sub_len]; lia). rewrite back. now subs l. }
  eexists. pose proof (J_comp_ok cell T rows name_refl F Q (var (n + 2)) (image_ty W) w dQ vp eq_refl dM lH lH G s (refl_ (arr W x y) (arrow_of cell W x y c)) args) as k.
  rewrite e2, refl_subst, eQ, ev in k by lists_tac. apply k. apply (refl_ok cell T rows name_refl); auto; [apply arr_ok; auto|]. apply (arrow_ok cell T rows name_refl); auto. exact (refl_any cell T rows name_refl G W dW lW).
Qed.
End Image.

Section Every.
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
Local Notation refl_ := (refl_ cell).
Local Notation div := (div cell).
Local Notation idc := (idc cell).
Local Notation eqv_at := (eqv_at cell).
Local Notation above := (above T). Local Notation fixes := (fixes T).
Local Notation arrow_cell := (arrow_cell cell).
Local Notation by_ind := (by_ind cell T rows name_refl).
Local Notation sym := (sym cell T rows name_refl). Local Notation trans := (trans cell T rows name_refl).
Definition inv (W : Ty K) (x y p : Tm K) : Tm K := div W x y x p (refl_ W x).
Definition jn (W : Ty K) (x y z p q : Tm K) : Tm K := div W y x z (inv W x y p) q.
(* The cell |eqv(t; D)| ≡ t *)
Definition arrow_at W a b t s s' l r : Tm K := eqv_arrow cell W (data_sub W a b t s s' l r).
Lemma arrow_at_subst W a b t s s' l r q : lists_at false W = true -> subst_tm (arrow_at W a b t s s' l r) q =
  arrow_at (subst_ty W q) (subst_tm a q) (subst_tm b q) (subst_tm t q) (subst_tm s q) (subst_tm s' q) (subst_tm l q) (subst_tm r q).
Proof. intros h. unfold arrow_at, eqv_arrow, cell_ix, data_sub. rewrite generic_subst, boundary_subst by exact h. reflexivity. Qed.

#[local] Hint Extern 2 (last_gaps _ = true) => solve_last : core.
Ltac typ := unfold jn, inv in *; repeat first [ assumption | reflexivity | match goal with
  | |- last_gaps _ = true => solve_last
  | |- Typing.ok_tm _ _ _ (ArrowLaws.div _ ?W _ _ _ _ _) (eqv ?W _ _) => apply (div_here cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (Contract.refl_ _ ?W _) (eqv ?W _ _) => apply (refl_here cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (ArrowProperty.arrow_cell _ ?W _ _ _ _ _) (eqv (arr ?W _ _) _ _) => apply (arrow_cell_ok cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (ArrowLaws.idc _ _ _) _ => apply (idc_ok cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (unit_ _ _) _ => apply (unit_ok T unit_shape)
  | |- Typing.ok_tm _ _ _ (then_ _ _ ?y _ _ _) _ => apply (then_ok T then_shape)
  | |- Typing.ok_tm _ _ _ (right_cell _ _ _ _ _) _ => apply (right_cell_ok cell T rows name_refl then_shape)
  | |- Typing.ok_tm _ _ _ (left_cell _ _ _ _ _) _ => apply (left_cell_ok cell T rows name_refl then_shape)
  | |- Typing.ok_tm _ _ ?M (arrow_of _ ?W _ _ _) _ => apply (arrow_ok cell T rows name_refl); [apply (refl_any cell T rows name_refl M W)|..]
  | |- Typing.ok_tm _ _ _ (ArrowLaws.eqv_at _ _ _ _ _ _ _ _ _) _ => apply (eqv_of_ok cell T rows name_refl unit_shape then_shape)
  | |- Typing.ok_tm _ _ ?M (arrow_at ?W _ _ _ _ _ _ _) _ => apply (eqv_arrow_ok cell T rows name_refl unit_shape then_shape); [..|apply (refl_any cell T rows name_refl M W)]
  | |- Typing.ok_ty _ _ _ (eqv _ _ _) => apply eqv_ok
  | |- Typing.ok_ty _ _ _ (arr _ _ _) => apply arr_ok
  | a : SameArrow.above _ ?G ?M, d : Typing.ok_tm _ _ ?G ?t ?A |- Typing.ok_tm _ _ ?M ?t ?A => exact (snd (fst a) t A d)
  | a : SameArrow.above _ ?G ?M, d : Typing.ok_ty _ _ ?G ?A |- Typing.ok_ty _ _ ?M ?A => exact (snd a A d)
  | a : SameArrow.above _ _ ?M |- Typing.ok_ctx _ _ ?M => exact (fst (fst a))
  end ].
(* [push] moves a substitution inside, and drops it from what it leaves alone *)
Ltac push := unfold jn, inv in *; repeat first [ progress cbn [subst_ty] | match goal with
  | |- context [subst_tm (refl_ ?W ?u) ?s] => rewrite (refl_subst cell W u s) by lists_tac
  | |- context [subst_tm (idc ?W ?u) ?s] => rewrite (idc_subst cell W u s) by lists_tac
  | |- context [subst_tm (unit_ ?W ?u) ?s] => rewrite (unit_subst_any W u s) by lists_tac
  | |- context [subst_tm (then_ ?W ?x ?y ?z ?p ?q) ?s] => rewrite (then_subst_any W x y z p q s) by lists_tac
  | |- context [subst_tm (arrow_of cell ?W ?x ?y ?z) ?s] => rewrite (arrow_subst_any cell W x y z s) by lists_tac
  | |- context [subst_tm (right_cell cell ?W ?x ?y ?z) ?s] => rewrite (right_cell_subst cell W x y z s) by lists_tac
  | |- context [subst_tm (left_cell cell ?W ?x ?y ?z) ?s] => rewrite (left_cell_subst cell W x y z s) by lists_tac
  | |- context [subst_tm (eqv_at ?W ?a ?b ?t ?s ?s' ?l ?r) ?q] => rewrite (eqv_at_subst cell W a b t s s' l r q) by lists_tac
  | |- context [subst_tm (arrow_at ?W ?a ?b ?t ?s ?s' ?l ?r) ?q] => rewrite (arrow_at_subst W a b t s s' l r q) by lists_tac
  | dW : Typing.ok_ty _ _ ?G ?W |- context [subst_tm (div ?W ?x ?y ?z ?p ?q) ?s] => rewrite (div_subst cell T rows name_refl G W dW ltac:(solve_last) x y z p q s)
  | h : has_arrows ?W = true, dW : Typing.ok_ty _ _ ?G ?W |- context [subst_tm (arrow_cell ?W ?x ?y ?c ?d ?p) ?s] => rewrite (arrow_cell_subst cell T rows name_refl G W h dW x y c d p s)
  | f : SameArrow.fixes _ ?G ?s, d : Typing.ok_tm _ _ ?G ?t ?A |- context [subst_tm ?t ?s] => rewrite (fst f t A d)
  | f : SameArrow.fixes _ ?G ?s, d : Typing.ok_ty _ _ ?G ?A |- context [subst_ty ?A ?s] => rewrite (snd f A d)
  end ].

(* The composites of ≡-cells that are used, compared by induction on each of them *)
Section Paths.
Context (G : Ctx K) (V : Ty K) (wG : ok_ctx G) (dV : ok_ty G V) (lV : last_gaps V = true).
Definition same W p q := { t & ok_tm G t (eqv W p q) }.
Local Notation E x y := (eqv V x y).
Lemma s_refl x y p : ok_tm G x V -> ok_tm G y V -> ok_tm G p (E x y) -> same (E x y) p p.
Proof. intros. eexists. apply (refl_here cell T rows name_refl); typ. Qed.
Lemma s_sym x y p q : ok_tm G x V -> ok_tm G y V -> ok_tm G p (E x y) -> ok_tm G q (E x y) -> same (E x y) p q -> same (E x y) q p.
Proof. intros. apply (sym G (E x y)); typ. Qed.
Lemma s_trans x y p q r : ok_tm G x V -> ok_tm G y V -> ok_tm G p (E x y) -> ok_tm G q (E x y) -> ok_tm G r (E x y) -> same (E x y) p q -> same (E x y) q r -> same (E x y) p r.
Proof. intros. apply (trans G (E x y)) with q; typ. Qed.
Lemma cong_div x y z p p' q q' : ok_tm G x V -> ok_tm G y V -> ok_tm G z V -> ok_tm G p (E x y) -> ok_tm G p' (E x y) -> ok_tm G q (E x z) -> ok_tm G q' (E x z) ->
  same (E x y) p p' -> same (E x z) q q' -> same (E y z) (div V x y z p q) (div V x y z p' q').
Proof.
  intros dx dy dz dp dp' dq dq' [h dh] [k dk]. apply (s_trans y z _ (div V x y z p' q)); typ.
  - destruct (s_refl y z (div V x y z p q)) as [b db]; typ. apply (by_ind G (E x y) p (fun p' _ => eqv (E y z) (div V x y z p q) (div V x y z p' q)) b p' h); auto; [typ|intros; typ|]. intros. now push.
  - destruct (s_refl y z (div V x y z p' q)) as [b db]; typ. apply (by_ind G (E x z) q (fun q' _ => eqv (E y z) (div V x y z p' q) (div V x y z p' q')) b q' k); auto; [typ|intros; typ|]. intros. now push.
Qed.
(* p : x ≡ x is joined to refl *)
Definition triv x p := (ok_tm G p (E x x) * same (E x x) p (refl_ V x))%type.
Lemma t_refl x : ok_tm G x V -> triv x (refl_ V x).
Proof. intros. split; [typ|]. apply s_refl; typ. Qed.
Lemma t_div x p q : ok_tm G x V -> triv x p -> triv x q -> triv x (div V x x x p q).
Proof.
  intros dx [dp sp] [dq sq]. split; [typ|]. apply (s_trans x x _ (div V x x x (refl_ V x) (refl_ V x))); typ.
  - apply cong_div; typ.
  - apply (div_comp cell T rows name_refl G V dV lV x x); typ.
Qed.
Lemma t_same x p q : ok_tm G x V -> triv x p -> triv x q -> same (E x x) p q.
Proof. intros dx [dp sp] [dq sq]. apply (s_trans x x _ (refl_ V x)); typ. apply s_sym; typ. Qed.
Ltac at_refl := apply t_same; typ; repeat first [apply t_div; [assumption|..] | apply t_refl; assumption].

(* X = q₁⁻¹ ; (q ; k), and Φ(X) = (q₁ ; X) ; k⁻¹ is q *)
Definition phi a a' b t q1 k X := jn V a t a' (jn V a b t q1 X) (inv V a' t k).
Lemma phi_ok a a' b t q1 k X : ok_tm G a V -> ok_tm G a' V -> ok_tm G b V -> ok_tm G t V -> ok_tm G q1 (E a b) -> ok_tm G k (E a' t) -> ok_tm G X (E b t) -> ok_tm G (phi a a' b t q1 k X) (E a a').
Proof. intros. unfold phi. typ. Qed.
Lemma phi_one a a' b t q1 k q : ok_tm G a V -> ok_tm G a' V -> ok_tm G b V -> ok_tm G t V -> ok_tm G q1 (E a b) -> ok_tm G k (E a' t) -> ok_tm G q (E a a') ->
  same (E a a') (phi a a' b t q1 k (div V a b t q1 (jn V a a' t q k))) q.
Proof.
  intros da da' db dt d1 dk dq. pose proof (t_refl a da) as [ra _].
  assert (b0 : same (E a a) (phi a a a a (refl_ V a) (refl_ V a) (div V a a a (refl_ V a) (jn V a a a (refl_ V a) (refl_ V a)))) (refl_ V a)) by (unfold phi, jn, inv; at_refl).
  destruct b0 as [b0 e0].
  destruct (by_ind G V a (fun b q1 => eqv (E a a) (phi a a b a q1 (refl_ V a) (div V a b a q1 (jn V a a a (refl_ V a) (refl_ V a)))) (refl_ V a)) b0 b q1) as [b1 e1]; auto; [intros; unfold phi; typ|intros; unfold phi; now push|].
  destruct (by_ind G V a (fun a' q => eqv (E a a') (phi a a' b a' q1 (refl_ V a') (div V a b a' q1 (jn V a a' a' q (refl_ V a')))) q) b1 a' q) as [b2 e2]; auto; [intros; unfold phi; typ|intros; unfold phi; now push|].
  apply (by_ind G V a' (fun t k => eqv (E a a') (phi a a' b t q1 k (div V a b t q1 (jn V a a' t q k))) q) b2 t k); auto; [intros; unfold phi; typ|intros; unfold phi; now push].
Qed.
Lemma inv_inv a b q : ok_tm G a V -> ok_tm G b V -> ok_tm G q (E a b) -> same (E a b) (inv V b a (inv V a b q)) q.
Proof.
  intros da db dq. destruct (t_same a (inv V a a (inv V a a (refl_ V a))) (refl_ V a)) as [b0 e0]; [typ|unfold inv; repeat first [apply t_div; [assumption|..]|apply t_refl; assumption]..|].
  apply (by_ind G V a (fun b q => eqv (E a b) (inv V b a (inv V a b q)) q) b0 b q); auto; [intros; typ|intros; now push].
Qed.
(* At q₂⁻¹ ; k it is q₁ ; q₂⁻¹ *)
Lemma phi_two a a' b t q1 q2 k : ok_tm G a V -> ok_tm G a' V -> ok_tm G b V -> ok_tm G t V -> ok_tm G q1 (E a b) -> ok_tm G q2 (E a' b) -> ok_tm G k (E a' t) ->
  same (E a a') (phi a a' b t q1 k (div V a' b t q2 k)) (jn V a b a' q1 (inv V a' b q2)).
Proof.
  intros da da' db dt d1 d2 dk. pose proof (t_refl a da) as [ra _].
  enough (step : same (E a a') (phi a a' b a' q1 (refl_ V a') (div V a' b a' q2 (refl_ V a'))) (jn V a b a' q1 (inv V a' b q2))).
  { destruct step as [b2 e2]. apply (by_ind G V a' (fun t k => eqv (E a a') (phi a a' b t q1 k (div V a' b t q2 k)) (jn V a b a' q1 (inv V a' b q2))) b2 t k); auto; [intros; unfold phi; typ|intros; unfold phi; now push]. }
  assert (dr : ok_tm G (inv V a' b q2) (E b a')) by typ. set (r := inv V a' b q2) in *.
  assert (back2 := inv_inv a' b q2 da' db d2). fold r in back2.
  assert (half : same (E a a') (phi a a' b a' q1 (refl_ V a') (div V a' b a' (inv V b a' r) (refl_ V a'))) (jn V a b a' q1 (inv V a' b (inv V b a' r)))).
  { clear back2. clearbody r. assert (b0 : same (E a a) (phi a a a a (refl_ V a) (refl_ V a) (div V a a a (inv V a a (refl_ V a)) (refl_ V a))) (jn V a a a (refl_ V a) (inv V a a (inv V a a (refl_ V a))))) by (unfold phi, jn, inv; at_refl).
    destruct b0 as [b0 e0].
    destruct (by_ind G V a (fun b q1 => eqv (E a b) (phi a b b b q1 (refl_ V b) (div V b b b (inv V b b (refl_ V b)) (refl_ V b))) (jn V a b b q1 (inv V b b (inv V b b (refl_ V b))))) b0 b q1) as [b1 e1]; auto; [intros; unfold phi; typ|intros; unfold phi; now push|].
    apply (by_ind G V b (fun a' r => eqv (E a a') (phi a a' b a' q1 (refl_ V a') (div V a' b a' (inv V b a' r) (refl_ V a'))) (jn V a b a' q1 (inv V a' b (inv V b a' r)))) b1 a' r); auto; [intros; unfold phi; typ|intros; unfold phi; now push]. }
  destruct back2 as [u du]. destruct half as [w dw]. assert (di : ok_tm G (inv V b a' r) (E a' b)) by typ.
  apply (by_ind G (E a' b) (inv V b a' r) (fun q2 _ => eqv (E a a') (phi a a' b a' q1 (refl_ V a') (div V a' b a' q2 (refl_ V a'))) (jn V a b a' q1 (inv V a' b q2))) w q2 u); auto; [typ|intros; unfold phi; typ|intros; unfold phi; now push].
Qed.
Lemma phi_same a a' b t q1 k X Y : ok_tm G a V -> ok_tm G a' V -> ok_tm G b V -> ok_tm G t V -> ok_tm G q1 (E a b) -> ok_tm G k (E a' t) -> ok_tm G X (E b t) -> ok_tm G Y (E b t) ->
  same (E b t) X Y -> same (E a a') (phi a a' b t q1 k X) (phi a a' b t q1 k Y).
Proof.
  intros da da' db dt d1 dk dX dY [h dh]. destruct (s_refl a a' (phi a a' b t q1 k X)) as [b0 e0]; [assumption..|now apply phi_ok|].
  apply (by_ind G (E b t) X (fun Y _ => eqv (E a a') (phi a a' b t q1 k X) (phi a a' b t q1 k Y)) b0 Y h); auto; [typ|intros; unfold phi; typ|intros; unfold phi; now push].
Qed.
(* ω⁻¹ ; (ω ; X) is X *)
Lemma cancel a b t w X : ok_tm G a V -> ok_tm G b V -> ok_tm G t V -> ok_tm G w (E a b) -> ok_tm G X (E b t) -> same (E b t) (div V a b t w (jn V a b t w X)) X.
Proof.
  intros da db dt dw dX. assert (b0 : same (E a a) (div V a a a (refl_ V a) (jn V a a a (refl_ V a) (refl_ V a))) (refl_ V a)) by (unfold jn, inv; at_refl). destruct b0 as [b0 e0].
  destruct (by_ind G V a (fun b w => eqv (E b b) (div V a b b w (jn V a b b w (refl_ V b))) (refl_ V b)) b0 b w) as [b1 e1]; auto; [intros; typ|intros; now push|].
  apply (by_ind G V b (fun t X => eqv (E b t) (div V a b t w (jn V a b t w X)) X) b1 t X); auto; [intros; typ|intros; now push].
Qed.
End Paths.
Section Functor.
Context (G : Ctx K) (B : Ty K) (x y : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B) (dy : ok_tm G y B).
Local Notation V := (eqv B x y). Local Notation A := (arr B x y). Local Notation ar := (arrow_of cell B x y). Local Notation E c c' := (eqv V c c').
Lemma arrow_same c c' p p' : ok_tm G c V -> ok_tm G c' V -> ok_tm G p (E c c') -> ok_tm G p' (E c c') -> same G (E c c') p p' -> same G (eqv A (ar c) (ar c')) (arrow_cell B x y c c' p) (arrow_cell B x y c c' p').
Proof.
  intros dc dc' dp dp' [h dh].
  assert (b0 : same G (eqv A (ar c) (ar c')) (arrow_cell B x y c c' p) (arrow_cell B x y c c' p)) by (eexists; apply (refl_here cell T rows name_refl); typ). destruct b0 as [b0 e0].
  apply (by_ind G (E c c') p (fun p' _ => eqv (eqv A (ar c) (ar c')) (arrow_cell B x y c c' p) (arrow_cell B x y c c' p')) b0 p' h); auto; [typ|intros; typ|intros; now push].
Qed.
Lemma t_arrow c p : ok_tm G c V -> triv G V c p -> triv G A (ar c) (arrow_cell B x y c c p).
Proof.
  intros dc [dp sp]. assert (dA : ok_ty G A) by typ. split; [typ|].
  apply (s_trans G A wG ltac:(solve_last) (ar c) (ar c) _ (arrow_cell B x y c c (refl_ V c))); [typ..| |].
  - apply arrow_same; typ.
  - apply (arrow_cell_refl cell T rows name_refl G B hB dB x y c); typ.
Qed.
(* |p₁ ; p₂⁻¹| is |p₁| ; |p₂|⁻¹ *)
Lemma arrow_join c c' e p1 p2 : ok_tm G c V -> ok_tm G c' V -> ok_tm G e V -> ok_tm G p1 (E c e) -> ok_tm G p2 (E c' e) ->
  same G (eqv A (ar c) (ar c')) (arrow_cell B x y c c' (jn V c e c' p1 (inv V c' e p2))) (jn A (ar c) (ar e) (ar c') (arrow_cell B x y c e p1) (inv A (ar c') (ar e) (arrow_cell B x y c' e p2))).
Proof.
  intros dc dc' de d1 d2. assert (dA : ok_ty G A) by typ. assert (dV : ok_ty G V) by typ.
  assert (dr : ok_tm G (inv V c' e p2) (E e c')) by typ. destruct (inv_inv G V wG dV ltac:(solve_last) c' e p2 dc' de d2) as [u du]. set (r := inv V c' e p2) in *.
  assert (b0 : same G (eqv A (ar c) (ar c)) (arrow_cell B x y c c (jn V c c c (refl_ V c) (inv V c c (inv V c c (refl_ V c))))) (jn A (ar c) (ar c) (ar c) (arrow_cell B x y c c (refl_ V c)) (inv A (ar c) (ar c) (arrow_cell B x y c c (inv V c c (refl_ V c)))))).
  { pose proof (t_refl G V wG dV ltac:(solve_last) c dc) as r0. pose proof (t_refl G A wG dA ltac:(solve_last) (ar c) ltac:(typ)) as r1. assert (r2 : triv G V c (inv V c c (refl_ V c))) by (apply t_div; auto).
    assert (dac : ok_tm G (ar c) A) by typ.
    apply (t_same G A wG dA ltac:(solve_last) (ar c)); [exact dac|apply t_arrow; [exact dc|]|]; unfold jn, inv; repeat first [apply t_div; auto|apply t_arrow; auto]. }
  destruct b0 as [b0 e0].
  destruct (by_ind G V c (fun e p1 => eqv (eqv A (ar c) (ar e)) (arrow_cell B x y c e (jn V c e e p1 (inv V e e (inv V e e (refl_ V e))))) (jn A (ar c) (ar e) (ar e) (arrow_cell B x y c e p1) (inv A (ar e) (ar e) (arrow_cell B x y e e (inv V e e (refl_ V e)))))) b0 e p1) as [b1 e1]; auto; [intros; typ|intros; now push|].
  destruct (by_ind G V e (fun c' r => eqv (eqv A (ar c) (ar c')) (arrow_cell B x y c c' (jn V c e c' p1 (inv V c' e (inv V e c' r)))) (jn A (ar c) (ar e) (ar c') (arrow_cell B x y c e p1) (inv A (ar c') (ar e) (arrow_cell B x y c' e (inv V e c' r))))) b1 c' r) as [b2 e2]; auto; [intros; typ|intros; now push|].
  assert (di : ok_tm G (inv V e c' r) (E c' e)) by typ.
  apply (by_ind G (E c' e) (inv V e c' r) (fun p2 _ => eqv (eqv A (ar c) (ar c')) (arrow_cell B x y c c' (jn V c e c' p1 (inv V c' e p2))) (jn A (ar c) (ar e) (ar c') (arrow_cell B x y c e p1) (inv A (ar c') (ar e) (arrow_cell B x y c' e p2)))) b2 p2 u); auto; [typ|intros; typ|intros; now push].
Qed.
End Functor.

(* Induction for two goals, the second over the first *)
Lemma by_pair G U u (F : Tm K -> Tm K -> Ty K) (S_ : Tm K -> Tm K -> Tm K -> Ty K) d e v c : ok_ctx G -> ok_ty G U -> ok_tm G u U -> last_gaps U = true ->
  (forall y c, last_gaps (F y c) = true) -> (forall y c p, last_gaps (S_ y c p) = true) ->
  (forall M y c, above G M -> ok_tm M y U -> ok_tm M c (eqv U u y) -> ok_ty M (F y c)) -> (forall y c, is_star (F y c) = false) ->
  (forall M y c p, above G M -> ok_tm M y U -> ok_tm M c (eqv U u y) -> ok_tm M p (F y c) -> ok_ty M (S_ y c p)) -> (forall y c p, is_star (S_ y c p) = false) ->
  (forall s y c, fixes G s -> subst_ty (F y c) s = F (subst_tm y s) (subst_tm c s)) ->
  (forall s y c p, fixes G s -> subst_ty (S_ y c p) s = S_ (subst_tm y s) (subst_tm c s) (subst_tm p s)) ->
  ok_tm G d (F u (refl_ U u)) -> ok_tm G e (S_ u (refl_ U u) d) -> ok_tm G v U -> ok_tm G c (eqv U u v) -> { p & { q & ok_tm G p (F v c) * ok_tm G q (S_ v c p) }%type }.
Proof.
  intros w dU du lU lF lS tF cF tS cS nF nS dd de dv dc. destruct (above_motive T G U u w dU du) as [[a y] e0]. set (n := len G) in *.
  assert (f2 : forall y' c', fixes G (sub_extend (sub_extend (ids n) y') c')) by (intros; apply (fixes_two T)).
  assert (f3 : forall y' c' p', fixes G (sub_extend (sub_extend (sub_extend (ids n) y') c') p')) by (intros; apply (fixes_more T); [apply f2|cbn [sub_len]; rewrite ids_len; unfold n; lia]).
  assert (at1 : forall y' c', subst_ty (F (var n) (var (S n))) (sub_extend (sub_extend (ids n) y') c') = F y' c').
  { intros y' c'. rewrite nF by apply f2. f_equal; cbn [subst_tm sub_lookup sub_len]; rewrite ids_len; decide_eqs; reflexivity. }
  assert (at2 : forall y' c' p', subst_ty (S_ (var n) (var (S n)) (var (S (S n)))) (sub_extend (sub_extend (sub_extend (ids n) y') c') p') = S_ y' c' p').
  { intros y' c' p'. rewrite nS by apply f3. f_equal; cbn [subst_tm sub_lookup sub_len]; rewrite ids_len; decide_eqs; reflexivity. }
  assert (dA := tF _ _ _ a y e0). pose proof (motive_ok T G U u w dU du) as wM.
  destruct (later_pair cell T rows name_refl G U u w dU du lU [] (F (var n) (var (S n))) (S_ (var n) (var (S n)) (var (S (S n)))) d e) with (G := G) (s := sub_extend (sub_extend (ids n) v) c) as [p [q [dp dq]]]; cbn [later_ctx later_base later_kap]; auto; try apply cF; try apply cS.
  - apply tS; [now apply (above_more T)|apply wk_tm; auto..|]. apply (last_ok T (motive_ctx G U u)).
  - unfold start. now rewrite at1.
  - unfold start. now rewrite at2.
  - apply motive_sub; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto. now apply ids_into.
  - rewrite at1 in dp. rewrite at2 in dq. now exists p, q.
Qed.
(* h : a ≡ t and h′ : a′ ≡ t differ by some q : a ≡ a′ *)
Lemma divide G V a a' t h h' : ok_ctx G -> ok_ty G V -> last_gaps V = true -> ok_tm G a V -> ok_tm G a' V -> ok_tm G t V -> ok_tm G h (eqv V a t) -> ok_tm G h' (eqv V a' t) ->
  { q & { k & ok_tm G q (eqv V a a') * ok_tm G k (eqv (eqv V a' t) (div V a a' t q h) h') }%type }.
Proof.
  intros wG dV lV da da' dt dh dh'. assert (dr : ok_tm G (inv V a' t h') (eqv V t a')) by typ.
  assert (b : same G (eqv V t t) (div V a t t h h) (inv V t t (refl_ V t))).
  { assert (r0 := t_refl G V wG dV ltac:(solve_last) t dt). destruct (t_div G V wG dV ltac:(solve_last) t _ _ dt r0 r0) as [e1 e2]. apply (s_trans G V wG ltac:(solve_last) t t _ (refl_ V t)); [typ..| |].
    - apply (s_sym G V wG ltac:(solve_last) t t); [typ..|]. exact (diagonal cell T rows name_refl G V wG dV lV a t h da dt dh).
    - apply (s_sym G V wG ltac:(solve_last) t t); [typ..|]. exact e2. }
  destruct b as [b db]. destruct (by_pair G V t (fun a' _ => eqv V a a') (fun a' r q => eqv (eqv V a' t) (div V a a' t q h) (inv V t a' r)) h b a' (inv V a' t h')) as [q [k [dq dk]]]; auto; try (intros; typ; fail); try (intros; now push).
  destruct (s_trans G V wG ltac:(solve_last) a' t (div V a a' t q h) (inv V t a' (inv V a' t h')) h') as [z dz]; [typ..|now exists k|exact (inv_inv G V wG dV ltac:(solve_last) a' t h' da' dt dh')|].
  now exists q, z.
Qed.
Lemma settle_pair G U z (g f : Tm K -> Tm K) (C : Tm K -> Tm K -> Ty K) (S_ : Tm K -> Tm K -> Tm K -> Ty K) d e : ok_ctx G -> ok_ty G U -> ok_tm G z U -> last_gaps U = true ->
  (forall s l, last_gaps (C s l) = true) -> (forall s l p, last_gaps (S_ s l p) = true) ->
  (forall M s, above G M -> ok_tm M s U -> ok_tm M (g s) U) -> (forall M s, above G M -> ok_tm M s U -> ok_tm M (f s) (eqv U (g s) s)) ->
  (forall M s l, above G M -> ok_tm M s U -> ok_tm M l (eqv U (g s) z) -> ok_ty M (C s l)) -> (forall s l, is_star (C s l) = false) ->
  (forall M s l p, above G M -> ok_tm M s U -> ok_tm M l (eqv U (g s) z) -> ok_tm M p (C s l) -> ok_ty M (S_ s l p)) -> (forall s l p, is_star (S_ s l p) = false) ->
  (forall q s, fixes G q -> subst_tm (g s) q = g (subst_tm s q)) -> (forall q s, fixes G q -> subst_tm (f s) q = f (subst_tm s q)) ->
  (forall q s l, fixes G q -> subst_ty (C s l) q = C (subst_tm s q) (subst_tm l q)) -> (forall q s l p, fixes G q -> subst_ty (S_ s l p) q = S_ (subst_tm s q) (subst_tm l q) (subst_tm p q)) ->
  let l0 := onto cell U (g z) z (f z) z (refl_ U z) in ok_tm G d (C z l0) -> ok_tm G e (S_ z l0 d) ->
  forall s l, ok_tm G s U -> ok_tm G l (eqv U (g s) z) -> { p & { q & ok_tm G p (C s l) * ok_tm G q (S_ s l p) }%type }.
Proof.
  intros wG dU dz lU lC lS tg tf tC cC tS cS ng nf nC nS l0 dd de s l ds dl. pose proof (above_here T G wG) as here. pose proof (onto_ok cell T rows name_refl) as ook.
  assert (dgs := tg G s here ds). assert (dfs := tf G s here ds). assert (dm : ok_tm G (div U (g s) z s l (f s)) (eqv U z s)) by typ.
  destruct (by_pair G U z (fun s m => C s (onto cell U (g s) s (f s) z m)) (fun s m => S_ s (onto cell U (g s) s (f s) z m)) d e s (div U (g s) z s l (f s)) wG dU dz lU) as [d1 [e1 [h1 k1]]]; auto.
  { intros M y c a dy dc. apply tC; auto. pose proof (tg M y a dy). pose proof (tf M y a dy). apply (ook M U); typ. }
  { intros M y c p a dy dc dp. apply tS; auto. pose proof (tg M y a dy). pose proof (tf M y a dy). apply (ook M U); typ. }
  { intros q y c fq. rewrite nC by exact fq. unfold onto. push. now rewrite ng, nf by exact fq. }
  { intros q y c p fq. rewrite nS by exact fq. unfold onto. push. now rewrite ng, nf by exact fq. }
  destruct (onto_back cell T rows name_refl G U wG dU ltac:(solve_last) (g s) s (f s) z l dgs ds dz dfs dl) as [p dp].
  assert (dL : ok_tm G (onto cell U (g s) s (f s) z (div U (g s) z s l (f s))) (eqv U (g s) z)) by (apply (ook G U); typ).
  apply (by_pair G (eqv U (g s) z) (onto cell U (g s) s (f s) z (div U (g s) z s l (f s))) (fun l _ => C s l) (fun l _ => S_ s l) d1 e1 l p); auto; [typ|..].
  - intros M y c a dy dc. apply tC; auto. typ.
  - intros M y c p0 a dy dc dp0. apply tS; auto. typ.
  - intros q y c fq. rewrite nC by exact fq. now push.
  - intros q y c p0 fq. rewrite nS by exact fq. now push.
Qed.
Lemma ids_above G M : ok_ctx G -> above G M -> ok_sub M (ids (len G)) G.
Proof.
  intros w a. assert (h := snd (fst a)). assert (wM := fst (fst a)). clear a. induction w as [|G A w IH dA]; cbn [len ids]; [constructor|].
  constructor; [|rewrite (proj1 (subst_ids _)); apply h, last_ok]. apply IH. intros t B d. apply h. apply wk_tm; [exact w|exact d].
Qed.
Lemma ids_fixed G q : ok_ctx G -> fixes G q -> compose (ids (len G)) q = ids (len G).
Proof.
  intros w f. assert (h := fst f). clear f. induction w as [|G A w IH dA]; [reflexivity|]. cbn [len ids compose]. f_equal; [|exact (h _ _ (last_ok T G A))].
  apply IH. intros t B d. apply (h t B). apply wk_tm; [exact w|exact d].
Qed.

(* The cell over p. [turn] is a loop at |c|, by induction on c from a loop w₀ at |refl|. *)
Section Link.
Context (G : Ctx K) (B : Ty K) (x : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B).
Local Notation ar := (arrow_of cell B). Local Notation U := (arr B x x). Local Notation w := (idc B x). Local Notation n := (len G). Local Notation v i := (var (K := K) i).
Context (w0 : Tm K) (d0 : ok_tm G w0 (eqv U w w)).
Definition turn_ty y c : Ty K := eqv (arr B x y) (ar x y c) (ar x y c).
Definition turn y c : Tm K := J cell G B x (turn_ty (v n) (v (S n))) (ids n) w0 y c.
Lemma turn_last y c : last_gaps (turn_ty y c) = true.
Proof. unfold turn_ty. solve_last. Qed.
#[local] Hint Resolve turn_last : core.
Lemma turn_ty_ok : ok_ty (motive_ctx G B x) (turn_ty (v n) (v (S n))).
Proof. destruct (above_motive T G B x wG dB dx) as [[a y] e]. unfold turn_ty. typ. Qed.
Lemma turn_ty_at M y c : above G M -> subst_ty (turn_ty (v n) (v (S n))) (sub_extend (sub_extend (ids n) y) c) = turn_ty y c.
Proof. intros a. assert (f := fixes_two T G y c). unfold turn_ty. push. cbn [subst_tm sub_lookup sub_len]. rewrite ids_len. decide_eqs. reflexivity. Qed.
Lemma turn_ok M y c : above G M -> ok_tm M y B -> ok_tm M c (eqv B x y) -> ok_tm M (turn y c) (turn_ty y c).
Proof.
  intros a dy dc. rewrite <- (turn_ty_at M y c a). assert (dw := d0).
  apply (J_ok cell T rows name_refl); auto; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto.
  - exact turn_ty_ok.
  - now apply ids_above.
  - unfold at_refl. rewrite (turn_ty_at M _ _ a). exact (snd (fst a) _ _ d0).
Qed.
Lemma turn_subst q y c : fixes G q -> subst_tm (turn y c) q = turn (subst_tm y q) (subst_tm c q).
Proof.
  intros f. unfold turn, J, ind, via.
  rewrite (contracted cell T G B x _ wG dB dx turn_ty_ok (refl_typed_at cell T G B x (refl_any cell T rows name_refl G B dB (all_last B (arrows_below T G B hB dB))) (last_low _ (all_last B (arrows_below T G B hB dB))) dB dx)). cbn [subst_tm compose]. now rewrite (ids_fixed G q wG f), (fst f _ _ d0).
Qed.
Lemma turn_at : { t & ok_tm G t (eqv (eqv U w w) (turn x (refl_ B x)) w0) }.
Proof.
  assert (e := turn_ty_at G x (refl_ B x) (above_here T G wG)). eexists.
  pose proof (J_comp_ok cell T rows name_refl G B x (turn_ty (v n) (v (S n))) wG dB dx eq_refl turn_ty_ok ltac:(solve_last) ltac:(unfold turn_ty; solve_last) G (ids n) w0 (ids_into K T G G (fun _ _ h => h) wG)) as k.
  unfold at_refl in k. rewrite e, !(proj1 (subst_ids _)), !(proj1 (proj2 (subst_ids _))) in k. apply k. exact d0.
Qed.

Definition join y c t s s' l r : Ty K := eqv (eqv B x y) c (eqv_at B x y t s s' l r).
Definition link y c t h s s' l r p : Ty K := let e := eqv_at B x y t s s' l r in
  eqv (eqv (arr B x y) (ar x y e) t) (div (arr B x y) (ar x y c) (ar x y e) t (arrow_cell B x y c e p) (div (arr B x y) (ar x y c) (ar x y c) t (turn y c) h)) (arrow_at B x y t s s' l r).
Lemma join_last y c t s s' l r : last_gaps (join y c t s s' l r) = true.
Proof. unfold join. solve_last. Qed.
Lemma link_last y c t h s s' l r p : last_gaps (link y c t h s s' l r p) = true.
Proof. unfold link. solve_last. Qed.
#[local] Hint Resolve join_last link_last : core.
Definition data M y c t h s s' l r := (above G M * ok_tm M y B * ok_tm M c (eqv B x y) * ok_tm M t (arr B x y) * ok_tm M h (eqv (arr B x y) (ar x y c) t) * ok_tm M s (arr B y x) * ok_tm M s' (arr B y x) *
  ok_tm M l (eqv (arr B y y) (then_ B y x y s t) (unit_ B y)) * ok_tm M r (eqv (arr B x x) (then_ B x y x t s') (unit_ B x)))%type.
Lemma join_ok M y c t h s s' l r : data M y c t h s s' l r -> ok_ty M (join y c t s s' l r).
Proof. intros [[[[[[[[a dy] dc] dt] dh] ds] ds'] dl] dr]. unfold join. typ. Qed.
Lemma link_ok M y c t h s s' l r p : data M y c t h s s' l r -> ok_tm M p (join y c t s s' l r) -> ok_ty M (link y c t h s s' l r p).
Proof. intros [[[[[[[[a dy] dc] dt] dh] ds] ds'] dl] dr] dp. assert (dW := turn_ok M y c a dy dc). unfold turn_ty in dW. unfold link, join in *. cbv zeta. typ. Qed.
Lemma join_subst q y c t s s' l r : fixes G q -> subst_ty (join y c t s s' l r) q = join (subst_tm y q) (subst_tm c q) (subst_tm t q) (subst_tm s q) (subst_tm s' q) (subst_tm l q) (subst_tm r q).
Proof. intros f. unfold join. now push. Qed.
Lemma link_subst M q y c t h s s' l r p : above G M -> ok_tm M y B -> fixes G q ->
  subst_ty (link y c t h s s' l r p) q = link (subst_tm y q) (subst_tm c q) (subst_tm t q) (subst_tm h q) (subst_tm s q) (subst_tm s' q) (subst_tm l q) (subst_tm r q) (subst_tm p q).
Proof.
  intros a dy f. assert (dA : ok_ty M (arr B x y)) by typ. unfold link. cbv zeta. cbn [subst_ty].
  rewrite !(div_subst cell T rows name_refl M (arr B x y) dA (all_last B (arrows_below T G B hB dB))), turn_subst by exact f. rewrite (arrow_cell_subst cell T rows name_refl G B hB dB). now push.
Qed.

(* The pair at c = refl, t the identity and its two standard inverses, moved to every one *)
Local Notation one := (unit_ B x). Local Notation l1 := (l_one cell B x). Local Notation r1 := (r_one cell B x).
Context (pb qb : Tm K) (dpb : ok_tm G pb (join x (refl_ B x) w one one l1 r1)) (dqb : ok_tm G qb (link x (refl_ B x) w (refl_ U w) one one l1 r1 pb)).
Ltac parts := unfold data; repeat match goal with |- (_ * _)%type => split end.
Ltac settled f := repeat match goal with d : Typing.ok_tm _ _ _ ?t ?A |- context [subst_tm ?t ?q] => rewrite (fst f t A d) end.
Lemma data_one : data G x (refl_ B x) w (refl_ U w) one one l1 r1.
Proof.
  assert (dU : ok_ty G U) by typ. pose proof (l_one_ok cell T rows name_refl unit_shape then_shape G B x wG hB dB dx). pose proof (r_one_ok cell T rows name_refl unit_shape then_shape G B x wG hB dB dx).
  parts; try exact (above_here T G wG); try assumption; typ.
Qed.
Lemma pair_identity N s s' l r : above G N -> ok_tm N s U -> ok_tm N s' U -> ok_tm N l (eqv U (then_ B x x x s w) one) -> ok_tm N r (eqv U (then_ B x x x w s') one) ->
  { p & { q & ok_tm N p (join x (refl_ B x) w s s' l r) * ok_tm N q (link x (refl_ B x) w (refl_ U w) s s' l r p) }%type }.
Proof.
  intros aN ds ds' dl dr. destruct data_one as [[[[[[[[a dy] dc] dt] dh] d1] _] dl1] dr1]. assert (dU : ok_ty G U) by typ.
  assert (up : forall t A, ok_tm G t A -> ok_tm N t A) by exact (snd (fst aN)). assert (dU' := snd aN _ dU). assert (wN := fst (fst aN)).
  assert (over : forall M, above N M -> above G M) by (intros M; exact (above_trans T G N M aN)). assert (dB' := snd aN _ dB). apply up in dy, dc, dt, dh, d1, dl1, dr1. assert (dpb' := up _ _ dpb). assert (dqb' := up _ _ dqb).
  assert (more : forall M t A, above N M -> ok_tm N t A -> ok_tm M t A) by (intros M t A a'; exact (snd (fst a') t A)).
  assert (down : forall q, fixes N q -> fixes G q) by (intros q f; split; intros; [apply (fst f _ A); auto|apply (snd f); now apply aN]).
  assert (el : onto cell U (then_ B x x x one w) one (right_cell cell B x x one) one (refl_ U one) = l1) by reflexivity. assert (er : onto cell U (then_ B x x x w one) one (left_cell cell B x x one) one (refl_ U one) = r1) by reflexivity.
  destruct (settle_pair N U one (fun s => then_ B x x x w s) (fun s => left_cell cell B x x s) (fun s' r => join x (refl_ B x) w one s' l1 r) (fun s' r p => link x (refl_ B x) w (refl_ U w) one s' l1 r p) pb qb) with (s := s') (l := r) as [p1 [q1 [dp1 dq1]]];
    auto; try (rewrite er; assumption); try (intros; typ; fail); try (intros; now push).
  { intros M s0 l0 a' d2 d3. apply (join_ok M _ _ w (refl_ U w)). parts; auto. }
  { intros M s0 l0 p0 a' d2 d3 d4. apply link_ok; auto. parts; auto. }
  { intros q s0 l0 f. rewrite join_subst by auto. now settled f. }
  { intros q s0 l0 p0 f. rewrite (link_subst N q) by auto. now settled f. }
  apply (settle_pair N U one (fun s => then_ B x x x s w) (fun s => right_cell cell B x x s) (fun s l => join x (refl_ B x) w s s' l r) (fun s l p => link x (refl_ B x) w (refl_ U w) s s' l r p) p1 q1);
    auto; try (rewrite el; assumption); try (intros; typ; fail); try (intros; now push).
  { intros M s0 l0 a' d2 d3. apply (join_ok M _ _ w (refl_ U w)). parts; auto. }
  { intros M s0 l0 p0 a' d2 d3 d4. apply link_ok; auto. parts; auto. }
  { intros q s0 l0 f. rewrite join_subst by auto. now settled f. }
  { intros q s0 l0 p0 f. rewrite (link_subst N q) by auto. now settled f. }
Qed.
Lemma above_ctx N V u zs : ok_ctx N -> ok_ty N V -> ok_tm N u V -> ok_ctx (later_ctx N V u zs) -> above N (later_ctx N V u zs).
Proof.
  intros wN dV du. induction zs as [|A zs IH]; intros w1; [exact (fst (fst (above_motive T N V u wN dV du)))|]. cbn [later_ctx] in *. inversion w1; subst. apply (above_more T); auto.
Qed.
Lemma up_fixes N q : above G N -> fixes N q -> fixes G q.
Proof. intros a f. split; intros; [apply (fst f _ A); now apply a|apply (snd f); now apply a]. Qed.
Lemma more_ M A t C : ok_ctx M -> ok_tm M t C -> ok_tm (extend M A) t C. Proof. intros wM d. now apply wk_tm. Qed.
Ltac found := constructor; cbn [lookup later_ctx inverses_at_t inverses_at_c motive_ctx len]; decide_eqs; reflexivity.
Ltac look := cbn [subst_tm sub_lookup sub_len]; rewrite ?ids_len; decide_eqs.
(* at any t joined to the identity by h, with any inverses *)
Lemma pair_t N t h s s' l r : data N x (refl_ B x) t h s s' l r -> { p & { q & ok_tm N p (join x (refl_ B x) t s s' l r) * ok_tm N q (link x (refl_ B x) t h s s' l r p) }%type }.
Proof.
  intros [[[[[[[[a _] dc] dt] dh] ds] ds'] dl] dr]. assert (wN := fst (fst a)). assert (dBN := snd a _ dB). assert (dxN := snd (fst a) _ _ dx). assert (dU : ok_ty N U) by typ. assert (dw : ok_tm N w U) by typ.
  destruct (ctx_at_t cell T rows name_refl unit_shape then_shape N B x wN hB dBN dxN) as [wD _]. set (zs := inverses_at_t N B x) in *. assert (aD := above_ctx N U w zs wN dU dw wD). set (D := later_ctx N U w zs) in *.
  assert (D0 : data D x (refl_ B x) (v (len N)) (v (S (len N))) (v (S (S (len N)))) (v (S (S (S (len N))))) (v (S (S (S (S (len N)))))) (v (S (S (S (S (S (len N)))))))) by (parts; first [exact (above_trans T G N D a aD)|exact (snd (fst aD) _ _ dxN)|exact (snd (fst aD) _ _ dc)|unfold D, zs; found]).
  set (A := join x (refl_ B x) (v (len N)) (v (S (S (len N)))) (v (S (S (S (len N))))) (v (S (S (S (S (len N)))))) (v (S (S (S (S (S (len N)))))))). assert (dA := join_ok _ _ _ _ _ _ _ _ _ D0 : ok_ty D A).
  set (S_ := link x (refl_ B x) (v (len N)) (v (S (len N))) (v (S (S (len N)))) (v (S (S (S (len N))))) (v (S (S (S (S (len N)))))) (v (S (S (S (S (S (len N))))))) (v (len D))).
  assert (D1 : data (extend D A) x (refl_ B x) (v (len N)) (v (S (len N))) (v (S (S (len N)))) (v (S (S (S (len N))))) (v (S (S (S (S (len N)))))) (v (S (S (S (S (S (len N)))))))).
  { destruct D0 as [[[[[[[[_ e1] e2] e3] e4] e5] e6] e7] e8]. parts; [apply (above_more T); auto; exact (above_trans T G N D a aD)|now apply more_..]. }
  assert (dS : ok_ty (extend D A) S_) by (apply (link_ok _ _ _ _ _ _ _ _ _ _ D1), last_ok).
  destruct (later_kap_ok cell T rows name_refl N U w wN dU dw ltac:(solve_last) zs wD) as [wb k]. pose proof (above_later cell T rows name_refl N U w _ wN dU dw ltac:(solve_last) wD) as ab. pose proof (fixes_kap cell T N U w zs) as f.
  set (Z := later_base cell N U w zs) in *. set (q := later_kap cell N U w zs) in *.
  assert (e0 : subst_tm (v (len N)) q = w) by (unfold q, zs, inverses_at_t; cbn [later_kap]; unfold start; now look).
  assert (e1 : subst_tm (v (S (len N))) q = refl_ U w) by (unfold q, zs, inverses_at_t; cbn [later_kap]; unfold start; now look).
  assert (moved : forall i C, ok_tm D (var i) C -> ok_tm Z (subst_tm (var i) q) (subst_ty C q)) by (intros i C e; exact (tm_subst K T _ _ _ k (ctx_scope K T _ wD) _ _ e)).
  destruct D0 as [[[[[[[[_ _] _] g0] g1] g2] g3] g4] g5]. apply moved in g2, g3, g4, g5. assert (eU : subst_ty U q = U) by now push. rewrite eU in g2, g3. revert g4 g5. push. rewrite e0. intros g4 g5.
  destruct (pair_identity Z _ _ _ _ (above_trans T G N Z a ab) g2 g3 g4 g5) as [d [e [dd de]]]. assert (dxD := snd (fst aD) _ _ dxN). assert (aGD := above_trans T G N D a aD). assert (fG := up_fixes N q a f).
  assert (eA : subst_ty A q = join x (refl_ B x) w (subst_tm (v (S (S (len N)))) q) (subst_tm (v (S (S (S (len N))))) q) (subst_tm (v (S (S (S (S (len N)))))) q) (subst_tm (v (S (S (S (S (S (len N))))))) q)).
  { unfold A. rewrite join_subst, e0 by exact fG. now settled f. }
  assert (lk : len D = S (S (len N)) + 4) by (unfold D; rewrite later_len; reflexivity). assert (lq : sub_len q = len D) by (unfold q; apply later_kap_len).
  assert (skip : forall q' p i, sub_len q' = len D -> i < len D -> subst_tm (v i) (sub_extend q' p) = subst_tm (v i) q') by (intros q' p i lq' li; cbn [subst_tm sub_lookup]; rewrite lq'; destruct (Nat.eqb_spec i (len D)); [lia|reflexivity]).
  assert (last : forall q' p, sub_len q' = len D -> subst_tm (v (len D)) (sub_extend q' p) = p) by (intros; cbn [subst_tm]; now apply sub_last).
  assert (eS : subst_ty S_ (sub_extend q d) = link x (refl_ B x) w (refl_ U w) (subst_tm (v (S (S (len N)))) q) (subst_tm (v (S (S (S (len N))))) q) (subst_tm (v (S (S (S (S (len N)))))) q) (subst_tm (v (S (S (S (S (S (len N))))))) q) d).
  { assert (f' := fixes_more T N q d f ltac:(lia)). unfold S_. rewrite (link_subst D) by (auto; exact (up_fixes N _ a f')). rewrite !skip, last, e0, e1 by lia. now settled f'. }
  rewrite <- eA in dd. rewrite <- eS in de.
  set (args := sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (ids (len N)) t) h) s) s') l) r). assert (la : sub_len args = len D) by (unfold args; cbn [sub_len]; rewrite ids_len; lia).
  assert (fa : fixes N args) by (unfold args; repeat apply (fixes_more T); [apply (fixes_ids T)|..]; cbn [sub_len]; rewrite ids_len; lia).
  assert (into : ok_sub N args D).
  { unfold args, D, zs, inverses_at_t. cbn [later_ctx]. assert (base : ok_sub N (sub_extend (sub_extend (ids (len N)) t) h) (motive_ctx N U w)).
    { apply motive_sub; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto. now apply ids_into. }
    assert (g := fixes_two T N t h).
    constructor; [constructor; [constructor; [constructor; [exact base|]|]|]|]; repeat match goal with |- context [subst_ty _ ?z] => let fz := fresh in assert (fz : fixes N z) by (repeat apply (fixes_more T); [apply (fixes_ids T)|..]; cbn [sub_len]; rewrite ids_len; lia); push end; try assumption; look; assumption. }
  destruct (later_pair cell T rows name_refl N U w wN dU dw ltac:(solve_last) zs A S_ d e wD eq_refl dA (join_last _ _ _ _ _ _ _) eq_refl dS (link_last _ _ _ _ _ _ _ _ _) dd de N args into) as [p [q' [dp dq]]].
  exists p, q'. unfold A in dp. rewrite join_subst in dp by exact (up_fixes N args a fa). unfold S_ in dq. assert (fp := fixes_more T N args p fa ltac:(lia)). rewrite (link_subst D) in dq by (auto; exact (up_fixes N _ a fp)). rewrite !skip, last in dq by lia.
  assert (n0 : subst_tm (v (len N)) args = t) by (unfold args; now look). assert (n1 : subst_tm (v (S (len N))) args = h) by (unfold args; now look). assert (n2 : subst_tm (v (S (S (len N)))) args = s) by (unfold args; now look). assert (n3 : subst_tm (v (S (S (S (len N))))) args = s') by (unfold args; now look). assert (n4 : subst_tm (v (S (S (S (S (len N)))))) args = l) by (unfold args; now look). assert (n5 : subst_tm (v (S (S (S (S (S (len N))))))) args = r) by (unfold args; now look).
  rewrite n0, n2, n3, n4, n5 in dp. rewrite n0, n1, n2, n3, n4, n5 in dq. rewrite (fst fa _ _ dxN), (fst fa _ _ dc) in dp. rewrite (fst fp _ _ dxN), (fst fp _ _ dc) in dq. now split.
Qed.

(* and at any c : x ≡ y *)
Lemma pair_c y c t h s s' l r : data G y c t h s s' l r -> { p & { q & ok_tm G p (join y c t s s' l r) * ok_tm G q (link y c t h s s' l r p) }%type }.
Proof.
  intros [[[[[[[[a dy] dc] dt] dh] ds] ds'] dl] dr].
  destruct (ctx_at_c cell T rows name_refl unit_shape then_shape G B x wG hB dB dx) as [wD _]. set (zs := inverses_at_c cell G B x) in *. assert (aD := above_ctx G B x zs wG dB dx wD). set (D := later_ctx G B x zs) in *.
  assert (D0 : data D (v n) (v (S n)) (v (S (S n))) (v (S (S (S n)))) (v (S (S (S (S n))))) (v (S (S (S (S (S n)))))) (v (S (S (S (S (S (S n))))))) (v (S (S (S (S (S (S (S n))))))))) by (parts; first [exact aD|unfold D, zs; found]).
  set (A := join (v n) (v (S n)) (v (S (S n))) (v (S (S (S (S n))))) (v (S (S (S (S (S n)))))) (v (S (S (S (S (S (S n))))))) (v (S (S (S (S (S (S (S n))))))))). assert (dA := join_ok _ _ _ _ _ _ _ _ _ D0 : ok_ty D A).
  set (S_ := link (v n) (v (S n)) (v (S (S n))) (v (S (S (S n)))) (v (S (S (S (S n))))) (v (S (S (S (S (S n)))))) (v (S (S (S (S (S (S n))))))) (v (S (S (S (S (S (S (S n)))))))) (v (len D))).
  assert (D1 : data (extend D A) (v n) (v (S n)) (v (S (S n))) (v (S (S (S n)))) (v (S (S (S (S n))))) (v (S (S (S (S (S n)))))) (v (S (S (S (S (S (S n))))))) (v (S (S (S (S (S (S (S n))))))))).
  { destruct D0 as [[[[[[[[_ e1] e2] e3] e4] e5] e6] e7] e8]. parts; [now apply (above_more T)|now apply more_..]. }
  assert (dS : ok_ty (extend D A) S_) by (apply (link_ok _ _ _ _ _ _ _ _ _ _ D1), last_ok).
  destruct (later_kap_ok cell T rows name_refl G B x wG dB dx ltac:(solve_last) zs wD) as [wb k]. pose proof (above_later cell T rows name_refl G B x _ wG dB dx ltac:(solve_last) wD) as ab. pose proof (fixes_kap cell T G B x zs) as f.
  set (Z := later_base cell G B x zs) in *. set (q := later_kap cell G B x zs) in *.
  assert (e0 : subst_tm (v n) q = x) by (unfold q, zs, inverses_at_c; cbn [later_kap]; unfold start; now look).
  assert (e1 : subst_tm (v (S n)) q = refl_ B x) by (unfold q, zs, inverses_at_c; cbn [later_kap]; unfold start; now look).
  assert (moved : forall i C, ok_tm D (var i) C -> ok_tm Z (subst_tm (var i) q) (subst_ty C q)) by (intros i C e; exact (tm_subst K T _ _ _ k (ctx_scope K T _ wD) _ _ e)).
  assert (D0' := D0). destruct D0 as [[[[[[[[_ gy] _] g0] g1] g2] g3] g4] g5]. apply moved in g0, g1, g2, g3, g4, g5. revert g0 g1 g2 g3 g4 g5. push. rewrite e0, e1. intros g0 g1 g2 g3 g4 g5.
  destruct (pair_t Z (subst_tm (v (S (S n))) q) (subst_tm (v (S (S (S n)))) q) (subst_tm (v (S (S (S (S n))))) q) (subst_tm (v (S (S (S (S (S n)))))) q) (subst_tm (v (S (S (S (S (S (S n))))))) q) (subst_tm (v (S (S (S (S (S (S (S n)))))))) q)) as [d [e [dd de]]]. { parts; auto; [exact (snd (fst ab) _ _ dx)|]. apply (snd (fst ab)). typ. }
  assert (eA : subst_ty A q = join x (refl_ B x) (subst_tm (v (S (S n))) q) (subst_tm (v (S (S (S (S n))))) q) (subst_tm (v (S (S (S (S (S n)))))) q) (subst_tm (v (S (S (S (S (S (S n))))))) q) (subst_tm (v (S (S (S (S (S (S (S n)))))))) q)).
  { unfold A. now rewrite join_subst, e0, e1 by exact f. }
  assert (lk : len D = S (S n) + 6) by (unfold D; rewrite later_len; reflexivity). assert (lq : sub_len q = len D) by (unfold q; apply later_kap_len).
  assert (skip : forall q' p i, sub_len q' = len D -> i < len D -> subst_tm (v i) (sub_extend q' p) = subst_tm (v i) q') by (intros q' p i lq' li; cbn [subst_tm sub_lookup]; rewrite lq'; destruct (Nat.eqb_spec i (len D)); [lia|reflexivity]).
  assert (last : forall q' p, sub_len q' = len D -> subst_tm (v (len D)) (sub_extend q' p) = p) by (intros; cbn [subst_tm]; now apply sub_last).
  assert (eS : subst_ty S_ (sub_extend q d) = link x (refl_ B x) (subst_tm (v (S (S n))) q) (subst_tm (v (S (S (S n)))) q) (subst_tm (v (S (S (S (S n))))) q) (subst_tm (v (S (S (S (S (S n)))))) q) (subst_tm (v (S (S (S (S (S (S n))))))) q) (subst_tm (v (S (S (S (S (S (S (S n)))))))) q) d).
  { assert (f' := fixes_more T G q d f ltac:(lia)). unfold S_. rewrite (link_subst D) by auto. now rewrite !skip, last, e0, e1 by lia. }
  rewrite <- eA in dd. rewrite <- eS in de.
  set (args := sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (ids n) y) c) t) h) s) s') l) r). assert (la : sub_len args = len D) by (unfold args; cbn [sub_len]; rewrite ids_len; lia).
  assert (fa : fixes G args) by (unfold args; repeat apply (fixes_more T); [apply (fixes_ids T)|..]; cbn [sub_len]; rewrite ids_len; lia).
  assert (into : ok_sub G args D).
  { unfold args, D, zs, inverses_at_c. cbn [later_ctx]. assert (base : ok_sub G (sub_extend (sub_extend (ids n) y) c) (motive_ctx G B x)).
    { apply motive_sub; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto. now apply ids_into. }
    constructor; [constructor; [constructor; [constructor; [constructor; [constructor; [exact base|]|]|]|]|]|]; repeat match goal with |- context [subst_ty _ ?z] => let fz := fresh in assert (fz : fixes G z) by (repeat apply (fixes_more T); [apply (fixes_ids T)|..]; cbn [sub_len]; rewrite ids_len; lia); push end; try assumption; look; assumption. }
  destruct (later_pair cell T rows name_refl G B x wG dB dx ltac:(solve_last) zs A S_ d e wD eq_refl dA (join_last _ _ _ _ _ _ _) eq_refl dS (link_last _ _ _ _ _ _ _ _ _) dd de G args into) as [p [q' [dp dq]]].
  exists p, q'. unfold A in dp. rewrite join_subst in dp by exact fa. unfold S_ in dq. assert (fp := fixes_more T G args p fa ltac:(lia)). rewrite (link_subst D) in dq by auto. rewrite !skip, last in dq by lia.
  assert (n0 : subst_tm (v n) args = y) by (unfold args; now look).
  assert (n1 : subst_tm (v (S n)) args = c) by (unfold args; now look).
  assert (n2 : subst_tm (v (S (S n))) args = t) by (unfold args; now look).
  assert (n3 : subst_tm (v (S (S (S n)))) args = h) by (unfold args; now look).
  assert (n4 : subst_tm (v (S (S (S (S n))))) args = s) by (unfold args; now look).
  assert (n5 : subst_tm (v (S (S (S (S (S n)))))) args = s') by (unfold args; now look).
  assert (n6 : subst_tm (v (S (S (S (S (S (S n))))))) args = l) by (unfold args; now look).
  assert (n7 : subst_tm (v (S (S (S (S (S (S (S n)))))))) args = r) by (unfold args; now look).
  rewrite n0, n1, n2, n4, n5, n6, n7 in dp. rewrite n0, n1, n2, n3, n4, n5, n6, n7 in dq. now split.
Qed.
End Link.

Section Property.
Context (G : Ctx K) (B : Ty K) (x : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B).
Local Notation ar := (arrow_of cell B x). Local Notation U := (arr B x x). Local Notation w := (idc B x). Local Notation one := (unit_ B x). Local Notation l1 := (l_one cell B x). Local Notation r1 := (r_one cell B x).
(* A loop w₀ for which the pair at c = refl exists *)
Lemma first_pair : { w0 & { p & { q & ok_tm G w0 (eqv U w w) * ok_tm G p (join B x x (refl_ B x) w one one l1 r1) * ok_tm G q (link G B x w0 x (refl_ B x) w (refl_ U w) one one l1 r1 p) }%type } }.
Proof.
  destruct (data_one G B x wG hB dB dx) as [[[[[[[[a _] dc] dt] dh] d1] _] dl1] dr1]. assert (dU : ok_ty G U) by typ.
  pose proof (loop_ok cell T rows name_refl unit_shape then_shape G B x wG hB dB dx) as dl. set (e := loop cell B x) in *. set (nu := arrow_at B x x w one one l1 r1).
  assert (dn : ok_tm G nu (eqv U (ar x e) w)) by (unfold nu, e, loop; typ).
  destruct (same_arrow cell T rows name_refl unit_shape then_shape G B x wG hB dB dx x (refl_ B x) e (inv U (ar x e) w nu) dx dc dl) as [p dp]; [change (arrow_of cell B x x (refl_ B x)) with w; typ|].
  assert (dz := arrow_cell_ok cell T rows name_refl G B hB dB x x (refl_ B x) e p wG dx dx dc dl dp). change (arrow_of cell B x x (refl_ B x)) with w in dz. set (z := arrow_cell B x x (refl_ B x) e p) in *.
  assert (de : ok_tm G (ar x e) U) by typ. set (m := jn U w (ar x e) w z nu). assert (dm : ok_tm G m (eqv U w w)) by (unfold m; typ). set (w0 := inv U w w m). assert (d0 : ok_tm G w0 (eqv U w w)) by (unfold w0; typ).
  assert (tu := turn_at G B x wG hB dB dx w0 d0). assert (dtu := turn_ok G B x wG hB dB dx w0 d0 G x (refl_ B x) a dx dc). unfold turn_ty in dtu. change (arrow_of cell B x x (refl_ B x)) with w in dtu. set (tn := turn G B x w0 x (refl_ B x)) in *.
  assert (one_ : same G (eqv U w w) (div U w w w tn (refl_ U w)) m).
  { apply (s_trans G U wG ltac:(solve_last) w w _ (inv U w w w0)); [typ..| |exact (inv_inv G U wG dU ltac:(solve_last) w w m dt dt dm)].
    unfold inv. apply (cong_div G U wG dU ltac:(solve_last) w w w); auto; [typ..|]. apply (s_refl G U wG ltac:(solve_last) w w); typ. }
  assert (two : same G (eqv U (ar x e) w) (div U w (ar x e) w z (div U w w w tn (refl_ U w))) nu).
  { apply (s_trans G U wG ltac:(solve_last) (ar x e) w _ (div U w (ar x e) w z m)); [typ..| |exact (cancel G U wG dU ltac:(solve_last) w (ar x e) w z nu dt de dt dz dn)].
    apply (cong_div G U wG dU ltac:(solve_last) w (ar x e) w); auto; [typ..|]. apply (s_refl G U wG ltac:(solve_last) w (ar x e)); typ. }
  destruct two as [q dq]. exists w0, p, q. split; [split|]; [exact d0|exact dp|exact dq].
Qed.
(* Lemma E⁺: every q : |c| ≡ |c′| is the image of some p : c ≡ c′, up to a cell *)
Theorem arrow_cell_onto y c c' q : ok_tm G y B -> ok_tm G c (eqv B x y) -> ok_tm G c' (eqv B x y) -> ok_tm G q (eqv (arr B x y) (ar y c) (ar y c')) ->
  { p & { k & ok_tm G p (eqv (eqv B x y) c c') * ok_tm G k (eqv (eqv (arr B x y) (ar y c) (ar y c')) (arrow_cell B x y c c' p) q) }%type }.
Proof.
  intros dy dc dc' dq. destruct first_pair as [w0 [pb [qb [[d0 dpb] dqb]]]]. assert (a := above_here T G wG).
  destruct (arrow_inverse cell T rows name_refl unit_shape then_shape G B x wG hB dB dx y c' dy dc') as [[l dl] [r dr]]. set (s := inverse_arrow cell B x y c') in *. assert (ds : ok_tm G s (arr B y x)) by (unfold s, inverse_arrow; typ).
  set (W := arr B x y) in *. assert (dW : ok_ty G W) by (unfold W; typ). assert (dac : ok_tm G (ar y c) W) by (unfold W; typ). assert (dt : ok_tm G (ar y c') W) by (unfold W; typ). set (t := ar y c') in *.
  assert (d1 := turn_ok G B x wG hB dB dx w0 d0 G y c a dy dc). assert (d2 := turn_ok G B x wG hB dB dx w0 d0 G y c' a dy dc'). unfold turn_ty in d1, d2. fold W in d1, d2. fold t in d2. set (t1 := turn G B x w0 y c) in *. set (t2 := turn G B x w0 y c') in *.
  set (k := div W t t t t2 (refl_ W t)). assert (dk : ok_tm G k (eqv W t t)) by (unfold k; typ). set (X0 := jn W (ar y c) t t q k). assert (dX0 : ok_tm G X0 (eqv W (ar y c) t)) by (unfold X0; typ). set (h := jn W (ar y c) (ar y c) t t1 X0). assert (dh : ok_tm G h (eqv W (ar y c) t)) by (unfold h; typ).
  assert (D1 : data G B x G y c t h s s l r) by (unfold data; repeat match goal with |- (_ * _)%type => split end; auto).
  destruct (pair_c G B x wG hB dB dx w0 d0 pb qb dpb dqb y c t h s s l r D1) as [p1 [s1 [dp1 ds1]]].
  assert (dr0 : ok_tm G (refl_ W t) (eqv W t t)) by typ. assert (D2 : data G B x G y c' t (refl_ W t) s s l r) by (unfold data; repeat match goal with |- (_ * _)%type => split end; auto).
  destruct (pair_c G B x wG hB dB dx w0 d0 pb qb dpb dqb y c' t (refl_ W t) s s l r D2) as [p2 [s2 [dp2 ds2]]].
  unfold join in dp1, dp2. set (e := eqv_at B x y t s s l r) in *. assert (de : ok_tm G e (eqv B x y)) by (unfold e; typ). unfold link in ds1, ds2. cbv zeta in ds1, ds2. fold e W t1 t2 in ds1, ds2. fold t in ds2. fold k in ds2.
  set (nu := arrow_at B x y t s s l r) in *. assert (dn : ok_tm G nu (eqv W (ar y e) t)) by (unfold nu, e, W; typ). assert (dae : ok_tm G (ar y e) W) by (unfold W; typ).
  assert (dq1 : ok_tm G (arrow_cell B x y c e p1) (eqv W (ar y c) (ar y e))) by (unfold W; typ). assert (dq2 : ok_tm G (arrow_cell B x y c' e p2) (eqv W t (ar y e))) by (unfold W, t; typ). set (q1 := arrow_cell B x y c e p1) in *. set (q2 := arrow_cell B x y c' e p2) in *.
  set (X := div W (ar y c) (ar y e) t q1 X0). set (Y := div W t (ar y e) t q2 k). assert (dX : ok_tm G X (eqv W (ar y e) t)) by (unfold X; typ). assert (dY : ok_tm G Y (eqv W (ar y e) t)) by (unfold Y; typ).
  assert (XY : same G (eqv W (ar y e) t) X Y).
  { apply (s_trans G W wG ltac:(solve_last) (ar y e) t _ nu); auto; [|apply (s_sym G W wG ltac:(solve_last) (ar y e) t); auto; now exists s2].
    apply (s_trans G W wG ltac:(solve_last) (ar y e) t _ (div W (ar y c) (ar y e) t q1 (div W (ar y c) (ar y c) t t1 h))); auto; [typ| |now exists s1].
    apply (cong_div G W wG dW ltac:(solve_last) (ar y c) (ar y e) t); auto; [typ|apply (s_refl G W wG ltac:(solve_last) (ar y c) (ar y e)); auto|].
    apply (s_sym G W wG ltac:(solve_last) (ar y c) t); auto; [typ|]. exact (cancel G W wG dW ltac:(solve_last) (ar y c) (ar y c) t t1 X0 dac dac dt d1 dX0). }
  set (E := eqv B x y) in *. assert (dE : ok_ty G E) by (unfold E; typ). exists (jn E c e c' p1 (inv E c' e p2)). assert (dp : ok_tm G (jn E c e c' p1 (inv E c' e p2)) (eqv E c c')) by typ.
  assert (j1 := arrow_join G B x y wG hB dB dx dy c c' e p1 p2 dc dc' de dp1 dp2). fold E W q1 q2 in j1. fold t in j1.
  assert (j2 := phi_two G W wG dW ltac:(solve_last) (ar y c) t (ar y e) t q1 q2 k dac dt dae dt dq1 dq2 dk). fold Y in j2.
  assert (j3 := phi_same G W wG dW ltac:(solve_last) (ar y c) t (ar y e) t q1 k X Y dac dt dae dt dq1 dk dX dY XY).
  assert (j4 := phi_one G W wG dW ltac:(solve_last) (ar y c) t (ar y e) t q1 k q dac dt dae dt dq1 dk dq). fold X0 X in j4.
  assert (dpX := phi_ok G W wG dW ltac:(solve_last) (ar y c) t (ar y e) t q1 k X dac dt dae dt dq1 dk dX). assert (dpY := phi_ok G W wG dW ltac:(solve_last) (ar y c) t (ar y e) t q1 k Y dac dt dae dt dq1 dk dY).
  assert (dA : ok_tm G (arrow_cell B x y c c' (jn E c e c' p1 (inv E c' e p2))) (eqv W (ar y c) t)) by (unfold W, t; apply (arrow_cell_ok cell T rows name_refl); auto).
  assert (dJ : ok_tm G (jn W (ar y c) (ar y e) t q1 (inv W t (ar y e) q2)) (eqv W (ar y c) t)) by typ. pose proof (s_trans G W wG ltac:(solve_last) (ar y c) t) as tr. pose proof (s_sym G W wG ltac:(solve_last) (ar y c) t) as sy.
  destruct (tr _ _ _ dac dt dA dJ dq j1 (tr _ _ _ dac dt dJ dpY dq (sy _ _ dac dt dpY dJ j2) (tr _ _ _ dac dt dpY dpX dq (sy _ _ dac dt dpX dpY j3) j4))) as [z dz].
  exists z. split; [exact dp|exact dz].
Qed.
(* So any two elements (c, h) and (c′, h′) of Inv(t) are joined, by p : c ≡ c′ and a cell
   between h moved along the image of p, which is |p|⁻¹ ; h, and h′ *)
Theorem inverse_property y t c h c' h' : ok_tm G y B -> ok_tm G t (arr B x y) -> ok_tm G c (eqv B x y) -> ok_tm G h (eqv (arr B x y) (ar y c) t) -> ok_tm G c' (eqv B x y) -> ok_tm G h' (eqv (arr B x y) (ar y c') t) ->
  { p & { k & ok_tm G p (eqv (eqv B x y) c c') * ok_tm G k (eqv (eqv (arr B x y) (ar y c') t) (div (arr B x y) (ar y c) (ar y c') t (arrow_cell B x y c c' p) h) h') }%type }.
Proof.
  intros dy dt dc dh dc' dh'. set (W := arr B x y) in *. assert (dW : ok_ty G W) by (unfold W; typ). assert (da : ok_tm G (ar y c) W) by (unfold W; typ). assert (da' : ok_tm G (ar y c') W) by (unfold W; typ).
  destruct (divide G W (ar y c) (ar y c') t h h' wG dW ltac:(solve_last) da da' dt dh dh') as [q [k [dq dk]]]. destruct (arrow_cell_onto y c c' q dy dc dc' dq) as [p [k1 [dp dk1]]]. fold W in dk1.
  assert (dA : ok_tm G (arrow_cell B x y c c' p) (eqv W (ar y c) (ar y c'))) by (unfold W; apply (arrow_cell_ok cell T rows name_refl); auto).
  destruct (s_trans G W wG ltac:(solve_last) (ar y c') t (div W (ar y c) (ar y c') t (arrow_cell B x y c c' p) h) (div W (ar y c) (ar y c') t q h) h') as [z dz]; [auto..|typ|typ|auto| |now exists k|].
  - apply (cong_div G W wG dW ltac:(solve_last) (ar y c) (ar y c') t); auto; [now exists k1|]. apply (s_refl G W wG ltac:(solve_last) (ar y c) t); auto.
  - exists p, z. split; [exact dp|exact dz].
Qed.
End Property.
End Every.
