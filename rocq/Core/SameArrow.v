(* Two cells c, c′ : a ≡_B b with a cell |c| ≡ |c′| between their arrows are joined
   (spec chapter 3 §3.3, Lemma E of notes/invertible-cells-by-coherence.md). B is
   any type of cells that arrows live over, in any context.

   An inverse on each side of |c′| is given to (eqv). Every c with |c| ≡ |c′| is
   joined to the result, corrected by the loop that (eqv) gives at the identity.
   This is by contracting c and then the cell |c| ≡ t, with the inverses of t as
   later variables. What is left is a left inverse and a right inverse of the
   identity, and each is joined to the identity by the unit laws. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.InductionEvery Core.ContractLater Core.ArrowLaws.
Import ListNotations.

Section Joined.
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

(* M has everything that G has, and σ leaves it alone. *)
Definition above (G M : Ctx K) : Type := ok_ctx M * (forall t A, ok_tm G t A -> ok_tm M t A) * (forall A, ok_ty G A -> ok_ty M A).
Definition fixes (G : Ctx K) (s : Sub K) : Type := (forall t A, ok_tm G t A -> subst_tm t s = t) * (forall A, ok_ty G A -> subst_ty A s = A).
Lemma above_here G : ok_ctx G -> above G G. Proof. intros w. repeat split; auto. Qed.
Lemma above_more G M A : above G M -> ok_ty M A -> above G (extend M A).
Proof. intros [[w a] b] d. repeat split; [now constructor|intros; apply wk_tm; auto|intros; apply wk_ty; auto]. Qed.
Lemma above_trans G M N : above G M -> above M N -> above G N.
Proof. intros [[_ a] b] [[w a'] b']. repeat split; auto. Qed.
Lemma fixes_ids G : fixes G (ids (len G)).
Proof. split; intros; apply (subst_ids (len G)). Qed.
Lemma fixes_more G s t : fixes G s -> len G <= sub_len s -> fixes G (sub_extend s t).
Proof.
  intros [a b] le. split; intros x; [intros A d; rewrite (proj1 (proj2 unused)); [now apply (a x A)|]|intros d; rewrite (proj1 unused); [now apply b|]].
  - exact (wider_tm (len G) _ _ le (tm_scope K T _ _ _ d)).
  - exact (wider (len G) _ _ le (ty_scope K T _ _ d)).
Qed.
Lemma fixes_two G y c : fixes G (sub_extend (sub_extend (ids (len G)) y) c).
Proof. repeat apply fixes_more; [apply fixes_ids|..]; cbn [sub_len]; rewrite ids_len; lia. Qed.
Lemma above_motive G U u : ok_ctx G -> ok_ty G U -> ok_tm G u U ->
  above G (motive_ctx G U u) * ok_tm (motive_ctx G U u) (var (len G)) U * ok_tm (motive_ctx G U u) (var (S (len G))) (eqv U u (var (len G))).
Proof.
  intros w dU du. pose proof (motive_ok T G U u w dU du) as wM. unfold motive_ctx in *. inversion wM as [|? ? w1 t1]; subst.
  assert (a1 : above G (extend G U)) by (apply above_more; [now apply above_here|exact dU]). repeat split.
  - exact wM.
  - intros. apply wk_tm; [exact w1|]. now apply a1.
  - intros. apply wk_ty; [exact w1|]. now apply a1.
  - apply wk_tm; [exact w1|apply last_ok].
  - apply (last_ok T (extend G U)).
Qed.

(* Induction for a goal given as a function of y and c *)
Lemma by_ind G U u (F : Tm K -> Tm K -> Ty K) d v c : ok_ctx G -> ok_ty G U -> last_gaps U = true -> ok_tm G u U ->
  (forall M y c, above G M -> ok_tm M y U -> ok_tm M c (eqv U u y) -> ok_ty M (F y c)) -> (forall y c, is_star (F y c) = false) -> (forall y c, last_gaps (F y c) = true) ->
  (forall s y c, fixes G s -> subst_ty (F y c) s = F (subst_tm y s) (subst_tm c s)) ->
  ok_tm G d (F u (refl_ U u)) -> ok_tm G v U -> ok_tm G c (eqv U u v) -> { t & ok_tm G t (F v c) }.
Proof.
  intros w dU lU du typed cells lF natural dd dv dc. destruct (above_motive G U u w dU du) as [[a y] e].
  assert (at_ : forall y' c', subst_ty (F (var (len G)) (var (S (len G)))) (sub_extend (sub_extend (ids (len G)) y') c') = F y' c').
  { intros y' c'. rewrite natural by apply fixes_two. f_equal; cbn [subst_tm sub_lookup sub_len]; rewrite ids_len; decide_eqs; reflexivity. }
  exists (J cell G U u (F (var (len G)) (var (S (len G)))) (ids (len G)) d v c). rewrite <- (at_ v c).
  apply (J_ok cell T rows name_refl); auto; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto; try apply cells.
  - now apply ids_into.
  - unfold at_refl. now rewrite at_.
Qed.

Section Paths.
Context (G : Ctx K) (W : Ty K) (wG : ok_ctx G) (dW : ok_ty G W) (lW : last_gaps W = true).
Lemma refl_here x : ok_tm G x W -> ok_tm G (refl_ W x) (eqv W x x). Proof. intros. now apply (refl_ok cell T rows name_refl). Qed.
Lemma div_here x y z p q : ok_tm G x W -> ok_tm G y W -> ok_tm G z W -> ok_tm G p (eqv W x y) -> ok_tm G q (eqv W x z) -> ok_tm G (div W x y z p q) (eqv W y z).
Proof. intros. now apply (div_ok cell T rows name_refl). Qed.
Lemma eqv_here x y : ok_tm G x W -> ok_tm G y W -> ok_ty G (eqv W x y). Proof. intros. apply eqv_ok; auto. Qed.
Lemma back x y p : ok_tm G x W -> ok_tm G y W -> ok_tm G p (eqv W x y) -> ok_tm G (div W x y x p (refl_ W x)) (eqv W y x).
Proof. intros. apply div_here; auto using refl_here. Qed.
Lemma sym x y : ok_tm G x W -> ok_tm G y W -> { p & ok_tm G p (eqv W x y) } -> { p & ok_tm G p (eqv W y x) }.
Proof. intros dx dy [p dp]. exists (div W x y x p (refl_ W x)). now apply back. Qed.
Lemma trans x y z : ok_tm G x W -> ok_tm G y W -> ok_tm G z W -> { p & ok_tm G p (eqv W x y) } -> { p & ok_tm G p (eqv W y z) } -> { p & ok_tm G p (eqv W x z) }.
Proof. intros dx dy dz [p dp] [q dq]. exists (div W y x z (div W x y x p (refl_ W x)) q). apply (div_here y x z); auto. now apply back. Qed.
End Paths.


Ltac typ := repeat first [ assumption | reflexivity | match goal with
  | |- Typing.ok_tm _ _ _ (ArrowLaws.div _ ?W _ _ _ _ _) (eqv ?W _ _) => apply div_here
  | |- Typing.ok_tm _ _ _ (Contract.refl_ _ ?W _) (eqv ?W _ _) => apply refl_here
  | |- Typing.ok_tm _ _ _ (ArrowLaws.idc _ _ _) _ => apply (idc_ok cell T rows name_refl)
  | |- Typing.ok_tm _ _ _ (unit_ _ _) _ => apply (unit_ok T unit_shape)
  | |- Typing.ok_tm _ _ _ (then_ _ _ ?y _ _ _) _ => apply (then_ok T then_shape)
  | |- Typing.ok_tm _ _ _ (right_cell _ _ _ _ _) _ => apply (right_cell_ok cell T rows name_refl then_shape)
  | |- Typing.ok_tm _ _ _ (left_cell _ _ _ _ _) _ => apply (left_cell_ok cell T rows name_refl then_shape)
  | |- Typing.ok_tm _ _ ?M (arrow_of _ ?W _ _ _) _ => apply (arrow_ok cell T rows name_refl); [apply (refl_any cell T rows name_refl M W)|..]
  | |- Typing.ok_tm _ _ _ (ArrowLaws.eqv_at _ _ _ _ _ _ _ _ _) _ => apply (eqv_of_ok cell T rows name_refl unit_shape then_shape)
  | |- Typing.ok_ty _ _ _ (eqv _ _ _) => apply eqv_ok
  | |- Typing.ok_ty _ _ _ (arr _ _ _) => apply arr_ok
  | a : above ?G ?M, d : Typing.ok_tm _ _ ?G ?t ?A |- Typing.ok_tm _ _ ?M ?t ?A => exact (snd (fst a) t A d)
  | a : above ?G ?M, d : Typing.ok_ty _ _ ?G ?A |- Typing.ok_ty _ _ ?M ?A => exact (snd a A d)
  | a : above _ ?M |- Typing.ok_ctx _ _ ?M => exact (fst (fst a))
  | |- last_gaps _ = true => progress (cbn [last_gaps]; rewrite ?last_subst)
  end ].
(* [push] moves a substitution inside, and drops it from what it leaves alone *)
Ltac push := repeat first [ progress cbn [subst_ty] | match goal with
  | |- context [subst_tm (refl_ ?W ?u) ?s] => rewrite (refl_subst cell W u s) by lists_tac
  | |- context [subst_tm (idc ?W ?u) ?s] => rewrite (idc_subst cell W u s) by lists_tac
  | |- context [subst_tm (unit_ ?W ?u) ?s] => rewrite (unit_subst_any W u s) by lists_tac
  | |- context [subst_tm (then_ ?W ?x ?y ?z ?p ?q) ?s] => rewrite (then_subst_any W x y z p q s) by lists_tac
  | |- context [subst_tm (arrow_of cell ?W ?x ?y ?z) ?s] => rewrite (arrow_subst_any cell W x y z s) by lists_tac
  | |- context [subst_tm (right_cell cell ?W ?x ?y ?z) ?s] => rewrite (right_cell_subst cell W x y z s) by lists_tac
  | |- context [subst_tm (left_cell cell ?W ?x ?y ?z) ?s] => rewrite (left_cell_subst cell W x y z s) by lists_tac
  | |- context [subst_tm (eqv_at ?W ?a ?b ?t ?s ?s' ?l ?r) ?q] => rewrite (eqv_at_subst cell W a b t s s' l r q) by lists_tac
  | dW : Typing.ok_ty _ _ ?G ?W, lW : last_gaps ?W = true |- context [subst_tm (div ?W ?x ?y ?z ?p ?q) ?s] => rewrite (div_subst cell T rows name_refl G W dW lW x y z p q s)
  | f : fixes ?G ?s, d : Typing.ok_tm _ _ ?G ?t ?A |- context [subst_tm ?t ?s] => rewrite (fst f t A d)
  | f : fixes ?G ?s, d : Typing.ok_ty _ _ ?G ?A |- context [subst_ty ?A ?s] => rewrite (snd f A d)
  end ].

Section Loops.
Context (G : Ctx K) (W : Ty K) (wG : ok_ctx G) (dW : ok_ty G W) (lW : last_gaps W = true).
(* refl ≡ p⁻¹ · p *)
Lemma diagonal x y p : ok_tm G x W -> ok_tm G y W -> ok_tm G p (eqv W x y) -> { t & ok_tm G t (eqv (eqv W y y) (refl_ W y) (div W x y y p p)) }.
Proof.
  intros dx dy dp. pose proof (refl_here G W wG dW lW x dx) as r. destruct (sym G (eqv W x x) wG ltac:(typ) lW (div W x x x (refl_ W x) (refl_ W x)) (refl_ W x) ltac:(typ) ltac:(typ)) as [d dd].
  { apply (div_comp cell T rows name_refl G W dW lW x x); typ. }
  apply (by_ind G W x (fun y c => eqv (eqv W y y) (refl_ W y) (div W x y y c c)) d y p); auto.
  - intros. typ.
  - intros s y' c' f. now push.
Qed.
(* From φ : X ≡ Y and n : Z ≡ Y the cell X ≡ Z *)
Definition onto X Y f Z n : Tm K := div W Y X Z (div W X Y X f (refl_ W X)) (div W Z Y Z n (refl_ W Z)).
Lemma onto_ok X Y f Z n : ok_tm G X W -> ok_tm G Y W -> ok_tm G Z W -> ok_tm G f (eqv W X Y) -> ok_tm G n (eqv W Z Y) -> ok_tm G (onto X Y f Z n) (eqv W X Z).
Proof. intros. unfold onto. typ. Qed.
(* Every l : X ≡ Z is of this form. *)
Lemma onto_back X Y f Z l : ok_tm G X W -> ok_tm G Y W -> ok_tm G Z W -> ok_tm G f (eqv W X Y) -> ok_tm G l (eqv W X Z) ->
  { t & ok_tm G t (eqv (eqv W X Z) (onto X Y f Z (div W X Z Y l f)) l) }.
Proof.
  intros dX dY dZ df dl. pose proof (refl_here G W wG dW lW X dX) as r. set (rX := refl_ W X) in *. set (D := div W X X X rX rX).
  assert (dD : ok_tm G D (eqv W X X)) by (unfold D; typ). assert (tX : ok_ty G (eqv W X X)) by typ.
  assert (e : { t & ok_tm G t (eqv (eqv W X X) D rX) }) by (apply (div_comp cell T rows name_refl G W dW lW X X); typ).
  assert (base : { t & ok_tm G t (eqv (eqv W X X) (onto X X rX X D) rX) }).
  { destruct (sym G (eqv W X X) wG tX lW D rX dD r e) as [e' de]. unfold onto. fold rX. fold D.
    assert (b : { t & ok_tm G t (eqv (eqv W X X) (div W X X X rX D) rX) }).
    { apply (trans G (eqv W X X) wG tX lW _ D); auto; [typ|]. apply (div_comp cell T rows name_refl G W dW lW X X); typ. }
    destruct b as [b db]. apply (by_ind G (eqv W X X) rX (fun y _ => eqv (eqv W X X) (div W X X X y (div W X X X y rX)) rX) b D e'); auto.
    - intros. typ.
    - intros s y c f'. unfold rX. now push. }
  destruct base as [b0 d0].
  destruct (by_ind G W X (fun Y f => eqv (eqv W X X) (onto X Y f X (div W X X Y rX f)) rX) b0 Y f) as [b1 d1]; auto.
  { intros. unfold onto, rX. typ. }
  { intros s y c f'. unfold onto, rX. now push. }
  apply (by_ind G W X (fun Z l => eqv (eqv W X Z) (onto X Y f Z (div W X Z Y l f)) l) b1 Z l); auto.
  - intros. unfold onto. typ.
  - intros s y c f'. unfold onto. now push.
Qed.
End Loops.

(* Let g s ≡ s for every s : U. Then a pair of s and l : g s ≡ z is joined to one
   standard pair at z: a goal about pairs follows from the goal there. *)
Lemma settle G U z (g f : Tm K -> Tm K) (C : Tm K -> Tm K -> Ty K) : ok_ctx G -> ok_ty G U -> last_gaps U = true -> ok_tm G z U ->
  (forall M s, above G M -> ok_tm M s U -> ok_tm M (g s) U) -> (forall M s, above G M -> ok_tm M s U -> ok_tm M (f s) (eqv U (g s) s)) ->
  (forall M s l, above G M -> ok_tm M s U -> ok_tm M l (eqv U (g s) z) -> ok_ty M (C s l)) -> (forall s l, is_star (C s l) = false) -> (forall s l, last_gaps (C s l) = true) ->
  (forall q s, fixes G q -> subst_tm (g s) q = g (subst_tm s q)) -> (forall q s, fixes G q -> subst_tm (f s) q = f (subst_tm s q)) ->
  (forall q s l, fixes G q -> subst_ty (C s l) q = C (subst_tm s q) (subst_tm l q)) ->
  { d & ok_tm G d (C z (onto U (g z) z (f z) z (refl_ U z))) } -> forall s l, ok_tm G s U -> ok_tm G l (eqv U (g s) z) -> { t & ok_tm G t (C s l) }.
Proof.
  intros wG dU lU dz tg tf tC cells lC ng nf nC [d dd] s l ds dl. pose proof (above_here G wG) as here.
  assert (dgs := tg G s here ds). assert (dfs := tf G s here ds). assert (dm : ok_tm G (div U (g s) z s l (f s)) (eqv U z s)) by typ.
  destruct (by_ind G U z (fun s m => C s (onto U (g s) s (f s) z m)) d s (div U (g s) z s l (f s)) wG dU lU dz) as [d1 e1]; auto.
  { intros M y c a dy dc. apply tC; auto. pose proof (tg M y a dy). pose proof (tf M y a dy). apply (onto_ok M U); typ. }
  { intros q y c fq. rewrite nC by exact fq. unfold onto. push. now rewrite ng, nf by exact fq. }
  destruct (onto_back G U wG dU lU (g s) s (f s) z l dgs ds dz dfs dl) as [p dp].
  assert (dL : ok_tm G (onto U (g s) s (f s) z (div U (g s) z s l (f s))) (eqv U (g s) z)) by (apply (onto_ok G U); typ).
  apply (by_ind G (eqv U (g s) z) (onto U (g s) s (f s) z (div U (g s) z s l (f s))) (fun l _ => C s l) d1 l p); auto; [typ| |].
  - intros M y c a dy dc. apply tC; auto. typ.
  - intros q y c fq. rewrite nC by exact fq. now push.
Qed.

Section Identity.
Context (G : Ctx K) (B : Ty K) (x : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B).
Let lB : last_gaps B = true := all_last B (arrows_below T G B hB dB).
Local Notation w := (idc B x). Local Notation one := (unit_ B x). Local Notation U := (arr B x x).
Let lU : last_gaps U = true := lB.
Definition l_one : Tm K := onto U (then_ B x x x one w) one (right_cell cell B x x one) one (refl_ U one).
Definition r_one : Tm K := onto U (then_ B x x x w one) one (left_cell cell B x x one) one (refl_ U one).
(* (eqv) at the identity: a loop, not visibly refl *)
Definition loop : Tm K := eqv_at B x x w one one l_one r_one.
Lemma U_ok : ok_ty G U. Proof. typ. Qed.
Lemma l_one_ok : ok_tm G l_one (eqv U (then_ B x x x one w) one).
Proof. pose proof U_ok. unfold l_one. apply (onto_ok G U); typ. Qed.
Lemma r_one_ok : ok_tm G r_one (eqv U (then_ B x x x w one) one).
Proof. pose proof U_ok. unfold r_one. apply (onto_ok G U); typ. Qed.
Lemma loop_ok : ok_tm G loop (eqv B x x).
Proof. pose proof l_one_ok. pose proof r_one_ok. unfold loop. typ. Qed.
(* Any inverses of the identity give refl, up to the loop. *)
Theorem at_identity s s' l r : ok_tm G s U -> ok_tm G s' U -> ok_tm G l (eqv U (then_ B x x x s w) one) -> ok_tm G r (eqv U (then_ B x x x w s') one) ->
  { t & ok_tm G t (eqv (eqv B x x) (refl_ B x) (div B x x x loop (eqv_at B x x w s s' l r))) }.
Proof.
  intros ds ds' dl dr. pose proof loop_ok as dp. pose proof U_ok as dU. pose proof l_one_ok as dl1.
  apply (settle G U one (fun s => then_ B x x x s w) (fun s => right_cell cell B x x s) (fun s l => eqv (eqv B x x) (refl_ B x) (div B x x x loop (eqv_at B x x w s s' l r)))); auto; try (intros; typ; fail); try (intros; exact lB).
  1-3: intros; unfold loop, l_one, r_one, onto; now push.
  fold l_one. apply (settle G U one (fun s => then_ B x x x w s) (fun s => left_cell cell B x x s) (fun s' r => eqv (eqv B x x) (refl_ B x) (div B x x x loop (eqv_at B x x w one s' l_one r)))); auto; try (intros; typ; fail); try (intros; exact lB).
  1-3: intros; unfold loop, l_one, r_one, onto; now push.
  fold r_one. fold loop. apply (diagonal G B wG dB lB x x loop); auto.
Qed.
End Identity.

(* The same at any arrow t that is joined to the identity, and then for any c with
   an arrow t that has an inverse on each side: the inverses are later variables. *)
Lemma grow G M A : above G M -> ok_ty M A -> above G (extend M A) * above M (extend M A) * ok_tm (extend M A) (var (len M)) A.
Proof. intros a d. exact (above_more G M A a d, above_more M M A (above_here M (fst (fst a))) d, last_ok T M A). Qed.
Lemma above_later G U u zs : ok_ctx G -> ok_ty G U -> ok_tm G u U -> last_gaps U = true -> ok_ctx (later_ctx G U u zs) -> above G (later_base cell G U u zs).
Proof.
  intros wG dU du lU. induction zs as [|A zs IH]; intros w; [now apply above_here|]. pose proof (fst (later_kap_ok cell T rows name_refl G U u wG dU du lU _ w)) as wb. cbn [later_base] in *.
  inversion w; subst. inversion wb; subst. apply above_more; auto.
Qed.
Lemma fixes_kap G U u zs : fixes G (later_kap cell G U u zs).
Proof. induction zs as [|A zs IH]; cbn [later_kap]; [apply fixes_two|]. apply fixes_more; [exact IH|]. rewrite later_kap_len, later_len. lia. Qed.
Ltac look := cbn [subst_tm sub_lookup sub_len]; rewrite ?ids_len; decide_eqs.
Section Moved.
Context (G : Ctx K) (B : Ty K) (x : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B).
Let lB : last_gaps B = true := all_last B (arrows_below T G B hB dB).
Local Notation w := (idc B x). Local Notation U := (arr B x x). Local Notation n := (len G). Local Notation e1 := (loop B x).
Let lU : last_gaps U = true := lB.
Local Notation v0 := (var (K := K) n). Local Notation v1 := (var (K := K) (S n)). Local Notation v2 := (var (K := K) (S (S n))). Local Notation v3 := (var (K := K) (S (S (S n)))).
Local Notation v4 := (var (K := K) (S (S (S (S n))))). Local Notation v5 := (var (K := K) (S (S (S (S (S n)))))). Local Notation v6 := (var (K := K) (S (S (S (S (S (S n))))))). Local Notation v7 := (var (K := K) (S (S (S (S (S (S (S n)))))))).
Lemma loop_subst q : fixes G q -> subst_tm e1 q = e1.
Proof. intros f. pose proof (U_ok G B x wG hB dx) as dU. unfold loop, l_one, r_one, onto. now push. Qed.
(* over t : x → x, w ≡ t, s, s′, l, r *)
Definition inverses_at_t : list (Ty K) :=
  [eqv U (then_ B x x x v0 v3) (unit_ B x); eqv U (then_ B x x x v2 v0) (unit_ B x); U; U].
Definition goal_at_t : Ty K := eqv (eqv B x x) (refl_ B x) (div B x x x e1 (eqv_at B x x v0 v2 v3 v4 v5)).
Lemma ctx_at_t : ok_ctx (later_ctx G U w inverses_at_t) * ok_ty (later_ctx G U w inverses_at_t) goal_at_t.
Proof.
  pose proof (U_ok G B x wG hB dx) as dU. pose proof (loop_ok G B x wG hB dB dx) as dl. assert (dw : ok_tm G w U) by typ.
  destruct (above_motive G U w wG dU dw) as [[a0 y0] y1]. cbn [later_ctx inverses_at_t]. set (M0 := motive_ctx G U w) in *.
  destruct (grow G M0 U a0 (snd a0 _ dU)) as [[a1 b1] y2]. set (M1 := extend M0 U) in *. change (len M0) with (S (S n)) in y2.
  destruct (grow G M1 U a1 (snd a1 _ dU)) as [[a2 b2] y3]. set (M2 := extend M1 U) in *. change (len M1) with (S (S (S n))) in y3.
  pose proof (snd (fst b1) _ _ y0) as z0. pose proof (snd (fst b2) _ _ z0) as z0'. pose proof (snd (fst b2) _ _ y2) as z2.
  assert (t3 : ok_ty M2 (eqv U (then_ B x x x v2 v0) (unit_ B x))) by typ.
  destruct (grow G M2 _ a2 t3) as [[a3 b3] y4]. set (M3 := extend M2 _) in *. change (len M2) with (S (S (S (S n)))) in y4.
  pose proof (snd (fst b3) _ _ z0') as u0. pose proof (snd (fst b3) _ _ z2) as u2. pose proof (snd (fst b3) _ _ y3) as u3.
  assert (t4 : ok_ty M3 (eqv U (then_ B x x x v0 v3) (unit_ B x))) by typ.
  destruct (grow G M3 _ a3 t4) as [[a4 b4] y5]. set (M4 := extend M3 _) in *. change (len M3) with (S (S (S (S (S n))))) in y5.
  pose proof (snd (fst b4) _ _ u0) as r0. pose proof (snd (fst b4) _ _ u2) as r2. pose proof (snd (fst b4) _ _ u3) as r3. pose proof (snd (fst b4) _ _ y4) as r4.
  split; [exact (fst (fst a4))|]. unfold goal_at_t. typ.
Qed.
Theorem at_t t h s s' l r : ok_tm G t U -> ok_tm G h (eqv U w t) -> ok_tm G s U -> ok_tm G s' U -> ok_tm G l (eqv U (then_ B x x x s t) (unit_ B x)) -> ok_tm G r (eqv U (then_ B x x x t s') (unit_ B x)) ->
  { p & ok_tm G p (eqv (eqv B x x) (refl_ B x) (div B x x x e1 (eqv_at B x x t s s' l r))) }.
Proof.
  intros dt dh ds ds' dl dr. pose proof (U_ok G B x wG hB dx) as dU. assert (dw : ok_tm G w U) by typ. destruct ctx_at_t as [wD dA].
  destruct (later_kap_ok cell T rows name_refl G U w wG dU dw lU _ wD) as [wb k]. pose proof (above_later G U w _ wG dU dw lU wD) as ab. pose proof (fixes_kap G U w inverses_at_t) as f. set (N := later_base cell G U w inverses_at_t) in *. set (q := later_kap cell G U w inverses_at_t) in *.
  assert (e0 : subst_tm v0 q = w) by (unfold q, inverses_at_t; cbn [later_kap]; unfold start; now look).
  assert (moved : forall i A, lookup (later_ctx G U w inverses_at_t) i = Some A -> ok_tm N (subst_tm (var i) q) (subst_ty A q)) by (intros i A e; apply (tm_subst K T _ _ _ k (ctx_scope K T _ wD)); now constructor).
  pose proof (moved (S (S n)) U ltac:(cbn [lookup later_ctx inverses_at_t motive_ctx len]; decide_eqs; reflexivity)) as d2.
  pose proof (moved (S (S (S n))) U ltac:(cbn [lookup later_ctx inverses_at_t motive_ctx len]; decide_eqs; reflexivity)) as d3.
  pose proof (moved (S (S (S (S n)))) _ ltac:(cbn [lookup later_ctx inverses_at_t motive_ctx len]; decide_eqs; reflexivity)) as d4.
  pose proof (moved (S (S (S (S (S n))))) _ ltac:(cbn [lookup later_ctx inverses_at_t motive_ctx len]; decide_eqs; reflexivity)) as d5. clear moved.
  assert (eU : subst_ty U q = U) by now push. rewrite eU in d2, d3.
  revert d4 d5. push. rewrite e0. intros d4 d5.
  destruct (at_identity N B x wb hB (snd ab _ dB) (snd (fst ab) _ _ dx) _ _ _ _ d2 d3 d4 d5) as [d dd].
  assert (eA : subst_ty goal_at_t q = eqv (eqv B x x) (refl_ B x) (div B x x x e1 (eqv_at B x x w (subst_tm v2 q) (subst_tm v3 q) (subst_tm v4 q) (subst_tm v5 q)))).
  { unfold goal_at_t. push. now rewrite loop_subst, e0 by exact f. }
  rewrite <- eA in dd.
  pose proof (later_ok cell T rows name_refl G U w wG dU dw lU inverses_at_t goal_at_t d wD eq_refl dA lB dd G) as result.
  assert (f2 := fixes_two G t h). assert (f3 := fixes_more G _ s f2 ltac:(cbn [sub_len]; rewrite ids_len; lia)). assert (f4 := fixes_more G _ s' f3 ltac:(cbn [sub_len]; rewrite ids_len; lia)).
  assert (f5 := fixes_more G _ l f4 ltac:(cbn [sub_len]; rewrite ids_len; lia)). assert (f6 := fixes_more G _ r f5 ltac:(cbn [sub_len]; rewrite ids_len; lia)).
  specialize (result (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (ids n) t) h) s) s') l) r)).
  assert (eB : subst_ty goal_at_t (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (ids n) t) h) s) s') l) r) = eqv (eqv B x x) (refl_ B x) (div B x x x e1 (eqv_at B x x t s s' l r))).
  { unfold goal_at_t. push. rewrite loop_subst by exact f6. now look. }
  rewrite eB in result. apply result. cbn [later_ctx inverses_at_t].
  assert (base : ok_sub G (sub_extend (sub_extend (ids n) t) h) (motive_ctx G U w)).
  { apply motive_sub; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto. now apply ids_into. }
  constructor; [constructor; [constructor; [constructor; [exact base|]|]|]|]; push; try assumption; look; assumption.
Qed.
(* over y, c : x ≡ y, t : x → y, |c| ≡ t, s, s′, l, r *)
Definition inverses_at_c : list (Ty K) :=
  [eqv U (then_ B x v0 x v2 v5) (unit_ B x); eqv (arr B v0 v0) (then_ B v0 x v0 v4 v2) (unit_ B v0); arr B v0 x; arr B v0 x; eqv (arr B x v0) (arrow_of cell B x v0 v1) v2; arr B x v0].
Definition goal_at_c : Ty K := eqv (eqv B x v0) v1 (div B x x v0 e1 (eqv_at B x v0 v2 v4 v5 v6 v7)).
Lemma ctx_at_c : ok_ctx (later_ctx G B x inverses_at_c) * ok_ty (later_ctx G B x inverses_at_c) goal_at_c.
Proof.
  pose proof (loop_ok G B x wG hB dB dx) as dl.
  destruct (above_motive G B x wG dB dx) as [[a0 y0] y1]. cbn [later_ctx inverses_at_c]. set (M0 := motive_ctx G B x) in *.
  assert (t0 : ok_ty M0 (arr B x v0)) by typ.
  destruct (grow G M0 _ a0 t0) as [[a1 b1] y2]. set (M1 := extend M0 _) in *. change (len M0) with (S (S n)) in y2.
  pose proof (snd (fst b1) _ _ y0) as p0. pose proof (snd (fst b1) _ _ y1) as p1. clear y0 y1 b1.
  assert (t1 : ok_ty M1 (eqv (arr B x v0) (arrow_of cell B x v0 v1) v2)) by typ.
  destruct (grow G M1 _ a1 t1) as [[a2 b2] y3]. set (M2 := extend M1 _) in *. change (len M1) with (S (S (S n))) in y3.
  pose proof (snd (fst b2) _ _ p0) as q0. pose proof (snd (fst b2) _ _ p1) as q1. pose proof (snd (fst b2) _ _ y2) as q2. clear p0 p1 y2 b2 a0 a1.
  assert (t2 : ok_ty M2 (arr B v0 x)) by typ.
  destruct (grow G M2 _ a2 t2) as [[a3 b3] y4]. set (M3 := extend M2 _) in *. change (len M2) with (S (S (S (S n)))) in y4.
  pose proof (snd (fst b3) _ _ q0) as r0. pose proof (snd (fst b3) _ _ q1) as r1. pose proof (snd (fst b3) _ _ q2) as r2. clear q0 q1 q2 b3 a2 y3.
  assert (t3 : ok_ty M3 (arr B v0 x)) by typ.
  destruct (grow G M3 _ a3 t3) as [[a4 b4] y5]. set (M4 := extend M3 _) in *. change (len M3) with (S (S (S (S (S n))))) in y5.
  pose proof (snd (fst b4) _ _ r0) as s0. pose proof (snd (fst b4) _ _ r1) as s1. pose proof (snd (fst b4) _ _ r2) as s2. pose proof (snd (fst b4) _ _ y4) as s4. clear r0 r1 r2 y4 b4 a3.
  assert (t4 : ok_ty M4 (eqv (arr B v0 v0) (then_ B v0 x v0 v4 v2) (unit_ B v0))) by typ.
  destruct (grow G M4 _ a4 t4) as [[a5 b5] y6]. set (M5 := extend M4 _) in *. change (len M4) with (S (S (S (S (S (S n)))))) in y6.
  pose proof (snd (fst b5) _ _ s0) as u0. pose proof (snd (fst b5) _ _ s1) as u1. pose proof (snd (fst b5) _ _ s2) as u2. pose proof (snd (fst b5) _ _ s4) as u4. pose proof (snd (fst b5) _ _ y5) as u5. clear s0 s1 s2 s4 y5 b5 a4.
  assert (t5 : ok_ty M5 (eqv U (then_ B x v0 x v2 v5) (unit_ B x))) by typ.
  destruct (grow G M5 _ a5 t5) as [[a6 b6] y7]. set (M6 := extend M5 _) in *. change (len M5) with (S (S (S (S (S (S (S n))))))) in y7.
  pose proof (snd (fst b6) _ _ u0) as w0. pose proof (snd (fst b6) _ _ u1) as w1. pose proof (snd (fst b6) _ _ u2) as w2. pose proof (snd (fst b6) _ _ u4) as w4. pose proof (snd (fst b6) _ _ u5) as w5. pose proof (snd (fst b6) _ _ y6) as w6. clear u0 u1 u2 u4 u5 y6 b6 a5.
  split; [exact (fst (fst a6))|]. unfold goal_at_c. typ.
Qed.
End Moved.

Section Any.
Context (G : Ctx K) (B : Ty K) (x : Tm K) (wG : ok_ctx G) (hB : has_arrows B = true) (dB : ok_ty G B) (dx : ok_tm G x B).
Let lB : last_gaps B = true := all_last B (arrows_below T G B hB dB).
Local Notation n := (len G). Local Notation e1 := (loop B x). Local Notation v i := (var (K := K) i).
(* c is (eqv) at any t with |c| ≡ t and an inverse on each side, up to the loop. *)
Theorem from_arrow y c t h s s' l r : ok_tm G y B -> ok_tm G c (eqv B x y) -> ok_tm G t (arr B x y) -> ok_tm G h (eqv (arr B x y) (arrow_of cell B x y c) t) ->
  ok_tm G s (arr B y x) -> ok_tm G s' (arr B y x) -> ok_tm G l (eqv (arr B y y) (then_ B y x y s t) (unit_ B y)) -> ok_tm G r (eqv (arr B x x) (then_ B x y x t s') (unit_ B x)) ->
  { p & ok_tm G p (eqv (eqv B x y) c (div B x x y e1 (eqv_at B x y t s s' l r))) }.
Proof.
  intros dy dc dt dh ds ds' dl dr. destruct (ctx_at_c G B x wG hB dB dx) as [wD dA]. set (zs := inverses_at_c G B x) in *.
  destruct (later_kap_ok cell T rows name_refl G B x wG dB dx lB _ wD) as [wb k]. pose proof (above_later G B x _ wG dB dx lB wD) as ab. pose proof (fixes_kap G B x zs) as f. set (N := later_base cell G B x zs) in *. set (q := later_kap cell G B x zs) in *.
  assert (e0 : subst_tm (v n) q = x) by (unfold q, zs, inverses_at_c; cbn [later_kap]; unfold start; now look).
  assert (e2 : subst_tm (v (S n)) q = refl_ B x) by (unfold q, zs, inverses_at_c; cbn [later_kap]; unfold start; now look).
  assert (moved : forall i A, lookup (later_ctx G B x zs) i = Some A -> ok_tm N (subst_tm (var i) q) (subst_ty A q)) by (intros i A e; apply (tm_subst K T _ _ _ k (ctx_scope K T _ wD)); now constructor).
  pose proof (moved (S (S n)) _ ltac:(cbn [lookup later_ctx zs inverses_at_c motive_ctx len]; decide_eqs; reflexivity)) as d2.
  pose proof (moved (S (S (S n))) _ ltac:(cbn [lookup later_ctx zs inverses_at_c motive_ctx len]; decide_eqs; reflexivity)) as d3.
  pose proof (moved (S (S (S (S n)))) _ ltac:(cbn [lookup later_ctx zs inverses_at_c motive_ctx len]; decide_eqs; reflexivity)) as d4.
  pose proof (moved (S (S (S (S (S n))))) _ ltac:(cbn [lookup later_ctx zs inverses_at_c motive_ctx len]; decide_eqs; reflexivity)) as d5.
  pose proof (moved (S (S (S (S (S (S n)))))) _ ltac:(cbn [lookup later_ctx zs inverses_at_c motive_ctx len]; decide_eqs; reflexivity)) as d6.
  pose proof (moved (S (S (S (S (S (S (S n))))))) _ ltac:(cbn [lookup later_ctx zs inverses_at_c motive_ctx len]; decide_eqs; reflexivity)) as d7. clear moved.
  revert d2 d3 d4 d5 d6 d7. push. rewrite e0, e2. intros d2 d3 d4 d5 d6 d7. fold (idc B x) in d3.
  destruct (at_t N B x wb hB (snd ab _ dB) (snd (fst ab) _ _ dx) _ _ _ _ _ _ d2 d3 d4 d5 d6 d7) as [d dd].
  assert (eA : subst_ty (goal_at_c G B x) q = eqv (eqv B x x) (refl_ B x) (div B x x x e1 (eqv_at B x x (subst_tm (v (S (S n))) q) (subst_tm (v (S (S (S (S n))))) q) (subst_tm (v (S (S (S (S (S n)))))) q) (subst_tm (v (S (S (S (S (S (S n))))))) q) (subst_tm (v (S (S (S (S (S (S (S n)))))))) q)))).
  { unfold goal_at_c. push. now rewrite (loop_subst G B x wG hB dB dx), e0, e2 by exact f. }
  rewrite <- eA in dd.
  pose proof (later_ok cell T rows name_refl G B x wG dB dx lB zs (goal_at_c G B x) d wD eq_refl dA lB dd G) as result.
  assert (f1 := fixes_two G y c). assert (f2 := fixes_more G _ t f1 ltac:(cbn [sub_len]; rewrite ids_len; lia)). assert (f3 := fixes_more G _ h f2 ltac:(cbn [sub_len]; rewrite ids_len; lia)). assert (f4 := fixes_more G _ s f3 ltac:(cbn [sub_len]; rewrite ids_len; lia)). assert (f5 := fixes_more G _ s' f4 ltac:(cbn [sub_len]; rewrite ids_len; lia)).
  assert (f6 := fixes_more G _ l f5 ltac:(cbn [sub_len]; rewrite ids_len; lia)). assert (f7 := fixes_more G _ r f6 ltac:(cbn [sub_len]; rewrite ids_len; lia)).
  set (args := sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (ids n) y) c) t) h) s) s') l) r) in *.
  assert (eB : subst_ty (goal_at_c G B x) args = eqv (eqv B x y) c (div B x x y e1 (eqv_at B x y t s s' l r))).
  { unfold goal_at_c. push. rewrite (loop_subst G B x wG hB dB dx) by exact f7. unfold args. now look. }
  rewrite <- eB. apply result. unfold zs, inverses_at_c, args. cbn [later_ctx].
  assert (base : ok_sub G (sub_extend (sub_extend (ids n) y) c) (motive_ctx G B x)).
  { apply motive_sub; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto. now apply ids_into. }
  constructor; [constructor; [constructor; [constructor; [constructor; [constructor; [exact base|]|]|]|]|]|]; push; try assumption; look; assumption.
Qed.
(* |c| has an inverse on each side: the arrow of c⁻¹. *)
Definition inverse_arrow (y c : Tm K) : Tm K := arrow_of cell B y x (div B x y x c (refl_ B x)).
Lemma id_inverse : { t & ok_tm G t (eqv (arr B x x) (inverse_arrow x (refl_ B x)) (unit_ B x)) }.
Proof.
  assert (dr := refl_here G B wG dB lB x dx). set (D := div B x x x (refl_ B x) (refl_ B x)). assert (dD : ok_tm G D (eqv B x x)) by (unfold D; typ).
  assert (dE : ok_ty G (eqv B x x)) by typ. assert (dU : ok_ty G (arr B x x)) by typ.
  destruct (sym G (eqv B x x) wG dE lB D (refl_ B x) dD dr ltac:(apply (div_comp cell T rows name_refl G B dB lB x x); typ)) as [e de].
  destruct (one_cell cell T rows name_refl unit_shape G B hB dB x dx) as [o do].
  apply (by_ind G (eqv B x x) (refl_ B x) (fun d _ => eqv (arr B x x) (arrow_of cell B x x d) (unit_ B x)) o D e); auto.
  - intros. typ.
  - intros q d c f. now push.
Qed.
Lemma arrow_inverse y c : ok_tm G y B -> ok_tm G c (eqv B x y) ->
  { l & ok_tm G l (eqv (arr B y y) (then_ B y x y (inverse_arrow y c) (arrow_of cell B x y c)) (unit_ B y)) } *
  { r & ok_tm G r (eqv (arr B x x) (then_ B x y x (arrow_of cell B x y c) (inverse_arrow y c)) (unit_ B x)) }.
Proof.
  intros dy dc. assert (dU : ok_ty G (arr B x x)) by typ. destruct id_inverse as [o do].
  assert (di : ok_tm G (inverse_arrow x (refl_ B x)) (arr B x x)) by (unfold inverse_arrow; typ).
  assert (dw : ok_tm G (idc B x) (arr B x x)) by typ. assert (d1 : ok_tm G (unit_ B x) (arr B x x)) by typ. split.
  - assert (b : { d & ok_tm G d (eqv (arr B x x) (then_ B x x x (inverse_arrow x (refl_ B x)) (idc B x)) (unit_ B x)) }).
    { apply (trans G (arr B x x) wG dU lB _ (inverse_arrow x (refl_ B x))); auto; [typ| |now exists o]. eexists. apply (right_cell_ok cell T rows name_refl then_shape); auto. }
    destruct b as [d dd]. apply (by_ind G B x (fun y c => eqv (arr B y y) (then_ B y x y (inverse_arrow y c) (arrow_of cell B x y c)) (unit_ B y)) d y c); auto.
    + intros. unfold inverse_arrow. typ.
    + intros q y' c' f. unfold inverse_arrow. now push.
  - assert (b : { d & ok_tm G d (eqv (arr B x x) (then_ B x x x (idc B x) (inverse_arrow x (refl_ B x))) (unit_ B x)) }).
    { apply (trans G (arr B x x) wG dU lB _ (inverse_arrow x (refl_ B x))); auto; [typ| |now exists o]. eexists. apply (left_cell_ok cell T rows name_refl then_shape); auto. }
    destruct b as [d dd]. apply (by_ind G B x (fun y c => eqv (arr B x x) (then_ B x y x (arrow_of cell B x y c) (inverse_arrow y c)) (unit_ B x)) d y c); auto.
    + intros. unfold inverse_arrow. typ.
    + intros q y' c' f. unfold inverse_arrow. now push.
Qed.
(* Invert an arrow given a mark and a comparison with its arrow reading. *)
Theorem arrow_inverse_at y c t h :
  ok_tm G y B -> ok_tm G c (eqv B x y) -> ok_tm G t (arr B x y) ->
  ok_tm G h (eqv (arr B x y) (arrow_of cell B x y c) t) ->
  (ok_tm G (inverse_arrow y c) (arr B y x) *
   { l & ok_tm G l (eqv (arr B y y) (then_ B y x y (inverse_arrow y c) t) (unit_ B y)) } *
   { r & ok_tm G r (eqv (arr B x x) (then_ B x y x t (inverse_arrow y c)) (unit_ B x)) })%type.
Proof.
  intros dy dc dt dh.
  assert (dU : ok_ty G (arr B x y)) by typ.
  assert (da : ok_tm G (arrow_of cell B x y c) (arr B x y)) by typ.
  assert (di : ok_tm G (inverse_arrow y c) (arr B y x)) by (unfold inverse_arrow; typ).
  destruct (arrow_inverse y c dy dc) as [[l dl] [r dr]].
  split; [split; [exact di|]|].
  - apply (by_ind G (arr B x y) (arrow_of cell B x y c)
      (fun t _ => eqv (arr B y y) (then_ B y x y (inverse_arrow y c) t) (unit_ B y)) l t h); auto.
    + intros. typ.
    + intros s z p f. now push.
  - apply (by_ind G (arr B x y) (arrow_of cell B x y c)
      (fun t _ => eqv (arr B x x) (then_ B x y x t (inverse_arrow y c)) (unit_ B x)) r t h); auto.
    + intros. typ.
    + intros s z p f. now push.
Qed.

(* Two cells with the same arrow, up to a cell, are the same up to a cell. *)
Theorem same_arrow y c c' h : ok_tm G y B -> ok_tm G c (eqv B x y) -> ok_tm G c' (eqv B x y) ->
  ok_tm G h (eqv (arr B x y) (arrow_of cell B x y c) (arrow_of cell B x y c')) -> { p & ok_tm G p (eqv (eqv B x y) c c') }.
Proof.
  intros dy dc dc' dh. destruct (arrow_inverse y c' dy dc') as [[l dl] [r dr]].
  assert (dt : ok_tm G (arrow_of cell B x y c') (arr B x y)) by typ. assert (ds : ok_tm G (inverse_arrow y c') (arr B y x)) by (unfold inverse_arrow; typ).
  assert (dT : ok_ty G (arr B x y)) by typ. assert (dE : ok_ty G (eqv B x y)) by typ. pose proof (loop_ok G B x wG hB dB dx) as d1.
  pose proof (from_arrow y c _ h _ _ l r dy dc dt dh ds ds dl dr) as one. pose proof (from_arrow y c' _ _ _ _ l r dy dc' dt (refl_here G (arr B x y) wG dT lB _ dt) ds ds dl dr) as two.
  eapply (trans G (eqv B x y) wG dE lB); [exact dc| |exact dc'|exact one|]; [typ|]. apply (sym G (eqv B x y) wG dE lB); [exact dc'|typ|exact two].
Qed.
End Any.
End Joined.
