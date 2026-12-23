(* A calculus for writing cells of type ≡ between composites of maps, each with its ends. These
   are programs that write terms, one coherence of Core/FibData.v's `under` for each step. The
   kernel's table checks the terms where they are used. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Cells Core.Brep Core.StructureNames Core.Telescope Core.FibData.
Import ListNotations.
Section Equations.
Context {K : Type} (cell : coh_name -> K).
Local Notation Tm := (Tm K). Local Notation v := (@var K). Local Notation under := (FibData.under cell).
Record map_ := mp { dom : Tm; cod_ : Tm; tm : Tm }.
Record eq_ := eqn { from : Tm; to : Tm; lhs : Tm; rhs : Tm; pf : Tm }.
Definition eq_ty (e : eq_) : Ty K := eqv (hom (from e) (to e)) (lhs e) (rhs e).
Definition cmp (f g : map_) : map_ := mp (dom f) (cod_ g) (comp (dom f) (cod_ f) (tm f) (cod_ g) (tm g)).
Definition id_ (a : Tm) : map_ := mp a a (unit_ star a).
Definition same (f : map_) : eq_ := eqn (dom f) (cod_ f) (tm f) (tm f) (refl_ cell (hom (dom f) (cod_ f)) (tm f)).
Definition cells : list (Ty K) := [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)].
Definition turn (e : eq_) : eq_ := eqn (from e) (to e) (rhs e) (lhs e) (under cells (ob 0 1) (v 3) (v 2) [from e; to e; lhs e; rhs e; pf e]).
(* e, then e′: the right end of e and the left end of e′ have to be the same term *)
Definition thn (e e' : eq_) : eq_ := eqn (from e) (to e) (lhs e) (rhs e')
  (under [star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5)] (ob 0 1) (v 2) (v 5) [from e; to e; lhs e; rhs e; pf e; rhs e'; pf e']).
Fixpoint path (e : eq_) (es : list eq_) : eq_ := match es with [] => e | e' :: es => path (thn e e') es end.
(* h ; e  and  e ; k *)
Definition pre_ (h : map_) (e : eq_) : eq_ :=
  let c f := comp (dom h) (cod_ h) (tm h) (to e) f in
  eqn (dom h) (to e) (c (lhs e)) (c (rhs e))
    (under [star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] (ob 0 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (comp (v 0) (v 1) (v 2) (v 3) (v 5))
       [dom h; cod_ h; tm h; to e; lhs e; rhs e; pf e]).
Definition post_ (e : eq_) (k : map_) : eq_ :=
  let c f := comp (from e) (to e) f (cod_ k) (tm k) in
  eqn (from e) (cod_ k) (c (lhs e)) (c (rhs e))
    (under (cells ++ [star; ob 1 5]) (ob 0 5) (comp (v 0) (v 1) (v 2) (v 5) (v 6)) (comp (v 0) (v 1) (v 3) (v 5) (v 6)) [from e; to e; lhs e; rhs e; pf e; cod_ k; tm k]).
(* (f ; g) ; h ≡ f ; (g ; h),  1 ; f ≡ f  and  f ; 1 ≡ f *)
Definition assoc (f g h : map_) : eq_ := eqn (dom f) (cod_ h) (tm (cmp (cmp f g) h)) (tm (cmp f (cmp g h)))
  (under [star; star; ob 0 1; star; ob 1 3; star; ob 3 5] (ob 0 5)
     (comp (v 0) (v 3) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (v 5) (v 6)) (comp (v 0) (v 1) (v 2) (v 5) (comp (v 1) (v 3) (v 4) (v 5) (v 6)))
     [dom f; cod_ f; tm f; cod_ g; tm g; cod_ h; tm h]).
Definition one_l (f : map_) : eq_ := eqn (dom f) (cod_ f) (tm (cmp (id_ (dom f)) f)) (tm f)
  (under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 0) (unit_ star (v 0)) (v 1) (v 2)) (v 2) [dom f; cod_ f; tm f]).
Definition one_r (f : map_) : eq_ := eqn (dom f) (cod_ f) (tm (cmp f (id_ (cod_ f)))) (tm f)
  (under [star; star; ob 0 1] (ob 0 1) (comp (v 0) (v 1) (v 2) (v 1) (unit_ star (v 1))) (v 2) [dom f; cod_ f; tm f]).
Definition lhs_m (e : eq_) := mp (from e) (to e) (lhs e).
Definition rhs_m (e : eq_) := mp (from e) (to e) (rhs e).
End Equations.

(* The typing of each step, in the kernel's table. [inst]: a term checked over a context P is
   typed at any arguments. Its two equations are for computation. *)
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Subst Core.CellsTyped Core.Desc Core.DescExamples Core.CocartesianEquiv.
Local Notation v := (@var name).
Section Typed.
Context (D : Ctx name) (wD : ok_ctx name T D).
Local Notation ok_ := (ok_tm name T D).
Definition good (e : eq_ (K := name)) := ok_ (pf e) (eq_ty e).
Definition goodm (f : map_ (K := name)) := (ok_ (dom f) star * ok_ (cod_ f) star * ok_ (tm f) (hom (dom f) (cod_ f)))%type.
Definition args_ok (l : list (Tm name)) (P : list (Ty name)) := ok_sub name T D (subs l) (ctx_of P).
Lemma inst P t A l u B : ck (ctx_of P) t A = true -> args_ok l P -> u = subst_tm t (subs l) -> B = subst_ty A (subs l) -> ok_ u B.
Proof. intros c d -> ->. apply ck_sound in c as [w c]. exact (Kernel.kernel_subst _ _ (ctx_of P) D _ _ _ w d c). Qed.
Lemma args_nil : args_ok [] []. Proof. constructor. Qed.
Lemma args_snoc l P t A : args_ok l P -> ok_ t (subst_ty A (subs l)) -> args_ok (l ++ [t]) (P ++ [A]).
Proof. intros a b. unfold args_ok, subs, ctx_of. rewrite !fold_left_app. now constructor. Qed.
Lemma good_ends e : good e -> goodm (lhs_m e) * goodm (rhs_m e).
Proof.
  intros g. pose proof (typed_type name T _ _ _ wD g) as t. unfold eq_ty, hom in t. inversion t; subst.
  match goal with h : ok_ty name T D (arr star _ _) |- _ => inversion h; subst end. now repeat split.
Qed.
Ltac step P t A l := apply (inst P t A l); [vm_compute; reflexivity| |reflexivity|reflexivity].
(* one argument after the other *)
Ltac one_arg := match goal with |- args_ok ?l ?P =>
  let n := constr:(length l) in
  change (args_ok (firstn (pred (length l)) l ++ [last l (v 0)]) (firstn (pred (length P)) P ++ [last P star])); apply args_snoc; cbn [firstn length pred last app] end.
Lemma good_thn e e' : good e -> good e' -> from e = from e' -> to e = to e' -> rhs e = lhs e' -> good (thn n_cell e e').
Proof.
  destruct e as [a b f g q], e' as [a' b' g' h q']. cbn [from to lhs rhs]. intros d d' <- <- <-.
  pose proof (good_ends _ d) as [[[da db] df] [_ dg]]. pose proof (good_ends _ d') as [_ [_ dh]]. cbn [lhs_m rhs_m from to lhs rhs dom cod_ tm] in *.
  unfold good in *. cbn [eq_ty from to lhs rhs pf thn] in *.
  step ([star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); ob 0 1; eqv (ob 0 1) (v 3) (v 5)] : list (Ty name))
    (pf (thn n_cell (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) (eqn (v 0) (v 1) (v 3) (v 5) (v 6)))) (eqv (ob 0 1) (v 2) (v 5)) [a; b; f; g; q; h; q'].
  repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_turn e : good e -> good (turn n_cell e).
Proof.
  destruct e as [a b f g q]. intros d. pose proof (good_ends _ d) as [[[da db] df] [_ dg]]. cbn [lhs_m rhs_m from to lhs rhs dom cod_ tm] in *.
  unfold good in *. cbn [eq_ty from to lhs rhs pf turn] in *.
  step ([star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3)] : list (Ty name)) (pf (turn n_cell (eqn (v 0) (v 1) (v 2) (v 3) (v 4)))) (eqv (ob 0 1) (v 3) (v 2)) [a; b; f; g; q].
  repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_pre h e : goodm h -> good e -> cod_ h = from e -> good (pre_ n_cell h e).
Proof.
  destruct e as [a b f g q], h as [w a' h]. cbn [from cod_]. intros [[dw _] dh] d ->. pose proof (good_ends _ d) as [[[da db] df] [_ dg]]. cbn [lhs_m rhs_m from to lhs rhs dom cod_ tm] in *.
  unfold good in *. cbn [eq_ty from to lhs rhs pf pre_ dom cod_ tm] in *.
  step ([star; star; ob 0 1; star; ob 1 3; ob 1 3; eqv (ob 1 3) (v 4) (v 5)] : list (Ty name)) (pf (pre_ n_cell (mp (v 0) (v 1) (v 2)) (eqn (v 1) (v 3) (v 4) (v 5) (v 6))))
    (eq_ty (pre_ n_cell (mp (v 0) (v 1) (v 2)) (eqn (v 1) (v 3) (v 4) (v 5) (v 6)))) [w; a; h; b; f; g; q].
  repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_post e k : good e -> goodm k -> to e = dom k -> good (post_ n_cell e k).
Proof.
  destruct e as [a b f g q], k as [b' c k]. cbn [to dom]. intros d [[_ dc] dk] <-. pose proof (good_ends _ d) as [[[da db] df] [_ dg]]. cbn [lhs_m rhs_m from to lhs rhs dom cod_ tm] in *.
  unfold good in *. cbn [eq_ty from to lhs rhs pf post_ dom cod_ tm] in *.
  step ([star; star; ob 0 1; ob 0 1; eqv (ob 0 1) (v 2) (v 3); star; ob 1 5] : list (Ty name)) (pf (post_ n_cell (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) (mp (v 1) (v 5) (v 6))))
    (eq_ty (post_ n_cell (eqn (v 0) (v 1) (v 2) (v 3) (v 4)) (mp (v 1) (v 5) (v 6)))) [a; b; f; g; q; c; k].
  repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_assoc f g h : goodm f -> goodm g -> goodm h -> cod_ f = dom g -> cod_ g = dom h -> good (assoc n_cell f g h).
Proof.
  destruct f as [a b f], g as [b' c g], h as [c' d h]. cbn [cod_ dom]. intros [[da db] df] [[_ dc] dg] [[_ dd] dh] <- <-. cbn [dom cod_ tm] in *.
  unfold good. cbn [eq_ty from to lhs rhs pf assoc cmp dom cod_ tm].
  let X := constr:(assoc n_cell (mp (v 0) (v 1) (v 2)) (mp (v 1) (v 3) (v 4)) (mp (v 3) (v 5) (v 6))) in
  step ([star; star; ob 0 1; star; ob 1 3; star; ob 3 5] : list (Ty name)) (pf X) (eq_ty X) [a; b; f; c; g; d; h].
  repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_one_l f : goodm f -> good (one_l n_cell f) * good (one_r n_cell f) * good (same n_cell f).
Proof.
  destruct f as [a b f]. intros [[da db] df]. cbn [dom cod_ tm] in *. unfold good. repeat split; cbn [eq_ty from to lhs rhs pf one_l one_r same cmp id_ dom cod_ tm].
  - let X := constr:(one_l n_cell (mp (v 0) (v 1) (v 2))) in step ([star; star; ob 0 1] : list (Ty name)) (pf X) (eq_ty X) [a; b; f]. repeat one_arg; try exact args_nil; assumption.
  - let X := constr:(one_r n_cell (mp (v 0) (v 1) (v 2))) in step ([star; star; ob 0 1] : list (Ty name)) (pf X) (eq_ty X) [a; b; f]. repeat one_arg; try exact args_nil; assumption.
  - let X := constr:(same n_cell (mp (v 0) (v 1) (v 2))) in step ([star; star; ob 0 1] : list (Ty name)) (pf X) (eq_ty X) [a; b; f]. repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_cmp f g : goodm f -> goodm g -> cod_ f = dom g -> goodm (cmp f g).
Proof.
  destruct f as [a b f], g as [b' c g]. cbn [cod_ dom]. intros [[da db] df] [[_ dc] dg] <-. repeat split; cbn [cmp dom cod_ tm] in *; auto.
  step ([star; star; ob 0 1; star; ob 1 3] : list (Ty name)) (comp (v 0) (v 1) (v 2) (v 3) (v 4)) (ob 0 3 : Ty name) [a; b; f; c; g].
  repeat one_arg; try exact args_nil; assumption.
Qed.
Lemma good_id a : ok_ a star -> goodm (id_ a).
Proof. intros da. repeat split; auto. cbn [id_ dom cod_ tm]. step ([star] : list (Ty name)) (unit_ star (v 0)) (ob 0 0 : Ty name) [a]. repeat one_arg; try exact args_nil; assumption. Qed.
(* Arguments one by one, each with its type at the ones before *)
Fixpoint all_ok (s : Sub name) (P : list (Ty name)) (l : list (Tm name)) : Type :=
  match P, l with [], [] => unit | A :: P, t :: l => (ok_ t (subst_ty A s) * all_ok (sub_extend s t) P l)%type | _, _ => Empty_set end.
Lemma args_all P l : all_ok sub_empty P l -> args_ok l P.
Proof.
  assert (h : forall P l s G, ok_sub name T D s G -> all_ok s P l -> ok_sub name T D (fold_left sub_extend l s) (fold_left extend P G)).
  { induction P0 as [|A P0 IH]; intros [|t l0] s G d a; cbn in a; try now destruct a. destruct a as [a b]. cbn [fold_left]. apply IH; [now constructor|exact b]. }
  intros a. apply h; [constructor|exact a].
Qed.
Lemma cast t A B : ok_ t A -> A = B -> ok_ t B. Proof. now intros d <-. Qed.
End Typed.
(* A hypothesis that types t, up to computation; and an instance of a checked term e over P *)
Ltac arg := match goal with h : ok_tm _ _ ?D ?t _ |- ok_tm _ _ ?D ?t _ => apply (cast D t _ _ h); vm_compute; reflexivity end.
Ltac args := apply args_all; cbn [all_ok app]; repeat split; try exact tt; arg.
Ltac parts := repeat match goal with h : goodm _ _ |- _ => destruct h as [[? ?] ?] | h : good _ _ |- _ => unfold good in h end; cbn [dom cod_ tm from to lhs rhs pf eq_ty] in *.
