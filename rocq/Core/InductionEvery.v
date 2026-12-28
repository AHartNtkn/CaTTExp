(* Induction on c : a ≡_B y, with its comparison cell, from the coherence rule of
   Core/Contract.v, for every type of cells A and in every dimension
   (spec chapter 3, Proposition 3.3.1). A and B may contain any formers of the
   table. Nothing is assumed but that the table has the rows of the rule. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Contract Core.ContractDeep Core.ContractInduction Core.ContractShapes.
Import ListNotations.

Section Every.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows cell (same_name K T) c ix = Some r -> deep_index cell (same_name K T) c ix = true -> term_rows K T (cell c) ix = Some r.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).
Local Notation refl_ := (refl_ cell).

(* Every type of cells has a shape. *)
Lemma arrows_code (A : Ty K) : all_arrows A = true -> generic A = shape (dim A) 0 /\ len (poles A) = dim A + dim A.
Proof. intros all. destruct (arrows_shape A all) as (m & g & d & l). rewrite d. now split. Qed.
Lemma shape_code G A : ok_ty G A -> last_gaps A = true -> { mk | generic A = shape (fst mk) (snd mk) /\ dim A = fst mk + snd mk }.
Proof.
  intros d. induction d as [| |G B t u d IH dt du|G B t u g gp d IH dt du]; intros last; cbn [last_gaps] in last; try discriminate.
  - now exists (0, 0).
  - exists (dim (arr A t u), 0). cbn [fst snd]. rewrite Nat.add_0_r. split; [|reflexivity]. apply arrows_code. exact (arrows_below T G A ltac:(assumption) ltac:(assumption)).
  - destruct (IH last) as [[m k] [g e]]. exists (m, S k). cbn [fst snd] in *. pose proof (has_shape T G B d last) as (m' & k' & g' & e' & l). assert (l' : len (poles B) = (m + k) + (m + k)) by lia. clear m' k' g' e' l.
    revert g e l'. unfold generic, poles. cbn [sphere_at dim]. destruct (sphere B) as [[P H] s]. cbn [fst snd]. intros -> -> l. cbn [shape]. rewrite l. split; [reflexivity|lia].
Qed.
Lemma refl_any G A : ok_ty G A -> last_gaps A = true -> refl_good cell T A.
Proof. intros d l. destruct (shape_code G A d l) as [[m k] [g _]]. apply (shape_facts cell T A). rewrite g. now apply refl_every. Qed.
Lemma pattern_any G A : is_star A = false -> ok_ty G A -> last_gaps A = true -> pattern_good cell T A.
Proof.
  intros proper d l. destruct (shape_code G A d l) as [[m k] [g e]]. cbn [fst snd] in *. apply (shape_facts cell T A). rewrite g. apply pattern_every; auto. rewrite <- e. now destruct A.
Qed.
Lemma unit_any G A : is_star A = false -> ok_ty G A -> last_gaps A = true -> ok_tm (disk A) (unit_cell cell A) (eqv (generic A) (pattern cell A) (top A)).
Proof.
  intros proper d l. destruct (shape_code G A d l) as [[m k] [g e]]. cbn [fst snd] in *. pose proof (unit_every cell T rows name_refl m k) as good. rewrite <- g in good.
  revert good. unfold unit_cell, pattern, disk, top. destruct (generic_shape A) as [-> [-> _]]. intros good. apply good. rewrite <- e. now destruct A.
Qed.
(* For cells in the last gap. A cell in another gap has no pasting context of its
   own yet (Cells.v, low_gaps), so its refl is not typed. *)
Theorem refl_ok G A a : ok_ctx G -> ok_ty G A -> last_gaps A = true -> ok_tm G a A -> ok_tm G (refl_ A a) (eqv A a a).
Proof. intros wG d l da. apply refl_typed; auto using last_low. now apply (refl_any G). Qed.

Section Induction.
Context (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis sA : is_star A = false. Hypothesis dA : ok_ty (motive_ctx P B a) A.
(* refl is typed at a: by refl_ok when B is in the last gaps, and at middle gaps by
   MiddleTowersKernel.refl_middle *)
Hypothesis reflB : ok_tm P (refl_ B a) (eqv B a a). Hypothesis lA : last_gaps A = true.
Let lowA := last_low A lA.
Local Notation n := (len P).
(* A at a, refl_a *)
Definition at_refl : Ty K := subst_ty A (sub_extend (sub_extend (ids n) a) (refl_ B a)).
(* The term of A at b, c from d : A at a, refl_a *)
Definition J (s : Sub K) (d b c : Tm K) : Tm K := ind cell P B a A false (sub_extend (sub_extend (sub_extend s b) c) d).
Theorem J_ok_at G s d b c : ok_sub G s P -> ok_tm G d (subst_ty at_refl s) -> ok_tm G b (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm G (J s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof.
  intros args dd db dc. pose proof (motive_sub T G P B a s b c dB da args db dc) as into. pose proof (sub_length T _ _ _ args) as L.
  assert (goodA := pattern_any _ A sA dA lA).
  assert (inA := ty_scope K T _ _ dA). cbn [motive_ctx len] in inA.
  rewrite <- (proj1 unused A (sub_extend (sub_extend s b) c) d) by (cbn [sub_len]; rewrite L; exact inA).
  apply (ind_ok cell T rows name_refl); auto. unfold ind_ctx. constructor; [exact into|]. fold at_refl.
  assert (base := base_ok cell T P B a A wP dB da dA reflB). change (ok_ty P at_refl) in base. pose proof (ty_scope K T _ _ base) as inside.
  change (subst_ty A (start cell P B a)) with at_refl. rewrite !(proj1 unused); [exact dd|..]; cbn [sub_len]; rewrite L; [exact inside|]. exact (proj1 (in_more n (S n) ltac:(lia)) _ inside).
Qed.
End Induction.
Theorem J_ok P B a A : ok_ctx P -> ok_ty P B -> ok_tm P a B -> is_star A = false -> ok_ty (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d b c, ok_sub G s P -> ok_tm G d (subst_ty (at_refl P B a A) s) -> ok_tm G b (subst_ty B s) -> ok_tm G c (eqv (subst_ty B s) (subst_tm a s) b) ->
  ok_tm G (J P B a A s d b c) (subst_ty A (sub_extend (sub_extend s b) c)).
Proof. intros wP dB da sA dA lB lA. exact (J_ok_at P B a A wP dB da sA dA (refl_ok P B a wP dB lB da) lA). Qed.

(* p ≡ q and q ≡ r give p ≡ r, by induction *)
Definition then_eqv (G : Ctx K) (W : Ty K) (x p r c1 c2 : Tm K) : Tm K := J G W p (eqv W x (var (len G))) (ids (len G)) c1 r c2.
Lemma then_eqv_ok G W x p r c1 c2 : ok_ctx G -> ok_ty G W -> last_gaps W = true -> ok_tm G x W -> ok_tm G p W -> ok_tm G r W ->
  ok_tm G c1 (eqv W x p) -> ok_tm G c2 (eqv W p r) -> ok_tm G (then_eqv G W x p r c1 c2) (eqv W x r).
Proof.
  intros wG dW lW dx dp dr d1 d2. pose proof (ty_scope K T _ _ dW) as inW. pose proof (tm_scope K T _ _ _ dx) as inx.
  assert (at_ : forall y c, subst_ty (eqv W x (var (len G))) (sub_extend (sub_extend (ids (len G)) y) c) = eqv W x y).
  { intros y c. cbn [subst_ty subst_tm]. rewrite !(proj1 unused), !(proj1 (proj2 unused)), (proj1 (subst_ids _)), (proj1 (proj2 (subst_ids _)));
      try (cbn [sub_len]; rewrite ids_len; first [exact inW|exact inx|exact (proj1 (in_more _ _ (Nat.le_succ_diag_r _)) _ inW)|exact (proj1 (proj2 (in_more _ _ (Nat.le_succ_diag_r _))) _ inx)]).
    f_equal. rewrite sub_before by (cbn [sub_len]; rewrite ids_len; lia). apply sub_last, ids_len. }
  rewrite <- (at_ r c2). apply J_ok; auto; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto.
  - assert (w1 : ok_ctx (extend G W)) by now constructor. pose proof (motive_ok T G W p wG dW dp) as wM. unfold motive_ctx in *. constructor; [repeat apply wk_ty; auto|repeat apply wk_tm; auto|].
    constructor. apply lookup_wk, lookup_last.
  - now apply ids_into.
  - unfold at_refl. now rewrite at_.
Qed.

Section Comparison.
Context (P : Ctx K) (B : Ty K) (a : Tm K) (A : Ty K).
Hypothesis wP : ok_ctx P. Hypothesis dB : ok_ty P B. Hypothesis da : ok_tm P a B.
Hypothesis sA : is_star A = false. Hypothesis dA : ok_ty (motive_ctx P B a) A.
(* refl is typed at a: by refl_ok when B is in the last gaps, and at middle gaps by
   MiddleTowersKernel.refl_middle *)
Hypothesis reflB : ok_tm P (refl_ B a) (eqv B a a). Hypothesis lA : last_gaps A = true.
Let lowA := last_low A lA.
Local Notation n := (len P).
Local Notation W := (at_refl P B a A).
(* Over P, d : A at a, refl_a: (coh-β), then the composite of the one cell d is joined to d *)
Definition instance : Sub K := sub_extend (boundary W) (var n).
Definition J_base : Tm K := J P B a A (ids n) (var n) a (refl_ B a).
Definition J_comp_at : Tm K := then_eqv (extend P W) W J_base (subst_tm (pattern cell A) instance) (var n)
  (ind cell P B a A true (ids (S n))) (subst_tm (unit_cell cell A) instance).
Definition J_comp (s : Sub K) (d : Tm K) : Tm K := subst_tm J_comp_at (sub_extend s d).
Lemma J_comp_at_ok : ok_tm (extend P W) J_comp_at (eqv W J_base (var n)).
Proof.
  assert (goodA := pattern_any _ A sA dA lA). assert (base := base_ok cell T P B a A wP dB da dA reflB). change (ok_ty P W) in base.
  assert (wd := wD0 cell T P B a A wP dB da dA reflB). change (ok_ctx (extend P W)) in wd.
  destruct (rho_ok cell T P B a A wP dB da dA reflB lA) as [into back]. change (ok_sub (extend P W) instance (disk A)) in into. change (subst_ty (generic A) instance = W) in back.
  destruct (sphere_ok T _ A dA lowA) as [[[wp tp] _] _]. assert (wdisk : ok_ctx (disk A)) by now constructor. pose proof (ctx_scope K T _ wdisk) as indisk.
  pose proof (tm_subst K T _ _ _ into indisk _ _ (snd goodA)) as dp. rewrite back in dp.
  pose proof (tm_subst K T _ _ _ into indisk _ _ (unit_any _ A sA dA lA)) as du. cbn [subst_ty] in du. rewrite back in du.
  assert (top_ : subst_tm (top A) instance = var n).
  { unfold top, instance. cbn [subst_tm]. apply sub_last. destruct (sphere_ok T _ W base (eq_trans (low_subst _ _) lowA)) as [[_ b] _]. rewrite (sub_length T _ _ _ b). unfold at_refl. now rewrite (proj1 (sphere_subst A _ (low_lists A lowA))). }
  rewrite top_ in du. pose proof (ind_at_base cell T rows name_refl P B a A wP dB da sA dA reflB goodA lA (extend P W) (ids (S n)) (ids_into K T (extend P W) _ (fun _ _ h => h) wd)) as d1.
  rewrite (proj1 (subst_ids _)) in d1. change (ok_tm (extend P W) (ind cell P B a A true (ids (S n))) (eqv W J_base (subst_tm (pattern cell A) instance))) in d1.
  assert (dv : ok_tm (extend P W) (var n) W) by apply last_ok.
  unfold J_comp_at. apply then_eqv_ok; auto; [now apply wk_ty|unfold at_refl; now rewrite last_subst|].
  unfold J_base. assert (ty_ : W = subst_ty A (sub_extend (sub_extend (ids n) a) (refl_ B a))) by reflexivity. rewrite ty_ at 2. apply J_ok_at; auto; rewrite ?(proj1 (subst_ids _)), ?(proj1 (proj2 (subst_ids _))); auto.
  - now apply wk_sub_any, ids_into.
  - now apply wk_tm.
  - apply wk_tm; [exact wP|exact reflB].
Qed.
(* The comparison cell of induction: at a, refl_a the term is joined to d. *)
Theorem J_comp_ok_at G s d : ok_sub G s P -> ok_tm G d (subst_ty W s) -> ok_tm G (J_comp s d) (eqv (subst_ty W s) (J P B a A s d (subst_tm a s) (subst_tm (refl_ B a) s)) d).
Proof.
  intros args dd. assert (base := base_ok cell T P B a A wP dB da dA reflB). change (ok_ty P W) in base. pose proof (sub_length T _ _ _ args) as L.
  assert (into : ok_sub G (sub_extend s d) (extend P W)) by now constructor. assert (wd := wD0 cell T P B a A wP dB da dA reflB). change (ok_ctx (extend P W)) in wd.
  pose proof (tm_subst K T _ _ _ into (ctx_scope K T _ wd) _ _ J_comp_at_ok) as moved. unfold J_comp. cbn [subst_ty subst_tm] in moved.
  rewrite (sub_last _ _ _ L) in moved. rewrite (proj1 unused) in moved by (rewrite L; exact (ty_scope K T _ _ base)).
  replace (J P B a A s d (subst_tm a s) (subst_tm (refl_ B a) s)) with (subst_tm J_base (sub_extend s d)); [exact moved|].
  unfold J_base, J, ind, via. destruct (contraction _ _ _) as [[[G0 k] l]|] eqn:e.
  - cbn [subst_tm compose]. rewrite (sub_last _ _ _ L), ids_past, (ids_through _ _ L) by lia.
    rewrite !(proj1 (proj2 unused)); [reflexivity|..]; rewrite L; [exact (tm_scope K T _ _ _ reflB)|exact (tm_scope K T _ _ _ da)].
  - unfold ind_labels in e. pose proof (contracted cell T P B a A wP dB da dA reflB) as c. unfold ind_labels in c. rewrite c in e. discriminate e.
Qed.
End Comparison.
Theorem J_comp_ok P B a A : ok_ctx P -> ok_ty P B -> ok_tm P a B -> is_star A = false -> ok_ty (motive_ctx P B a) A -> last_gaps B = true -> last_gaps A = true ->
  forall G s d, ok_sub G s P -> ok_tm G d (subst_ty (at_refl P B a A) s) ->
  ok_tm G (J_comp P B a A s d) (eqv (subst_ty (at_refl P B a A) s) (J P B a A s d (subst_tm a s) (subst_tm (refl_ B a) s)) d).
Proof. intros wP dB da sA dA lB lA. exact (J_comp_ok_at P B a A wP dB da sA dA (refl_ok P B a wP dB lB da) lA). Qed.
End Every.
