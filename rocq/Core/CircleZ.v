(* The family over S¹ with fibre A glued by a self-equivalence e of A, and at A := ℤ and
   e := the successor, the universal cover of S¹. In the kernel's table (Core/Kernel.v).

   S¹ is ⊤ ⊔_{⊤ ⊔ ⊤} ⊤ (Core/CircleExamples.v). The data of the rule at ≡ are A → ⊤ as a fibration
   (Core/TopGroupoid.v) for both points, and an invertible map h over ⊤ ⊔ ⊤, which is
   Core/CircleFamilies.v's. They are an instance of the arity ([glue_data]), so every symbol of the
   rule applies ([family]): the glued object is a fibration over S¹ (parts 0–5) and its
   restrictions to the two points are A (parts 6–9). The context is A, e, e′ and the two cells.

   ℤ is the first structure with a point and a map s that has a left and a right inverse. The left
   one is an inverse on both sides ([Z_auto_ok]), so the family exists in the empty context
   ([universal_cover]). Not here: ΩS¹ ≃ ℤ, which needs also that the total object is
   contractible. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Contract Core.Cells Core.Definitions Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.FibDataExamples Core.LastLifts Core.CocartesianEquiv Core.TopGroupoid Core.GroupoidFibrations Core.Desc Core.DescExamples Core.CircleExamples Core.Equations Core.FamilyCases Core.FamilyMaps Core.FamilyOver Core.CircleFamilies.
Import ListNotations.
Local Notation v := (@var name).
Definition UA := JA.
(* the fibration A → ⊤ *)
Definition fibre_at i := subst_tm (sub_lookup (compose fibration over_top) (S i)) (list_sub [A_]).
Definition hinv := inverse_of n_cell UA UA (tm hA) (tm hA') (pf ba_) (pf ab_).
Definition harr := inverse_arrow n_cell UA UA (tm hA) (tm hA') (pf ba_) (pf ab_).
Definition over_ := pf (h_over oA oA k0 k1).
Definition ends_ := [two; point; point; to_point two; to_point two] ++ map fibre_at (seq 0 8) ++ map fibre_at (seq 0 8).
Local Notation ok_ := (ok_tm name T D).
Definition fib_sub := compose (compose fibration over_top) (list_sub [A_]).
Lemma fib_sub_ok : ok_sub name T D fib_sub F.
Proof.
  assert (d : ok_sub name T D (list_sub [A_]) (ctx_of [star])) by (apply ok_snoc; [constructor|apply ck_sound; vm_compute; reflexivity]).
  assert (w : ok_ctx name T (ctx_of [star])) by (apply ctx_checked; vm_compute; reflexivity).
  exact (sub_subst name T (ctx_of [star]) _ _ d (ctx_scope name T _ w) _ _ every_object (ctx_scope name T F fib_ok)).
Qed.
Lemma as_type t A B : eqb_ty name Kernel.bare_same A B = true -> ok_ t A -> ok_ t B.
Proof. intros e d. now rewrite <- (proj1 (eqb_sound name Kernel.bare_same (same_name_sound name T)) A B e). Qed.
Definition entry_F i := match lookup F i with Some A => A | None => star end.
Lemma fib_at i : i < 9 -> ok_ (sub_lookup fib_sub i) (subst_ty (entry_F i) fib_sub).
Proof.
  intros lt. unfold entry_F. destruct (lookup F i) eqn:e; [exact (var_subst name T F D fib_sub fib_sub_ok (ctx_scope name T F fib_ok) i _ e)|].
  exfalso. do 9 (destruct i as [|i]; [vm_compute in e; discriminate|]). now do 9 apply PeanoNat.Nat.succ_lt_mono in lt.
Qed.
Lemma UA_ok : ok_ UA star. Proof. exact (fst (fst (fst (Ob_ok D (pull_sig (K := name)) (whole oA) (left eq_refl) (whole_ok D oA oA_ok))))). Qed.

Lemma h_data : ok_ (tm hA) (hom UA UA) * ok_ (tm hA') (hom UA UA) * ok_ (pf ab_) (eqv (hom UA UA) (comp UA UA (tm hA) UA (tm hA')) (unit_ star UA)) *
  ok_ (pf ba_) (eqv (hom UA UA) (comp UA UA (tm hA') UA (tm hA)) (unit_ star UA)).
Proof. destruct hA_inverse as [[[g1 g2] g3] g4]. exact (snd g3, snd g4, g1, g2). Qed.
Definition want i : Ty name := match lookup (g_ctx (G t_eqv)) i with Some A => A | None => star end.
Lemma over_ok : ok_ over_ (ceq UA (Two top_) (comp UA UA (tm hA) (Two top_) (tm (cd_ (pull_sig (K := name)) (whole oA)))) (tm (cd_ (pull_sig (K := name)) (whole oA)))).
Proof.
  assert (lt0 : 0 < 2) by repeat constructor. assert (lt1 : 1 < 2) by repeat constructor. destruct maps_ok as [[[[[g1 g2] g3] _] _] _].
  exact (snd (h_legs D wD oA A_ (bang_ A_) (bang_ (Two top_)) oA_ok oA_ok _ _ (over_pt_ok i1 g1 eq_refl eq_refl 0 lt0) (over_pt_ok ea g2 eq_refl eq_refl 1 lt1)) true).
Qed.
Lemma inverse_data : ok_ hinv (eqv star UA UA) * ok_ harr (eqv (hom UA UA) (arrow_of n_cell star UA UA hinv) (tm hA)).
Proof. destruct h_data as [[[a b] c] d]. exact (inverse_ok D UA UA (tm hA) (tm hA') (pf ba_) (pf ab_) UA_ok UA_ok a b d c). Qed.
Lemma cast t t' A B : eqb_tm name Kernel.bare_same t t' && eqb_ty name Kernel.bare_same A B = true -> ok_ t A -> ok_ t' B.
Proof. intros e d. apply andb_prop in e as [e1 e2]. apply (as_type _ A _ e2). now rewrite <- (proj1 (proj2 (eqb_sound name Kernel.bare_same (same_name_sound name T))) t t' e1). Qed.
Ltac fib_part i := let d := constr:(fib_at i ltac:(repeat constructor)) in refine (cast _ _ _ _ _ d); vm_cast_no_check (eq_refl true).
(* The input of the rule at ≡ from the two copies of the fibration and any h, with its data *)
Definition first21 : Sub name := list_sub ends_.
Lemma ends_ok : ok_sub name T D first21 (ctx_of (map want (seq 0 21))).
Proof.
  unfold first21, ends_, list_sub, ctx_of. cbn [app map seq fold_left].
  do 2 (apply ok_snoc; [|fib_part 8]; apply ok_snoc; [|fib_part 7]; apply ok_snoc; [|fib_part 6]; apply ok_snoc; [|fib_part 5];
        apply ok_snoc; [|fib_part 4]; apply ok_snoc; [|fib_part 3]; apply ok_snoc; [|fib_part 2]; apply ok_snoc; [|fib_part 1]).
  repeat (apply ok_snoc; [|apply ck_sound; vm_cast_no_check (eq_refl true)]). constructor.
Qed.
Lemma with_map (h o d m : Tm name) (down := tm (cd_ (pull_sig (K := name)) (whole oA))) :
  ok_ h (hom UA UA) -> ok_ o (ceq UA (Two top_) (comp UA UA h (Two top_) down) down) -> ok_ d (eqv star UA UA) -> ok_ m (eqv (hom UA UA) (arrow_of n_cell star UA UA d) h) ->
  ok_sub name T D (sub_extend (sub_extend (sub_extend (sub_extend first21 h) o) d) m) (g_ctx (G t_eqv)).
Proof.
  intros dh do_ dd dm.
  assert (e : g_ctx (G t_eqv) = extend (extend (extend (extend (ctx_of (map want (seq 0 21))) (want 21)) (want 22)) (want 23)) (want 24)) by (vm_cast_no_check (eq_refl (g_ctx (G t_eqv)))).
  rewrite e. apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [apply ok_snoc; [exact ends_ok|]|]|]|].
  - assert (q : subst_ty (want 21) first21 = hom UA UA) by (vm_cast_no_check (eq_refl (hom UA UA))). rewrite q. exact dh.
  - assert (q : subst_ty (want 22) (sub_extend first21 h) = ceq UA (Two top_) (comp UA UA h (Two top_) down) down) by (vm_compute; reflexivity). rewrite q. exact do_.
  - assert (q : subst_ty (want 23) (sub_extend (sub_extend first21 h) o) = eqv star UA UA) by (vm_compute; reflexivity). rewrite q. exact dd.
  - assert (q : subst_ty (want 24) (sub_extend (sub_extend (sub_extend first21 h) o) d) = eqv (hom UA UA) (arrow_of n_cell star UA UA d) h) by (vm_compute; reflexivity). rewrite q. exact dm.
Qed.
Definition glue_args : Sub name := sub_extend (sub_extend (sub_extend (sub_extend first21 (tm hA)) over_) hinv) harr.
Theorem glue_data : ok_sub name T D glue_args (g_ctx (G t_eqv)).
Proof. exact (with_map (tm hA) over_ hinv harr (fst (fst (fst h_data))) over_ok (fst inverse_data) (snd inverse_data)). Qed.
(* Every part of the glued family *)
Definition family_part i := former (n_desc (mk_desc t_eqv i)) d_nil glue_args.
Theorem family i A : glued_type n_st n_cell n_desc t_eqv i = Some A -> ok_ (family_part i) (subst_ty A glue_args).
Proof. intros e. exact (part_at D t_eqv i A glue_args e glue_data). Qed.
Print Assumptions family.
(* ℤ, generated by ⊤ → ℤ and s : ℤ → ℤ with l ; s ≡ 1 and s ; r ≡ 1, and s ; l ≡ 1 *)
Definition Z_part r i : Tm name := at_head n_st r true 1 i (sig_ix Z_sig) (subs [point]).
Definition Z_ := Z_part s_form 1.
Definition map_z i := mp Z_ Z_ (Z_part s_gen i).
Definition suc := map_z 3. Definition left_ := map_z 4. Definition right_ := map_z 5.
Definition ls := eqn Z_ Z_ (tm (cmp left_ suc)) (unit_ star Z_) (Z_part s_gen 6).
Definition sr := eqn Z_ Z_ (tm (cmp suc right_)) (unit_ star Z_) (Z_part s_gen 7).
Definition left_right := path n_cell (turn n_cell (one_r n_cell left_)) [pre_ n_cell left_ (turn n_cell sr); turn n_cell (assoc n_cell left_ suc right_); post_ n_cell ls right_; one_l n_cell right_].
Definition sl_ := path n_cell (pre_ n_cell suc left_right) [sr].
Definition Z_auto : Sub name := list_sub [Z_; tm suc; tm left_; pf sl_; pf ls].
Theorem Z_auto_ok : ok_sub name T empty Z_auto D.
Proof. unfold Z_auto, D, Auto, list_sub, ctx_of. cbn [fold_left]. repeat (apply ok_snoc; [|apply ck_sound; vm_cast_no_check (eq_refl true)]). constructor. Qed.
(* The family over S¹ with fibre ℤ, glued by the successor *)
Definition Z_family i := subst_tm (family_part i) Z_auto.
Theorem universal_cover i A : glued_type n_st n_cell n_desc t_eqv i = Some A -> ok_tm name T empty (Z_family i) (subst_ty (subst_ty A glue_args) Z_auto).
Proof. intros e. exact (Kernel.kernel_subst _ _ D empty _ _ _ wD Z_auto_ok (family i A e)). Qed.
Print Assumptions universal_cover.
