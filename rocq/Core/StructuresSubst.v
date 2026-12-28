(* The type of a morphism of first or last structures commutes with substitution.

   In the rows of Core/Structures.v, the type of the component h_e at an entry e : A is
   comp_ty q E e A σ τ h : it is computed from E, A and the points σ, τ and the maps h.
   [comp_ty_subst]: for a substitution s that fixes the parameters (the first q entries),
       (comp_ty q E e A σ τ h)[s] = comp_ty q E e A (σ[s]) (τ[s]) (h[s]),
   literally, for every E, e and A in scope. The same holds for its parts: S(h) at a source
   ([shat_subst]), S(h) ; c ([whisk_subst]), and the type of c at the entry ([ctype_subst]).
   So the type of h_e in the context of (nat) and its type at (σ, 1_σ) are values of one
   function. This is what an induction over the entries needs to show that the rows are well
   typed for every signature (S151, notes/open-issues.md). The induction is in Core/MorphismTyped.v.

   [whisk_scope], [ctype_scope], [one_at_scope], [comp_ty_scope]: these terms and types
   mention only the variables that σ, τ and h mention.

   No typing is used and nothing is assumed about E being a signature: where the source of A
   is not one that (nat) can act on, the functions leave the term as it is, on both sides.
   The only hypothesis on the table is that its test of equal heads is sound. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Core.ContractShapes Core.StructuresNatural.
From CaTTExp Require Import Core.Variables Core.Syntax Core.Cells Core.ContractInduction Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures.
Import ListNotations.
Module N := Core.StructuresNatural.

Section Subst.
Context {K : Type} (st : st_name -> K) (cell : coh_name -> K) (same : K -> K -> bool) (mm : Multimap.mm_name -> K).
Hypothesis same_sound : forall k l, same k l = true -> k = l.
Implicit Types (E : Ctx K) (t c g : Tm K) (A B R : Ty K) (s src tgt : Sub K).
Local Notation all n := (forallb (tm_in (K := K) n)).
Definition both s (uv : Tm K * Tm K) : Tm K * Tm K := (subst_tm (fst uv) s, subst_tm (snd uv) s).
Definition level s (l : bool * Tm K * Tm K) : bool * Tm K * Tm K := let '(d, u, v) := l in (d, subst_tm u s, subst_tm v s).
Lemma tm_more n m t : n <= m -> tm_in n t = true -> tm_in m t = true. Proof. intros l. apply (proj1 (proj2 (in_more n m l))). Qed.
Lemma ty_more n m A : n <= m -> ty_in n A = true -> ty_in m A = true. Proof. intros l. apply (proj1 (in_more n m l)). Qed.
Lemma lookup_scope s n i : sub_in n s = true -> i < sub_len s -> tm_in n (sub_lookup s i) = true.
Proof. intros h l. exact (proj1 (proj2 (subst_in n)) (var i) s (proj2 (Nat.ltb_lt _ _) l) h). Qed.
Lemma tm_scope t s n : tm_in (sub_len s) t = true -> sub_in n s = true -> tm_in n (subst_tm t s) = true. Proof. apply (proj1 (proj2 (subst_in n))). Qed.
Lemma ty_scope A s n : ty_in (sub_len s) A = true -> sub_in n s = true -> ty_in n (subst_ty A s) = true. Proof. apply (proj1 (subst_in n)). Qed.
Lemma tm_assoc t r s : tm_in (sub_len r) t = true -> subst_tm (subst_tm t r) s = subst_tm t (compose r s). Proof. apply (proj1 (proj2 assoc)). Qed.
Lemma pairs_length (uvs : list (Tm K * Tm K)) : length (flat_map (fun '(u, v) => [u; v]) uvs) = 2 * length uvs.
Proof. induction uvs as [|[u v] uvs IH]; [reflexivity|]. cbn [flat_map app length]. rewrite IH. lia. Qed.
Lemma pairs_subst uvs s : map (fun t => subst_tm t s) (flat_map (fun '(u, v) => [u; v]) uvs) = flat_map (fun '(u, v) => [u; v]) (map (both s) uvs).
Proof. induction uvs as [|[u v] uvs IH]; [reflexivity|]. cbn [flat_map map both fst snd app]. now rewrite IH. Qed.
Lemma pairs_scope n uvs : Forall (fun uv => tm_in n (fst uv) = true /\ tm_in n (snd uv) = true) uvs -> all n (flat_map (fun '(u, v) => [u; v]) uvs) = true.
Proof. induction 1 as [|[u v] uvs [a b] _ IH]; [reflexivity|]. cbn [flat_map app forallb fst snd] in *. now rewrite a, b, IH. Qed.

(* 1. The generic whiskering mentions only the variables of its context *)
Lemma wlvl_scope sd dirs k : k <= length dirs ->
  ty_in (4 + 2 * k) (fst (wlvl cell sd dirs k)) = true /\
  (forall n t, 4 + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (wlvl cell sd dirs k) t) = true).
Proof.
  induction k as [|j IH]; intros kl.
  - cbn [wlvl fst snd]. unfold wres, wmap, obs2. destruct sd; (split; [reflexivity|]); intros n t le it; unfold comp, composition; cbn [tm_in sub_in]; rewrite it;
      repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; lia.
  - destruct (IH ltac:(lia)) as (iR & iW). cbn [wlvl]. destruct (wlvl cell sd dirs j) as [R W]. cbn [fst snd] in *.
    assert (iu : forall n, 6 + 2 * j <= n -> tm_in n (W (var (4 + 2 * j))) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
    assert (iv : forall n, 6 + 2 * j <= n -> tm_in n (W (var (5 + 2 * j))) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
    assert (iR' : ty_in (4 + 2 * S j) R = true) by (apply (ty_more (4 + 2 * j)); [lia|exact iR]).
    destruct (nth j dirs true); cbn [fst snd]; (split; [cbn [ty_in]; rewrite iR', iu, iv by lia; reflexivity|]); intros n t le it.
    + unfold wcoh. rewrite length_firstn, Nat.min_l by lia. destruct sd; cbn [tm_in]; rewrite N.sb_in, !forallb_app, N.vars_in by lia; cbn [forallb tm_in]; rewrite it;
        repeat (apply andb_true_iff; split); try reflexivity; try (apply Nat.ltb_lt; lia).
    + apply N.ind_in. cbn [sub_in]. rewrite it, ids_in by lia. cbn [andb tm_in].
      rewrite ContractShapes.refl_in; [|lia|apply N.boundary_in, (ty_more (4 + 2 * j) n _ ltac:(lia) iR)|apply iu; lia].
      repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; lia.
Qed.
Lemma whisk_at_subst sd dirs args uvs c s : length args = 4 -> length uvs = length dirs ->
  subst_tm (whisk_at cell sd dirs args uvs c) s = whisk_at cell sd dirs (map (fun t => subst_tm t s) args) (map (both s) uvs) (subst_tm c s).
Proof.
  intros la lu. unfold whisk_at. rewrite tm_assoc.
  - rewrite N.compose_sb, !map_app, pairs_subst. reflexivity.
  - rewrite N.sb_len, !length_app, pairs_length, la, lu. cbn [length]. apply (wlvl_scope sd dirs (length dirs) (le_n _)); [lia|apply Nat.ltb_lt; lia].
Qed.
Lemma whiskN_subst dirs w x h y uvs c s : length uvs = length dirs ->
  subst_tm (whiskN cell dirs w x h y uvs c) s = whiskN cell dirs (subst_tm w s) (subst_tm x s) (subst_tm h s) (subst_tm y s) (map (both s) uvs) (subst_tm c s).
Proof. intros l. exact (whisk_at_subst true dirs [w; x; h; y] uvs c s eq_refl l). Qed.
Lemma whiskN_scope dirs w x h y uvs c n : length uvs = length dirs -> all n [w; x; h; y] = true ->
  Forall (fun uv => tm_in n (fst uv) = true /\ tm_in n (snd uv) = true) uvs -> tm_in n c = true -> tm_in n (whiskN cell dirs w x h y uvs c) = true.
Proof.
  intros l a u ic. unfold whiskN, whisk_at. apply tm_scope.
  - rewrite N.sb_len, !length_app, pairs_length, l. cbn [length]. apply (wlvl_scope true dirs (length dirs) (le_n _)); [lia|apply Nat.ltb_lt; lia].
  - rewrite N.sb_in, !forallb_app, a, (pairs_scope _ _ u). cbn [forallb]. now rewrite ic.
Qed.

(* 2. The same at a list source *)
Section Etower.
Context (pre : list (Ty K)) (B0 R0 : Ty K) (W0 : Tm K -> Tm K).
Hypothesis R0_in : ty_in (length pre) R0 = true.
Hypothesis W0_in : forall n t, length pre <= n -> tm_in n t = true -> tm_in n (W0 t) = true.
Lemma elvl_scope k : ty_in (length pre + 2 * k) (fst (elvl cell pre B0 R0 W0 k)) = true /\
  (forall n t, length pre + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (elvl cell pre B0 R0 W0 k) t) = true).
Proof.
  induction k as [|j (iR & iW)]; [cbn [elvl fst snd]; rewrite Nat.add_0_r; auto|].
  cbn [elvl]. destruct (elvl cell pre B0 R0 W0 j) as [R W]. cbn [fst snd] in *. set (l := length pre + 2 * j) in *.
  assert (iu : forall n, S (S l) <= n -> tm_in n (W (var l)) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
  assert (iv : forall n, S (S l) <= n -> tm_in n (W (var (S l))) = true) by (intros n le; apply iW; [lia|apply Nat.ltb_lt; lia]).
  split.
  - cbn [ty_in]. rewrite (ty_more l), iu, iv by (exact iR || (unfold l; lia)). reflexivity.
  - intros n t le it. apply N.ind_in. cbn [sub_in]. rewrite it, ids_in by (unfold l in *; lia). cbn [andb tm_in].
    rewrite ContractShapes.refl_in; [|lia|apply N.boundary_in, (ty_more l n _ ltac:(unfold l in *; lia) iR)|apply iu; unfold l in *; lia].
    repeat (apply andb_true_iff; split); try reflexivity; apply Nat.ltb_lt; unfold l in *; lia.
Qed.
End Etower.
Lemma llvl_scope ps k : 2 <= length ps -> ty_in (S (3 * length ps) + 2 * k) (fst (llvl cell mm ps k)) = true /\
  (forall n t, S (3 * length ps) + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (llvl cell mm ps k) t) = true).
Proof.
  intros two. unfold llvl. rewrite <- (N.lslots_len (K := K) (length ps)). apply elvl_scope.
  - rewrite N.lslots_len. cbn [ty_in]. rewrite N.tm_in_lgen. cbn [andb]. apply andb_true_iff; split; [|apply Nat.ltb_lt; lia].
    apply forallb_forall. intros x hx. apply (tm_more (2 * length ps)); [lia|]. exact (proj1 (forallb_forall _ _) (N.lsrc_in ps two) x hx).
  - intros n t le it. rewrite N.lslots_len in le. apply N.lpre_in; [now rewrite N.lsrc_len, N.gparts_len|now rewrite N.gparts_len, length_map, length_seq| | | | |exact it].
    + apply forallb_forall. intros x hx. apply (tm_more (2 * length ps)); [lia|]. exact (proj1 (forallb_forall _ _) (N.lsrc_in ps two) x hx).
    + apply N.vars_in. lia.
    + apply Nat.ltb_lt. lia.
    + intros i pi. pose proof (N.gparts_carries ps two i pi). apply Nat.ltb_lt. lia.
Qed.
(* The levels of → at a list source (S86 (a)) *)
Lemma wcar_lt ps i : i < length (wcar ps) -> nth i (wcar ps) 0 < length ps.
Proof. intros il. assert (h : In (nth i (wcar ps) 0) (wcar ps)) by now apply nth_In. revert h. generalize (nth i (wcar ps) 0). intros x h. unfold wcar in h. apply filter_In in h as [h _]. apply in_seq in h. lia. Qed.
Lemma alvl_scope ps k : 2 <= length ps -> ty_in (S (3 * length ps) + 2 * k) (fst (alvl cell mm ps k)) = true /\
  (forall n t, S (3 * length ps) + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (alvl cell mm ps k) t) = true).
Proof.
  intros two. induction k as [|j (iR & iW)]; [exact (llvl_scope ps 0 two)|].
  cbn [alvl]. destruct (alvl cell mm ps j) as [R W]. cbn [fst snd] in *. set (l := S (3 * length ps) + 2 * j) in *.
  split.
  - cbn [ty_in]. rewrite (ty_more l (S (3 * length ps) + 2 * S j) _ ltac:(unfold l; lia) iR).
    assert (iu : forall x, x < S (S l) -> tm_in (S (3 * length ps) + 2 * S j) (W (var x)) = true) by (intros x lx; apply iW; [unfold l; lia|cbn [tm_in]; apply Nat.ltb_lt; unfold l in *; lia]).
    rewrite !iu by lia. reflexivity.
  - intros n t le it. destruct (wcar ps) as [|w ws] eqn:wc; [exact it|]. unfold lcoh. apply ContractShapes.coherence_in.
    rewrite N.sb_in. unfold wargs. cbv zeta. rewrite !forallb_app. cbn [forallb]. rewrite it.
    assert (vs : forall a b, a + b <= n -> forallb (tm_in n) (map (@var K) (seq a b)) = true).
    { intros a b ab. apply forallb_forall. intros x hx. apply in_map_iff in hx as (y & <- & hy). apply in_seq in hy. cbn. apply Nat.ltb_lt. lia. }
    assert (cs : forall o, o + length ps <= n -> forallb (tm_in n) (map (fun i => @var K (o + nth i (wcar ps) 0)) (seq 0 (length (wcar ps)))) = true).
    { intros o lo. apply forallb_forall. intros x hx. apply in_map_iff in hx as (y & <- & hy). apply in_seq in hy. pose proof (wcar_lt ps y ltac:(lia)). cbn. apply Nat.ltb_lt. lia. }
    rewrite (vs 0 (length ps)), (vs (S (3 * length ps)) (2 + 2 * j)), (cs (length ps)), (cs (2 * length ps)) by (unfold l in *; lia). cbn [tm_in andb]. rewrite ?andb_true_r. apply Nat.ltb_lt. unfold l in *. lia.
Qed.
Lemma pairs_len2 (f : nat -> Ty K) p : forall a, length (flat_map (fun j => [f j; f j]) (seq a p)) = 2 * p.
Proof. induction p as [|p IH]; intros a; [reflexivity|]. cbn [seq flat_map app length]. rewrite IH. lia. Qed.
Lemma plvl_scope ps p k : 2 <= length ps -> ty_in (S (3 * length ps) + 2 * k) (fst (plvl cell mm ps p k)) = true /\
  (forall n t, S (3 * length ps) + 2 * k <= n -> tm_in n t = true -> tm_in n (snd (plvl cell mm ps p k) t) = true).
Proof.
  intros two. unfold plvl. destruct (Nat.leb_spec k p) as [le|gt]; [exact (alvl_scope ps k two)|].
  assert (len : length (apre mm (length ps) p) = S (3 * length ps) + 2 * p) by (unfold apre; rewrite length_app, N.lslots_len, pairs_len2; lia).
  destruct (alvl_scope ps p two) as [iR iW].
  pose proof (elvl_scope (apre mm (length ps) p) (aty mm (length ps) p) (fst (alvl cell mm ps p)) (snd (alvl cell mm ps p))
    ltac:(now rewrite len) ltac:(intros n t l it; apply iW; [lia|exact it]) (k - p)) as h.
  rewrite len in h. replace (S (3 * length ps) + 2 * p + 2 * (k - p)) with (S (3 * length ps) + 2 * k) in h by lia. exact h.
Qed.
Lemma linst_subst ps sa sb_ hs hs' Z s : length sa = length ps -> length sb_ = length ps -> (forall i, i < length ps -> carries (nth i ps p_const) = true -> subst_tm (hs i) s = hs' i) ->
  map (fun t => subst_tm t s) (linst ps sa sb_ hs Z) = linst ps (map (fun t => subst_tm t s) sa) (map (fun t => subst_tm t s) sb_) hs' (subst_tm Z s).
Proof.
  intros la lb hh. assert (at_ : forall l i, i < length l -> nth i (map (fun t => subst_tm t s) l) (var 0) = subst_tm (nth i l (var 0)) s).
  { intros l i li. rewrite (nth_indep _ (var 0) (subst_tm (var 0) s)) by now rewrite length_map. apply (map_nth (fun t => subst_tm t s)). }
  unfold linst. rewrite !map_app, !map_map. apply (f_equal2 (@app _)); [|apply (f_equal2 (@app _)); [|apply (f_equal2 (@app _)); [|reflexivity]]]; apply map_ext_in; intros i ii; apply in_seq in ii; rewrite ?at_ by lia.
  - now destruct (carries _).
  - reflexivity.
  - destruct (carries _) eqn:ci; [apply hh; [lia|exact ci]|reflexivity].
Qed.
Lemma linst_scope ps sa sb_ hs Z n : length sa = length ps -> length sb_ = length ps -> all n sa = true -> all n sb_ = true ->
  (forall i, i < length ps -> carries (nth i ps p_const) = true -> tm_in n (hs i) = true) -> tm_in n Z = true -> all n (linst ps sa sb_ hs Z) = true.
Proof.
  intros la lb ia ib ih iZ. assert (at_ : forall l i, all n l = true -> i < length l -> tm_in n (nth i l (var 0)) = true).
  { intros l i al li. rewrite forallb_forall in al. now apply al, nth_In. }
  unfold linst. rewrite !forallb_app. cbn [forallb]. rewrite iZ. repeat (apply andb_true_iff; split); try reflexivity;
    apply forallb_forall; intros x hx; apply in_map_iff in hx as (i & <- & ii); apply in_seq in ii.
  - destruct (carries _); apply at_; auto; lia.
  - apply at_; auto; lia.
  - destruct (carries _) eqn:ci; [apply ih; [lia|exact ci]|]. cbn. apply at_; auto; lia.
Qed.
Lemma linst_length ps (sa sb_ : list (Tm K)) hs Z : length (linst ps sa sb_ hs Z) = S (3 * length ps). Proof. exact (N.linst_len ps sa sb_ hs Z). Qed.
Section List.
Context (ps : list part) (sa sb_ : list (Tm K)) (hs hs' : nat -> Tm K) (Z : Tm K) (uvs : list (Tm K * Tm K)).
Hypothesis two : 2 <= length ps. Hypothesis la : length sa = length ps. Hypothesis lb : length sb_ = length ps.
Lemma lwhisk_subst c s : (forall i, i < length ps -> carries (nth i ps p_const) = true -> subst_tm (hs i) s = hs' i) ->
  subst_tm (lwhisk cell mm ps sa sb_ hs Z uvs c) s = lwhisk cell mm ps (map (fun t => subst_tm t s) sa) (map (fun t => subst_tm t s) sb_) hs' (subst_tm Z s) (map (both s) uvs) (subst_tm c s).
Proof.
  intros hh. unfold lwhisk. rewrite tm_assoc.
  - rewrite N.compose_sb, !map_app, pairs_subst, (linst_subst _ _ _ _ _ _ _ la lb hh), length_map. reflexivity.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. cbn [length]. apply (llvl_scope ps (length uvs) two); [lia|apply Nat.ltb_lt; lia].
Qed.
Lemma ltype_subst s : (forall i, i < length ps -> carries (nth i ps p_const) = true -> subst_tm (hs i) s = hs' i) ->
  subst_ty (ltype cell mm ps sa sb_ hs Z uvs) s = ltype cell mm ps (map (fun t => subst_tm t s) sa) (map (fun t => subst_tm t s) sb_) hs' (subst_tm Z s) (map (both s) uvs).
Proof.
  intros hh. unfold ltype. rewrite (proj1 assoc).
  - rewrite N.compose_sb, !map_app, pairs_subst, (linst_subst _ _ _ _ _ _ _ la lb hh), length_map. reflexivity.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. apply (llvl_scope ps (length uvs) two).
Qed.
Lemma lwhiskP_subst p c s : (forall i, i < length ps -> carries (nth i ps p_const) = true -> subst_tm (hs i) s = hs' i) ->
  subst_tm (lwhiskP cell mm ps p sa sb_ hs Z uvs c) s = lwhiskP cell mm ps p (map (fun t => subst_tm t s) sa) (map (fun t => subst_tm t s) sb_) hs' (subst_tm Z s) (map (both s) uvs) (subst_tm c s).
Proof.
  intros hh. unfold lwhiskP. rewrite tm_assoc.
  - rewrite N.compose_sb, !map_app, pairs_subst, (linst_subst _ _ _ _ _ _ _ la lb hh), length_map. reflexivity.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. cbn [length]. apply (plvl_scope ps p (length uvs) two); [lia|apply Nat.ltb_lt; lia].
Qed.
Lemma ltypeP_subst p s : (forall i, i < length ps -> carries (nth i ps p_const) = true -> subst_tm (hs i) s = hs' i) ->
  subst_ty (ltypeP cell mm ps p sa sb_ hs Z uvs) s = ltypeP cell mm ps p (map (fun t => subst_tm t s) sa) (map (fun t => subst_tm t s) sb_) hs' (subst_tm Z s) (map (both s) uvs).
Proof.
  intros hh. unfold ltypeP. rewrite (proj1 assoc).
  - rewrite N.compose_sb, !map_app, pairs_subst, (linst_subst _ _ _ _ _ _ _ la lb hh), length_map. reflexivity.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. apply (plvl_scope ps p (length uvs) two).
Qed.
Context (n : nat).
Hypothesis ia : all n sa = true. Hypothesis ib : all n sb_ = true. Hypothesis iZ : tm_in n Z = true.
Hypothesis ih : forall i, i < length ps -> carries (nth i ps p_const) = true -> tm_in n (hs i) = true.
Hypothesis iu : Forall (fun uv => tm_in n (fst uv) = true /\ tm_in n (snd uv) = true) uvs.
Lemma lwhisk_scope c : tm_in n c = true -> tm_in n (lwhisk cell mm ps sa sb_ hs Z uvs c) = true.
Proof.
  intros ic. unfold lwhisk. apply tm_scope.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. cbn [length]. apply (llvl_scope ps (length uvs) two); [lia|apply Nat.ltb_lt; lia].
  - rewrite N.sb_in, !forallb_app, linst_scope, pairs_scope by auto. cbn [forallb]. now rewrite ic.
Qed.
Lemma ltype_scope : ty_in n (ltype cell mm ps sa sb_ hs Z uvs) = true.
Proof.
  unfold ltype. apply ty_scope.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. apply (llvl_scope ps (length uvs) two).
  - rewrite N.sb_in, !forallb_app, linst_scope, pairs_scope by auto. reflexivity.
Qed.
Lemma lwhiskP_scope p c : tm_in n c = true -> tm_in n (lwhiskP cell mm ps p sa sb_ hs Z uvs c) = true.
Proof.
  intros ic. unfold lwhiskP. apply tm_scope.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. cbn [length]. apply (plvl_scope ps p (length uvs) two); [lia|apply Nat.ltb_lt; lia].
  - rewrite N.sb_in, !forallb_app, linst_scope, pairs_scope by auto. cbn [forallb]. now rewrite ic.
Qed.
Lemma ltypeP_scope p : ty_in n (ltypeP cell mm ps p sa sb_ hs Z uvs) = true.
Proof.
  unfold ltypeP. apply ty_scope.
  - rewrite N.sb_len, !length_app, linst_length, pairs_length. apply (plvl_scope ps p (length uvs) two).
  - rewrite N.sb_in, !forallb_app, linst_scope, pairs_scope by auto. reflexivity.
Qed.
End List.
Lemma pre_subst Sa Sb hS Tb g s : subst_tm (pre Sa Sb hS Tb g) s = pre (subst_tm Sa s) (subst_tm Sb s) (option_map (fun h => subst_tm h s) hS) (subst_tm Tb s) (subst_tm g s).
Proof. now destruct hS. Qed.
Lemma lpre_subst ps sa sb_ hs hs' Z g s : length sa = length ps -> length sb_ = length ps -> (forall i, i < length ps -> carries (nth i ps p_const) = true -> subst_tm (hs i) s = hs' i) ->
  subst_tm (lpre mm ps sa sb_ hs Z g) s = lpre mm ps (map (fun t => subst_tm t s) sa) (map (fun t => subst_tm t s) sb_) hs' (subst_tm Z s) (subst_tm g s).
Proof.
  intros la lb hh. unfold lpre. set (n := length ps) in *.
  assert (at_ : forall l i, i < length l -> nth i (map (fun t => subst_tm t s) l) (var 0) = subst_tm (nth i l (var 0)) s).
  { intros l i li. rewrite (nth_indep _ (var 0) (subst_tm (var 0) s)) by now rewrite length_map. apply (map_nth (fun t => subst_tm t s)). }
  assert (gen : forall xs cur f, length cur = n -> (forall i, In i xs -> i < n) ->
    let r := fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur, psub_at mm i n cur sa Z f (hs i))
         else (cur, f)) xs (cur, f) in
    (map (fun t => subst_tm t s) (fst r), subst_tm (snd r) s) = fold_left (fun (cf : list (Tm K) * Tm K) i => let '(cur, f) := cf in
         if carries (nth i ps p_const) then (firstn i cur ++ [nth i (map (fun t => subst_tm t s) sa) (var 0)] ++ skipn (S i) cur, psub_at mm i n cur (map (fun t => subst_tm t s) sa) (subst_tm Z s) f (hs' i))
         else (cur, f)) xs (map (fun t => subst_tm t s) cur, subst_tm f s)).
  { induction xs as [|i xs IH]; intros cur f lc below; [reflexivity|]. cbn [fold_left].
    pose proof (below i (or_introl eq_refl)) as il.
    destruct (carries (nth i ps p_const)) eqn:pi; [|apply IH; [exact lc|intros; apply below; now right]].
    rewrite <- (hh _ il pi), at_ by lia.
    replace (psub_at mm i n (map (fun t => subst_tm t s) cur) (map (fun t => subst_tm t s) sa) (subst_tm Z s) (subst_tm f s) (subst_tm (hs i) s))
      with (subst_tm (psub_at mm i n cur sa Z f (hs i)) s)
      by (unfold psub_at; cbn [subst_tm]; rewrite N.compose_sb, !map_app, firstn_map, skipn_map; cbn [map]; now rewrite !at_ by lia).
    replace (firstn i (map (fun t => subst_tm t s) cur) ++ [subst_tm (nth i sa (var 0)) s] ++ skipn (S i) (map (fun t => subst_tm t s) cur))
      with (map (fun t => subst_tm t s) (firstn i cur ++ [nth i sa (var 0)] ++ skipn (S i) cur))
      by (rewrite !map_app, firstn_map, skipn_map; reflexivity).
    apply IH; [|intros; apply below; now right].
    rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia. }
  specialize (gen (seq 0 n) sb_ g lb ltac:(intros i ii; apply in_seq in ii; lia)). cbn zeta in gen.
  rewrite <- gen. reflexivity.
Qed.

(* 3. The towers *)
Lemma at_tgt_subst ds tgt s : Forall (fun l => tm_in (sub_len tgt) (snd (fst l)) = true /\ tm_in (sub_len tgt) (snd l) = true) ds ->
  map (level s) (at_tgt tgt ds) = at_tgt (compose tgt s) ds.
Proof. unfold at_tgt. intros h. rewrite map_map. apply map_ext_in. intros [[d u] w] i. rewrite Forall_forall in h. destruct (h _ i) as [iu iw]. cbn in *. now rewrite !tm_assoc. Qed.
Lemma ends_subst ds s : map (both s) (ends_of ds) = ends_of (map (level s) ds).
Proof. unfold ends_of. rewrite !map_map. apply map_ext. now intros [[d u] w]. Qed.
Lemma dirs_subst ds s : dirs_of (map (level s) ds) = dirs_of ds.
Proof. unfold dirs_of. rewrite map_map. apply map_ext. now intros [[d u] w]. Qed.
Lemma dirs_at_tgt ds tgt : dirs_of (at_tgt tgt ds) = dirs_of ds.
Proof. unfold dirs_of, at_tgt. rewrite map_map. apply map_ext. now intros [[d u] w]. Qed.
Lemma ends_dirs (ds : list (bool * Tm K * Tm K)) : length (ends_of ds) = length (dirs_of ds). Proof. unfold ends_of, dirs_of. now rewrite !length_map. Qed.
Lemma wat_subst Sa Sb hS Tb ds c s : subst_tm (wat cell Sa Sb hS Tb ds c) s =
  wat cell (subst_tm Sa s) (subst_tm Sb s) (option_map (fun h => subst_tm h s) hS) (subst_tm Tb s) (map (level s) ds) (subst_tm c s).
Proof. unfold wat. destruct hS as [h|]; [|reflexivity]. cbn [option_map]. rewrite whiskN_subst by apply ends_dirs. now rewrite ends_subst, dirs_subst. Qed.
Lemma wtower_subst Sa Sb hS Tb s rest : forall ds R W W', (forall x, subst_tm (W x) s = W' (subst_tm x s)) ->
  subst_ty (wtower cell Sa Sb hS Tb ds rest R W) s =
  wtower cell (subst_tm Sa s) (subst_tm Sb s) (option_map (fun h => subst_tm h s) hS) (subst_tm Tb s) (map (level s) ds) (map (level s) rest) (subst_ty R s) W'.
Proof.
  induction rest as [|[[d a] b] rest IH]; intros ds R W W' ww; [reflexivity|]. cbn [wtower map level].
  rewrite (IH _ _ _ (wat cell (subst_tm Sa s) (subst_tm Sb s) (option_map (fun h => subst_tm h s) hS) (subst_tm Tb s) (map (level s) (ds ++ [(d, a, b)])))) by (intros; apply wat_subst).
  rewrite map_app. unfold rel. destruct d; cbn [subst_ty]; now rewrite !ww.
Qed.
Definition levels_in n (ds : list (bool * Tm K * Tm K)) := Forall (fun l => tm_in n (snd (fst l)) = true /\ tm_in n (snd l) = true) ds.
Definition opt_in n (h : option (Tm K)) := match h with Some h => tm_in n h = true | None => True end.
Lemma ends_in n ds : levels_in n ds -> Forall (fun uv => tm_in n (fst uv) = true /\ tm_in n (snd uv) = true) (ends_of ds).
Proof. induction 1 as [|[[d u] w] ds h _ IH]; constructor; auto. Qed.
Lemma wat_scope Sa Sb hS Tb ds c n : tm_in n Sa = true -> tm_in n Sb = true -> opt_in n hS -> tm_in n Tb = true -> levels_in n ds -> tm_in n c = true ->
  tm_in n (wat cell Sa Sb hS Tb ds c) = true.
Proof.
  intros a b h t l ic. unfold wat. destruct hS as [h'|]; [|exact ic]. cbn in h. apply whiskN_scope; [apply ends_dirs| |now apply ends_in|exact ic].
  cbn [forallb]. now rewrite a, b, h, t.
Qed.
Lemma wtower_scope Sa Sb hS Tb n : tm_in n Sa = true -> tm_in n Sb = true -> opt_in n hS -> tm_in n Tb = true -> forall rest ds R W,
  levels_in n ds -> levels_in n rest -> ty_in n R = true -> (forall x, tm_in n x = true -> tm_in n (W x) = true) -> ty_in n (wtower cell Sa Sb hS Tb ds rest R W) = true.
Proof.
  intros a b h t. induction rest as [|[[d u] w] rest IH]; intros ds R W ld lr iR iW; [exact iR|]. cbn [wtower]. inversion lr as [|? ? [iu iw] lr']; subst. cbn [fst snd] in *.
  assert (ld' : levels_in n (ds ++ [(d, u, w)])) by (apply Forall_app; split; [exact ld|constructor; [now split|constructor]]).
  apply IH; auto; [|intros; now apply wat_scope]. unfold rel. destruct d; cbn [ty_in]; now rewrite iR, !iW.
Qed.
Lemma tower_levels e A : forall ds Sr Tg, tower A = Some (ds, Sr, Tg) -> ty_in e A = true -> levels_in e ds.
Proof.
  induction A as [|B IH u w [|g]|B IH u w]; intros ds Sr Tg h i; [discriminate| |rewrite N.tower_gap in h; discriminate|]; cbn [ty_in] in i;
    apply andb_true_iff in i as [iB i]; apply andb_true_iff in i as [iu iw].
  - assert (B = star \/ B <> star) as [->|nb] by (destruct B; [now left|right; discriminate..]); [injection h as <- _ _; constructor|].
    rewrite N.tower_arr_ in h by exact nb. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as <- _ _.
    apply Forall_app; split; [exact (IH _ _ _ eq_refl iB)|repeat constructor; assumption].
  - cbn [tower] in h. destruct (tower B) as [[[ds' S'] T']|]; [|discriminate]. injection h as <- _ _.
    apply Forall_app; split; [exact (IH _ _ _ eq_refl iB)|repeat constructor; assumption].
Qed.
Lemma cells_tower A ds Sr Tg : cshape_of A = Some (c_cells ds Sr Tg) -> tower A = Some (ds, Sr, Tg).
Proof.
  intros h. destruct A as [|B u w|B u w]; [discriminate| |]; rewrite N.cshape_gen in h by discriminate;
    (destruct (tower _) as [[[ds' S'] T']|]; [|discriminate]; destruct ds' as [|x ds']; [discriminate|]; destruct (upright _); [|discriminate]; now injection h as <- <- <-).
Qed.
(* The parts of an entry are in scope *)
Lemma op_in e A Sr Tg : cshape_of A = Some (c_op Sr Tg) -> ty_in e A = true -> tm_in e Sr = true /\ tm_in e Tg = true.
Proof. intros h i. destruct (N.cshape_ends _ _ h) as [ds t]. exact (N.tower_in _ _ _ _ _ t i). Qed.
Lemma cells_in e A ds Sr Tg : cshape_of A = Some (c_cells ds Sr Tg) -> ty_in e A = true -> tm_in e Sr = true /\ tm_in e Tg = true /\ levels_in e ds.
Proof. intros h i. apply cells_tower in h. destruct (N.tower_in _ _ _ _ _ h i). repeat split; auto. exact (tower_levels _ _ _ _ _ h i). Qed.
Lemma args_in e t ts : list_args same mm t = Some ts -> tm_in e t = true -> all e ts = true /\ 2 <= length ts.
Proof.
  intros h i. destruct (N.list_args_form same mm same_sound _ _ h) as (s & -> & l & ->). cbn [tm_in] in i.
  rewrite <- (N.sb_sub_list s), N.sb_in in i. split; [exact i|]. now rewrite Structures.length_sub_list.
Qed.

(* 4. The arguments of (nat), S(h), S(h) ; c, its type, and the type of h_e *)
Lemma fold_subst (f f' : nat -> Tm K) s l : (forall k, In k l -> subst_tm (f k) s = f' k) -> forall r r', compose r s = r' ->
  compose (fold_left (fun a k => sub_extend a (f k)) l r) s = fold_left (fun a k => sub_extend a (f' k)) l r'.
Proof. induction l as [|k l IH]; intros h r r' e; [exact e|]. cbn [fold_left]. apply IH; [intros; apply h; now right|]. cbn [compose]. now rewrite e, (h k (or_introl eq_refl)). Qed.
Lemma fold_scope (f : nat -> Tm K) n l : (forall k, In k l -> tm_in n (f k) = true) -> forall r, sub_in n r = true -> sub_in n (fold_left (fun a k => sub_extend a (f k)) l r) = true.
Proof. induction l as [|k l IH]; intros h r i; [exact i|]. cbn [fold_left]. apply IH; [intros; apply h; now right|]. cbn [sub_in]. now rewrite i, (h k (or_introl eq_refl)). Qed.
Section Act.
(* A is in scope at the first e entries; σ and τ are given at those *)
Context (q e : nat) (E : Ctx K) (src tgt : Sub K) (hm hc : nat -> Tm K).
Hypothesis l_src : e <= sub_len src. Hypothesis l_tgt : e <= sub_len tgt.
(* a place of a list that holds a carrier or a former applied to entries is read as that *)
Lemma carried ts : forall ps i, all_parts st same mm q E ts = Some ps -> carries (nth i ps p_const) = true -> i < length ts ->
  exists p, classify st same mm q E (nth i ts (var 0)) = Some p /\ carries p = true.
Proof.
  induction ts as [|t ts IH]; intros ps i ap ci il; [cbn in il; lia|]. cbn [all_parts] in ap.
  destruct (classify st same mm q E t) as [p|] eqn:c; [|discriminate]. destruct (all_parts st same mm q E ts) as [ps'|] eqn:a; [|destruct p; discriminate].
  assert (ps = p :: ps') as -> by (destruct p; congruence). destruct i as [|i]; [cbn [nth] in *; eauto|]. cbn [nth length] in *. apply (IH _ _ eq_refl ci). lia.
Qed.
Lemma sort_in k : sort_at q E k = true -> tm_in e (@var K k) = true -> q <= k < e.
Proof. intros h i. split; [unfold sort_at in h; apply andb_true_iff in h as [h _]; now apply Nat.leb_le|now apply Nat.ltb_lt]. Qed.
Lemma top_in t : tm_in e t = true -> q <= e -> open_top q t <= e.
Proof. intros i qe. apply open_top_le; [exact qe|]. intros k ik. exact (proj1 (Forall_forall _ _) (proj1 (proj1 (proj2 vars_below) t e) i) k ik). Qed.
Section Move.
Context (s : Sub K) (hm' hc' : nat -> Tm K).
Hypothesis fixed : forall k, k < q -> sub_lookup s k = var k.
Hypothesis hm_s : forall k, q <= k < e -> subst_tm (hm k) s = hm' k.
Hypothesis hc_s : forall k, q <= k < e -> subst_tm (hc k) s = hc' k.
Lemma ids_fixed : compose (ids q) s = ids q.
Proof.
  assert (h : forall m, m <= q -> compose (ids m) s = ids m) by (induction m as [|m IH]; intros le; [reflexivity|cbn [ids compose subst_tm]; rewrite IH, fixed by lia; reflexivity]).
  now apply h.
Qed.
Lemma prefix_args_subst j p : j <= e ->
  compose (prefix_args q E j src tgt hm hc p) s = prefix_args q E j (compose src s) (compose tgt s) hm' hc' (subst_tm p s).
Proof.
  intros le. unfold prefix_args. cbn [compose]. f_equal. apply fold_subst.
  - intros k ik. apply in_seq in ik. destruct (lookup E k) as [[| |]|]; first [apply hm_s|apply hc_s]; lia.
  - apply fold_subst; [intros k ik; apply in_seq in ik; symmetry; apply lookup_compose; lia|].
    apply fold_subst; [intros k ik; apply in_seq in ik; symmetry; apply lookup_compose; lia|exact ids_fixed].
Qed.
Hypothesis qe : q <= e.
Lemma shat_subst t : tm_in e t = true ->
  option_map (fun h => subst_tm h s) (shat st same mm q E src tgt hm hc t) = shat st same mm q E (compose src s) (compose tgt s) hm' hc' t.
Proof.
  intros it. unfold shat. destruct (classify st same mm q E t) as [[k| |]|] eqn:c; try reflexivity; cbn [option_map]; f_equal.
  - destruct (N.classify_sort _ _ _ _ _ _ _ c) as [-> h]. now apply hm_s, sort_in.
  - cbn [subst_tm]. f_equal. rewrite prefix_args_subst by now apply top_in.
    f_equal. change (one (subst_tm (subst_tm t src) s) = one (subst_tm t (compose src s))). now rewrite (tm_assoc t src s (tm_more _ _ _ l_src it)).
Qed.
Lemma lmaps_subst ts ps i : all_parts st same mm q E ts = Some ps -> all e ts = true -> i < length ps -> carries (nth i ps p_const) = true ->
  subst_tm (lmaps st same mm q E src tgt hm hc ts i) s = lmaps st same mm q E (compose src s) (compose tgt s) hm' hc' ts i.
Proof.
  intros ap its il ci. unfold lmaps. rewrite (N.all_parts_len _ _ _ _ _ _ _ ap) in il. assert (it : tm_in e (nth i ts (var 0)) = true) by (rewrite forallb_forall in its; now apply its, nth_In).
  pose proof (shat_subst _ it) as h. rewrite <- h. destruct (shat st same mm q E src tgt hm hc _) eqn:no; [reflexivity|]. exfalso.
  destruct (carried _ _ _ ap ci il) as (p & c1 & c2). unfold shat in no. rewrite c1 in no. now destruct p.
Qed.
Lemma each_subst r ts : e <= sub_len r -> all e ts = true -> map (fun t => subst_tm t s) (map (fun t => subst_tm t r) ts) = map (fun t => subst_tm t (compose r s)) ts.
Proof. intros l i. rewrite map_map. apply map_ext_in. intros t it. apply tm_assoc, (tm_more _ _ _ l). rewrite forallb_forall in i. now apply i. Qed.
Lemma tgt_levels ds : levels_in e ds -> levels_in (sub_len tgt) ds.
Proof. intros h. eapply Forall_impl; [|exact h]. intros [[d u] w] [a b]. split; now apply (tm_more e). Qed.
Theorem whisk_subst A c : ty_in e A = true ->
  subst_tm (whisk st cell same mm q E src tgt hm hc A c) s = whisk st cell same mm q E (compose src s) (compose tgt s) hm' hc' A (subst_tm c s).
Proof.
  intros iA. unfold whisk. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity.
  - destruct (op_in _ _ _ _ sh iA) as [iS iT].
    assert (easy_ : subst_tm (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) c) s =
      pre (subst_tm Sr (compose src s)) (subst_tm Sr (compose tgt s)) (shat st same mm q E (compose src s) (compose tgt s) hm' hc' Sr) (subst_tm Tg (compose tgt s)) (subst_tm c s)).
    { rewrite pre_subst, shat_subst, !tm_assoc by first [exact iS|eapply tm_more; eassumption]. reflexivity. }
    destruct (classify st same mm q E Sr); [exact easy_|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|exact easy_]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|exact easy_]. destruct (args_in _ _ _ la iS) as [its two].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    rewrite (lpre_subst _ _ _ _ (lmaps st same mm q E (compose src s) (compose tgt s) hm' hc' ts)) by (rewrite ?length_map; auto; intros; now apply (lmaps_subst ts ps)).
    now rewrite !each_subst, tm_assoc by first [assumption|eapply tm_more; eassumption].
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply tgt_levels in iD.
    assert (easy_ : subst_tm (match shat st same mm q E src tgt hm hc Sr with
        | Some h => whiskN cell (dirs_of ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c | None => c end) s =
      match shat st same mm q E (compose src s) (compose tgt s) hm' hc' Sr with
        | Some h => whiskN cell (dirs_of ds) (subst_tm Sr (compose src s)) (subst_tm Sr (compose tgt s)) h (subst_tm Tg (compose tgt s)) (ends_of (at_tgt (compose tgt s) ds)) (subst_tm c s) | None => subst_tm c s end).
    { rewrite <- shat_subst by exact iS. destruct (shat st same mm q E src tgt hm hc Sr); cbn [option_map]; [|reflexivity].
      rewrite whiskN_subst by now rewrite ends_dirs, dirs_at_tgt. rewrite ends_subst, at_tgt_subst, !tm_assoc by first [exact iD|eapply tm_more; eassumption]. reflexivity. }
    destruct (classify st same mm q E Sr); [exact easy_|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|exact easy_]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|exact easy_]. destruct (args_in _ _ _ la iS) as [its two].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    destruct (all_eqv ds); [rewrite (lwhisk_subst _ _ _ _ (lmaps st same mm q E (compose src s) (compose tgt s) hm' hc' ts)) by (rewrite ?length_map; auto; try lia; intros; now apply (lmaps_subst ts ps))
      |rewrite (lwhiskP_subst _ _ _ _ (lmaps st same mm q E (compose src s) (compose tgt s) hm' hc' ts)) by (rewrite ?length_map; auto; try lia; intros; now apply (lmaps_subst ts ps))];
    now rewrite !each_subst, ends_subst, at_tgt_subst, tm_assoc by first [assumption|eapply tm_more; eassumption].
Qed.
Theorem ctype_subst A : ty_in e A = true ->
  subst_ty (ctype st cell same mm q E src tgt hm hc A) s = ctype st cell same mm q E (compose src s) (compose tgt s) hm' hc' A.
Proof.
  intros iA. unfold ctype. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity.
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. cbn [subst_ty]. now rewrite !tm_assoc by (eapply tm_more; eassumption).
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply tgt_levels in iD. cbv zeta.
    assert (easy_ : subst_ty (wtower cell (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) [] (at_tgt tgt ds)
        (arr star (subst_tm Sr src) (subst_tm Tg tgt)) (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt))) s =
      wtower cell (subst_tm Sr (compose src s)) (subst_tm Sr (compose tgt s)) (shat st same mm q E (compose src s) (compose tgt s) hm' hc' Sr) (subst_tm Tg (compose tgt s)) [] (at_tgt (compose tgt s) ds)
        (arr star (subst_tm Sr (compose src s)) (subst_tm Tg (compose tgt s))) (pre (subst_tm Sr (compose src s)) (subst_tm Sr (compose tgt s)) (shat st same mm q E (compose src s) (compose tgt s) hm' hc' Sr) (subst_tm Tg (compose tgt s)))).
    { rewrite (wtower_subst _ _ _ _ _ _ _ _ _ _ (fun x => pre_subst _ _ _ _ x s)). rewrite shat_subst, at_tgt_subst by assumption. cbn [subst_ty map]. now rewrite !tm_assoc by (eapply tm_more; eassumption). }
    destruct (classify st same mm q E Sr); [exact easy_|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|exact easy_]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|exact easy_]. destruct (args_in _ _ _ la iS) as [its two].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    destruct (all_eqv ds); [rewrite (ltype_subst _ _ _ _ (lmaps st same mm q E (compose src s) (compose tgt s) hm' hc' ts)) by (rewrite ?length_map; auto; try lia; intros; now apply (lmaps_subst ts ps))
      |rewrite (ltypeP_subst _ _ _ _ (lmaps st same mm q E (compose src s) (compose tgt s) hm' hc' ts)) by (rewrite ?length_map; auto; try lia; intros; now apply (lmaps_subst ts ps))];
    now rewrite !each_subst, ends_subst, at_tgt_subst, tm_assoc by first [assumption|eapply tm_more; eassumption].
Qed.
End Move.
Section Scope.
Context (n : nat).
Hypothesis i_src : sub_in n src = true. Hypothesis i_tgt : sub_in n tgt = true. Hypothesis qn : q <= n. Hypothesis qe : q <= e.
Hypothesis i_hm : forall k, q <= k < e -> tm_in n (hm k) = true.
Hypothesis i_hc : forall k, q <= k < e -> tm_in n (hc k) = true.
Lemma at_src t : tm_in e t = true -> tm_in n (subst_tm t src) = true. Proof. intros i. apply tm_scope; [exact (tm_more _ _ _ l_src i)|exact i_src]. Qed.
Lemma at_tgt_in t : tm_in e t = true -> tm_in n (subst_tm t tgt) = true. Proof. intros i. apply tm_scope; [exact (tm_more _ _ _ l_tgt i)|exact i_tgt]. Qed.
Lemma prefix_args_scope j p : j <= e -> tm_in n p = true -> sub_in n (prefix_args q E j src tgt hm hc p) = true.
Proof.
  intros le ip. unfold prefix_args. cbn [sub_in]. rewrite ip, andb_true_r. apply fold_scope.
  - intros k ik. apply in_seq in ik. destruct (lookup E k) as [[| |]|]; first [apply i_hm|apply i_hc]; lia.
  - apply fold_scope; [intros k ik; apply in_seq in ik; apply at_tgt_in, Nat.ltb_lt; lia|].
    apply fold_scope; [intros k ik; apply in_seq in ik; apply at_src, Nat.ltb_lt; lia|now apply ids_in].
Qed.
Lemma shat_scope t : tm_in e t = true -> opt_in n (shat st same mm q E src tgt hm hc t).
Proof.
  intros it. unfold shat. destruct (classify st same mm q E t) as [[k| |]|] eqn:c; cbn [opt_in]; try exact I.
  - destruct (N.classify_sort _ _ _ _ _ _ _ c) as [-> h]. now apply i_hm, sort_in.
  - cbn [tm_in]. apply prefix_args_scope; [now apply top_in|]. cbn. now rewrite at_src.
Qed.
Lemma lmaps_scope ts ps i : all_parts st same mm q E ts = Some ps -> all e ts = true -> i < length ps -> carries (nth i ps p_const) = true ->
  tm_in n (lmaps st same mm q E src tgt hm hc ts i) = true.
Proof.
  intros ap its il ci. unfold lmaps. rewrite (N.all_parts_len _ _ _ _ _ _ _ ap) in il. assert (it : tm_in e (nth i ts (var 0)) = true) by (rewrite forallb_forall in its; now apply its, nth_In).
  pose proof (shat_scope _ it) as h. destruct (shat st same mm q E src tgt hm hc _) eqn:no; [exact h|]. exfalso.
  destruct (carried _ _ _ ap ci il) as (p & c1 & c2). unfold shat in no. rewrite c1 in no. now destruct p.
Qed.
Lemma each_scope (r : Sub K) ts : (forall t, tm_in e t = true -> tm_in n (subst_tm t r) = true) -> all e ts = true -> all n (map (fun t => subst_tm t r) ts) = true.
Proof. intros h i. apply forallb_forall. intros x hx. apply in_map_iff in hx as (t & <- & it). apply h. rewrite forallb_forall in i. now apply i. Qed.
Lemma tgt_levels_in ds : levels_in e ds -> levels_in n (at_tgt tgt ds).
Proof. induction 1 as [|[[d u] w] ds [a b] _ IH]; [constructor|]. constructor; [split; now apply at_tgt_in|exact IH]. Qed.
Theorem whisk_scope A c : ty_in e A = true -> tm_in n c = true -> tm_in n (whisk st cell same mm q E src tgt hm hc A c) = true.
Proof.
  intros iA ic. unfold whisk. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try exact ic.
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. pose proof (shat_scope _ iS) as ih.
    assert (easy_ : tm_in n (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) c) = true).
    { destruct (shat st same mm q E src tgt hm hc Sr); [|exact ic]. cbn in *. now rewrite at_src, !at_tgt_in, ih, ic. }
    destruct (classify st same mm q E Sr); [exact easy_|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|exact easy_]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|exact easy_]. destruct (args_in _ _ _ la iS) as [its two].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    apply N.lpre_in; rewrite ?length_map; auto; [apply each_scope; auto using at_src|apply each_scope; auto using at_tgt_in|now apply at_tgt_in|].
    intros i ci. apply (lmaps_scope ts ps); auto. destruct (Nat.lt_ge_cases i (length ps)) as [l|g]; [exact l|rewrite nth_overflow in ci by exact g; discriminate].
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply tgt_levels_in, ends_in in iD. pose proof (shat_scope _ iS) as ih.
    assert (easy_ : tm_in n (match shat st same mm q E src tgt hm hc Sr with
        | Some h => whiskN cell (dirs_of ds) (subst_tm Sr src) (subst_tm Sr tgt) h (subst_tm Tg tgt) (ends_of (at_tgt tgt ds)) c | None => c end) = true).
    { destruct (shat st same mm q E src tgt hm hc Sr); [|exact ic]. cbn [opt_in] in ih. apply whiskN_scope; auto; [now rewrite ends_dirs, dirs_at_tgt|].
      cbn [forallb]. now rewrite at_src, !at_tgt_in, ih. }
    destruct (classify st same mm q E Sr); [exact easy_|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|exact easy_]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|exact easy_]. destruct (args_in _ _ _ la iS) as [its two].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    destruct (all_eqv ds); [apply lwhisk_scope|apply lwhiskP_scope]; rewrite ?length_map; auto; first [lia|solve [apply each_scope; auto using at_src]|solve [apply each_scope; auto using at_tgt_in]|now apply at_tgt_in|intros i il ci; now apply (lmaps_scope ts ps)].
Qed.
Theorem ctype_scope A : ty_in e A = true -> ty_in n (ctype st cell same mm q E src tgt hm hc A) = true.
Proof.
  intros iA. unfold ctype. destruct (cshape_of A) as [[|Sr Tg|ds Sr Tg]|] eqn:sh; try reflexivity.
  - destruct (op_in _ _ _ _ sh iA) as [iS iT]. cbn [ty_in]. now rewrite at_src, at_tgt_in.
  - destruct (cells_in _ _ _ _ _ sh iA) as (iS & iT & iD). apply tgt_levels_in in iD. pose proof (shat_scope _ iS) as ih. cbv zeta.
    assert (easy_ : ty_in n (wtower cell (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt) [] (at_tgt tgt ds)
        (arr star (subst_tm Sr src) (subst_tm Tg tgt)) (pre (subst_tm Sr src) (subst_tm Sr tgt) (shat st same mm q E src tgt hm hc Sr) (subst_tm Tg tgt))) = true).
    { apply wtower_scope; auto using at_src, at_tgt_in; [constructor|cbn [ty_in]; now rewrite at_src, at_tgt_in|].
      intros x ix. destruct (shat st same mm q E src tgt hm hc Sr); [|exact ix]. cbn in *. now rewrite at_src, !at_tgt_in, ih, ix. }
    destruct (classify st same mm q E Sr); [exact easy_|]. destruct (list_parts st same mm q E Sr) as [ps|] eqn:lp; [|exact easy_]. unfold list_parts in lp.
    destruct (list_args same mm Sr) as [ts|] eqn:la; [|exact easy_]. destruct (args_in _ _ _ la iS) as [its two].
    pose proof (N.all_parts_len _ _ _ _ _ _ _ lp) as lps.
    destruct (all_eqv ds); [apply ltype_scope|apply ltypeP_scope]; rewrite ?length_map; auto using ends_in; first [lia|solve [apply each_scope; auto using at_src]|solve [apply each_scope; auto using at_tgt_in]|now apply at_tgt_in|intros i il ci; now apply (lmaps_scope ts ps)].
Qed.
End Scope.
End Act.

(* 5. The type of h_e *)
Lemma one_f_scope f q E k : ctx_in E = true -> q <= k -> tm_in (S k) (one_f st cell same mm f q E k) = true.
Proof.
  intros sc. revert k. induction f as [|f IH]; intros k qk; [apply Nat.ltb_lt; lia|]. cbn [one_f].
  destruct (lookup E k) as [B|] eqn:l; [|apply Nat.ltb_lt; lia].
  assert (h : tm_in (S k) (former (st (mk_st s_nat_beta true q 0)) (nat_head st cell same mm q E k B)
    (sub_extend (ids k) (whisk st cell same mm q E (ids k) (ids k) (fun m => one (var m)) (one_f st cell same mm f q E) B (var k)))) = true).
  { cbn [tm_in sub_in]. rewrite ids_in by lia. cbn [andb]. apply (whisk_scope q k); rewrite ?ids_len; auto; try (apply ids_in; lia); try lia.
    - intros m lm. cbn. apply Nat.leb_le. lia.
    - intros m lm. apply (tm_more (S m)); [lia|apply IH; lia].
    - exact (lookup_in _ _ _ sc l).
    - apply Nat.ltb_lt. lia. }
  destruct B; [cbn; apply Nat.leb_le; lia|exact h|exact h].
Qed.
Lemma one_at_scope q E k : ctx_in E = true -> q <= k -> tm_in (S k) (one_at st cell same mm q E k) = true. Proof. apply one_f_scope. Qed.
Section Component.
Context (q e : nat) (E : Ctx K) (A : Ty K) (src tgt : Sub K) (hm hc : nat -> Tm K).
Hypothesis sc : ctx_in E = true. Hypothesis qe : q <= e. Hypothesis iA : ty_in e A = true.
Hypothesis l_src : e < sub_len src. Hypothesis l_tgt : e < sub_len tgt.
Theorem comp_ty_subst s hm' hc' : (forall k, k < q -> sub_lookup s k = var k) ->
  (forall k, q <= k < e -> subst_tm (hm k) s = hm' k) -> (forall k, q <= k < e -> subst_tm (hc k) s = hc' k) ->
  subst_ty (comp_ty st cell same mm q E e A src tgt hm hc) s = comp_ty st cell same mm q E e A (compose src s) (compose tgt s) hm' hc'.
Proof.
  intros f m c. unfold comp_ty. cbv zeta. cbn [subst_ty subst_tm].
  rewrite (ctype_subst q e E src tgt hm hc ltac:(lia) ltac:(lia) s hm' hc' f m c qe A iA).
  rewrite (whisk_subst q e E src tgt hm hc ltac:(lia) ltac:(lia) s hm' hc' f m c qe A _ iA).
  rewrite (prefix_args_subst q e E src tgt hm hc ltac:(lia) ltac:(lia) s hm' hc' f m c e _ (le_n _)).
  rewrite (whisk_subst q e E src src _ _ ltac:(lia) ltac:(lia) s (fun k => one (subst_tm (var k) (compose src s))) (fun k => subst_tm (one_at st cell same mm q E k) (compose src s)) f).
  - cbn [subst_tm]. rewrite !lookup_compose by lia. reflexivity.
  - intros k lk. change (one (subst_tm (subst_tm (var k) src) s) = one (subst_tm (var k) (compose src s))). f_equal. apply tm_assoc. apply Nat.ltb_lt. lia.
  - intros k lk. apply tm_assoc. apply (tm_more (S k)); [lia|]. apply one_at_scope; [exact sc|lia].
  - exact qe.
  - exact iA.
Qed.
Theorem comp_ty_scope n : sub_in n src = true -> sub_in n tgt = true -> q <= n ->
  (forall k, q <= k < e -> tm_in n (hm k) = true) -> (forall k, q <= k < e -> tm_in n (hc k) = true) ->
  ty_in n (comp_ty st cell same mm q E e A src tgt hm hc) = true.
Proof.
  intros i1 i2 qn im ic. unfold comp_ty. cbv zeta. cbn [ty_in tm_in].
  rewrite (ctype_scope q e E src tgt hm hc) by (auto; lia). rewrite (prefix_args_scope q e E src tgt hm hc); auto; try lia.
  - cbn [andb]. apply (whisk_scope q e); auto; try lia. apply tm_scope; [apply Nat.ltb_lt; lia|exact i2].
  - apply (whisk_scope q e); auto; try lia.
    + intros k lk. cbn. apply lookup_scope; [exact i1|lia].
    + intros k lk. apply tm_scope; [|exact i1]. apply (tm_more (S k)); [lia|]. apply one_at_scope; [exact sc|lia].
    + apply tm_scope; [apply Nat.ltb_lt; lia|exact i1].
Qed.
End Component.
End Subst.
Print Assumptions comp_ty_subst. Print Assumptions comp_ty_scope.
