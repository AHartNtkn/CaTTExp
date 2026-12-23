(* The words of SortedWords.v, of arrows and cells of type ≡, have the normal form of
   Surface/NormalForm.v as kernel terms: words that are equal through typed words
   have the same normal form ([equal_forms], [equal_words]).

   [plain_tm] reads ≡ as →, a term of the coherence rule as the coherence of its own
   context and type, and |c| as c. It takes the composites of SortedWords.v to those of
   Surface/Words.v ([plain_join]), refl to the identity ([plain_refl]) and |c| to c ([plain_bar]).
   It commutes with substitution, and the plain reading of a typed term determines that of its
   type ([plain_unique]). So the theorem of Surface/WordTerms.v about words of arrows applies.
   The laws (u) and (i≡) become equalities, as in Surface/TwoSorts.v.

   The atoms are the variables of a context, and their faces have to be words
   ([faces]). Typing is that of the kernel, so faces meet literally. Not here: the same for
   words typed in T_≈. The converse, that words of one sort with one normal form are equal, is in
   SortedSurface.v. The normal form forgets the sort: refl_c and 1_c have the same one. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia Eqdep_dec.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractDeep Core.ContractOrder Core.Variables Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.ContractShapes Core.ContractDualSide Core.PairContexts Core.Raise Core.Words Core.SortedWords Core.SortedComposites Core.SortedTyped.
From CaTTExp Require Surface.NormalForm Surface.NormalFormSound Surface.WordTerms Surface.TwoSorts.
Import ListNotations.
Local Abbreviation id := (fun i : nat => i).
Module TS := CaTTExp.Surface.TwoSorts.

Section Forms.
Context {K : Type} (rule : coh_name -> K) (T : table K).
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Abbreviation same := (same_name K T).
Local Abbreviation N := (name K).
Local Abbreviation ok_ctx := (ok_ctx K T). Local Abbreviation ok_ty := (ok_ty K T). Local Abbreviation ok_tm := (ok_tm K T). Local Abbreviation ok_sub := (ok_sub K T).
Local Abbreviation cell := (@cell K).

(* ** The plain reading *)
(* |c| is a coherence from t to u over a context whose last entry is t ≡ u *)
Definition is_bar (D : Ctx K) (A : Ty K) : bool := match D with extend _ (eqv C t u) => eqb_ty K same (arr C t u) A | _ => false end.
Definition last_tm (s : Old.Sub N) : Old.Tm N := match s with Old.sub_extend _ t => t | Old.sub_empty => Old.cst eqv_name end.
Fixpoint plain_ty (A : Ty K) : Old.Ty N := match A with
  | star => Old.star | arrg B t u _ | eqv B t u => Old.arr (plain_ty B) (plain_tm t) (plain_tm u) end
with plain_tm (t : Tm K) : Old.Tm N := match t with
  | var i => Old.var i
  | coh D A s => Old.coh (plain_ctx D) (plain_ty A) (plain_sub s)
  | former k ix s => match ix with
    | d_ctx D [] (d_ty A (d_ctx _ [] (d_ty _ (d_sub _ d_nil)))) => if same k (rule plain_name) then (if is_bar D A then last_tm (plain_sub s) else Old.coh (plain_ctx D) (plain_ty A) (plain_sub s))
        else Old.former (term_name k ix) Old.d_nil (plain_sub s)
    | _ => Old.former (term_name k ix) Old.d_nil (plain_sub s) end end
with plain_ctx (G : Ctx K) : Old.Ctx N := match G with empty => Old.empty | extend G A => Old.extend (plain_ctx G) (plain_ty A) end
with plain_sub (s : Sub K) : Old.Sub N := match s with sub_empty => Old.sub_empty | sub_extend s t => Old.sub_extend (plain_sub s) (plain_tm t) end.
Definition plain_cell (c : cell) : @W.cell N := (plain_ty (fst c), plain_tm (snd c)).

(* What the reading does with a former *)
Inductive reading (k : K) (ix : Data K) : Prop :=
| read_bar D C t u G0 A0 keep : k = rule plain_name -> ix = index (extend D (eqv C t u)) (arr C t u) G0 A0 keep -> (forall s, plain_tm (former k ix s) = last_tm (plain_sub s)) -> reading k ix
| read_coh D A G0 A0 keep : k = rule plain_name -> ix = index D A G0 A0 keep -> (forall s, plain_tm (former k ix s) = Old.coh (plain_ctx D) (plain_ty A) (plain_sub s)) -> reading k ix
| read_other : (forall s, plain_tm (former k ix s) = Old.former (term_name k ix) Old.d_nil (plain_sub s)) -> reading k ix.
Lemma readings k ix : reading k ix.
Proof.
  destruct ix as [|D [|] [|? ? ?|A [|G0 [|] [|? ? ?|A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try (apply read_other; reflexivity).
  destruct (same k (rule plain_name)) eqn:e; [|apply read_other; intros s; cbn [plain_tm]; now rewrite e]. pose proof (same_name_sound K T _ _ e) as ->.
  destruct (is_bar D A) eqn:b.
  - unfold is_bar in b. destruct D as [|D [|?|C t u]]; try discriminate. destruct (eqb_sound K same (same_name_sound K T)) as [sound _]. apply sound in b. subst A.
    eapply read_bar; [reflexivity|reflexivity|]. intros s. cbn [plain_tm is_bar index]. now rewrite e, (proj1 (eqb_refl K same name_refl)).
  - eapply read_coh; [reflexivity|reflexivity|]. intros s. cbn [plain_tm index]. now rewrite e, b.
Qed.
Lemma plain_sub_len s : Old.sub_len _ (plain_sub s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma plain_ctx_len G : Old.len (plain_ctx G) = len G. Proof. induction G; cbn; auto. Qed.
Lemma plain_lookup G i : Old.lookup (plain_ctx G) i = option_map plain_ty (lookup G i).
Proof. induction G as [|G IH A]; cbn; auto. rewrite plain_ctx_len. destruct (Nat.eqb i (len G)); auto. Qed.
Lemma plain_sub_lookup s i : Old.sub_lookup _ (plain_sub s) i = plain_tm (sub_lookup s i).
Proof. induction s as [|s IH t]; cbn; auto. rewrite plain_sub_len. destruct (Nat.eqb i (sub_len s)); auto. Qed.
Lemma plain_subst : (forall A s, plain_ty (subst_ty A s) = Old.subst_ty (plain_ty A) (plain_sub s)) /\ (forall t s, plain_tm (subst_tm t s) = Old.subst_tm _ (plain_tm t) (plain_sub s)) /\
  (forall r s, plain_sub (compose r s) = Old.compose _ (plain_sub r) (plain_sub s)).
Proof.
  apply syntax_ind.
  - reflexivity.
  - intros A IA t It u Iu g s. cbn. now rewrite IA, It, Iu.
  - intros A IA t It u Iu s. cbn. now rewrite IA, It, Iu.
  - intros i s. symmetry. apply plain_sub_lookup.
  - intros D A s Is r. cbn. now rewrite Is.
  - intros k ix s Is r. cbn [subst_tm]. destruct (readings k ix) as [D C t u G0 A0 keep _ _ e|D A G0 A0 keep _ _ e|e]; rewrite !e, Is; try reflexivity. now destruct (plain_sub s).
  - reflexivity.
  - intros s Is t It r. cbn. now rewrite Is, It.
Qed.
Lemma plain_dim A : Old.dim _ (plain_ty A) = dim A. Proof. induction A; cbn; auto. Qed.
Lemma plain_cdim c : W.cdim (plain_cell c) = cdim c. Proof. apply plain_dim. Qed.
Lemma plain_boundary A : W.boundary (plain_ty A) = map plain_tm (boundary A).
Proof. induction A as [|B IH t u|B IH t u]; cbn; auto; now rewrite IH, map_app. Qed.
Lemma plain_tower c : W.tower (plain_cell c) = map plain_tm (tower c).
Proof. unfold W.tower, tower. cbn. now rewrite plain_boundary, map_app. Qed.
Lemma plain_list ts s : plain_sub (of_list ts s) = W.of_list (map plain_tm ts) (plain_sub s).
Proof. revert s. induction ts as [|t ts IH]; intros s; [reflexivity|]. exact (IH (sub_extend s t)). Qed.
Lemma plain_glue k c d : plain_sub (glue_sub k (tower c) (tower d)) = W.glue_sub k (W.tower (plain_cell c)) (W.tower (plain_cell d)).
Proof. unfold glue_sub, W.glue_sub. now rewrite !plain_tower, plain_list, map_app, skipn_map. Qed.

(* ** The shapes *)
Lemma plain_level m j A t u : plain_ty (cell_ty m j A t u) = Old.arr (plain_ty A) (plain_tm t) (plain_tm u).
Proof. unfold cell_ty. now destruct (m <=? j). Qed.
Lemma plain_globe m f n : plain_ty (globe m f n) = W.globe f n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe W.globe]. now rewrite plain_level, IH. Qed.
Lemma plain_disk m n : plain_ctx (disk m n) = W.disk n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [disk W.disk plain_ctx]. now rewrite IH, !plain_globe. Qed.
Lemma plain_glued m k p q : plain_ctx (glued m k p q) = W.glued k p q.
Proof. unfold glued, W.glued. induction (q - k) as [|n IH]; [apply plain_disk|]. cbn [glued_from W.glued_from plain_ctx]. now rewrite IH, !plain_globe. Qed.
Lemma plain_face k p q side : plain_sub (SortedWords.face_sub k p q side) = W.face_sub k p q side.
Proof.
  unfold SortedWords.face_sub, W.face_sub, W.glue_sub, W.disk_names, vars, arguments. cbv zeta. rewrite <- of_list_arguments, plain_list, map_map. cbn [plain_tm plain_sub].
  f_equal. rewrite app_assoc, map_app. f_equal. now rewrite <- skipn_map, map_map.
Qed.
(* A coherence over a context that contracts, whose type is ≡ *)
Lemma plain_coh D A s c B t u : contraction rule all D = Some c -> A = eqv B t u -> plain_tm (coh_ rule D A s) = Old.coh (plain_ctx D) (plain_ty A) (plain_sub s).
Proof.
  intros found ->. unfold coh_, coherence. unfold contraction in found. rewrite found. cbn [option_map]. destruct (arranged c) as [[G k] l]. cbn [plain_tm index]. rewrite name_refl.
  assert (no : is_bar D (eqv B t u) = false) by (unfold is_bar; destruct D as [|D [|?|C v w]]; reflexivity). now rewrite no.
Qed.
Lemma plain_head m k p q A s : 0 < m -> k < p -> k < q -> (m <= Nat.max p q -> exists B t u, A = eqv B t u) -> plain_tm (head rule m k p q A s) = Old.coh (W.glued k p q) (plain_ty A) (plain_sub s).
Proof.
  intros pos lt lt' shape. unfold head. destruct (Nat.leb_spec m (Nat.max p q)) as [big|small]; [|cbn [plain_tm]; now rewrite plain_glued].
  destruct (shape big) as (B & t & u & e). destruct m as [|M]; [lia|].
  destruct (glued_pairs rule M T rows name_refl k p q lt lt') as [r [pr _]]. destruct (contraction_pairs rule T rows plain name_refl _ _ _ pr) as [l [c _]]. rewrite <- raised_glued in c.
  rewrite (plain_coh _ _ _ _ B t u c e). now rewrite plain_glued.
Qed.
Lemma composite_eqv m fuel k p q : k < p -> k < q -> p + q <= fuel -> m <= Nat.max p q -> exists B t u, composite_type rule m fuel k p q = eqv B t u.
Proof.
  intros lt lt' enough big. destruct fuel as [|fuel]; [lia|]. cbn [composite_type]. destruct (Nat.eqb_spec p (S k)) as [e|n], (Nat.eqb_spec q (S k)) as [e'|n']; cbn [andb]; cbv zeta; unfold cell_ty; rewrite (proj2 (Nat.leb_le _ _)) by lia; eauto.
Qed.
Lemma plain_composite m fuel k p q : 0 < m -> k < p -> k < q -> p + q <= fuel -> plain_ty (composite_type rule m fuel k p q) = W.composite_type fuel k p q.
Proof.
  intros pos. revert p q. induction fuel as [|fuel IH]; intros p q lt lt' enough; [reflexivity|]. cbn [composite_type].
  destruct (W.composite_type_step (K := N) fuel k p q lt lt') as [(-> & -> & ->)|(low1 & low2 & ->)].
  - rewrite Nat.eqb_refl. cbn [andb]. now rewrite plain_level, plain_globe.
  - assert (no : (p =? S k) && (q =? S k) = false) by (apply andb_false_iff; rewrite !Nat.eqb_neq; unfold W.first_face, W.second_face in *; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia). rewrite no.
    assert (drop : W.first_face p q + W.second_face p q <= fuel) by (unfold W.first_face, W.second_face in *; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); lia).
    cbv zeta. rewrite plain_level, (proj1 plain_subst), !plain_head, !plain_face, IH by (auto; intros; now apply composite_eqv). reflexivity.
Qed.
Lemma sort_pos (A : Ty K) : 0 < sort A. Proof. induction A as [| |B IH t u]; cbn; try lia. destruct (has_arrows B); lia. Qed.
Theorem plain_join k (c d : cell) : k < cdim c -> k < cdim d -> plain_cell (join rule k c d) = W.comp k (plain_cell c) (plain_cell d).
Proof.
  intros lt lt'. unfold join, W.comp. cbv zeta. rewrite !plain_cdim, <- plain_glue. unfold plain_cell at 1. cbn [fst snd]. fold (join_sort c d).
  assert (pos : 0 < join_sort c d) by (unfold join_sort; destruct (_ <? _); apply sort_pos).
  assert (e : plain_ty (glued_type rule (join_sort c d) k (cdim c) (cdim d)) = W.glued_type k (cdim c) (cdim d)) by now apply plain_composite.
  unfold composite. now rewrite (proj1 plain_subst), plain_head, e by (auto; intros; now apply composite_eqv).
Qed.
Lemma plain_one (c : cell) : plain_cell (one c) = W.one (plain_cell c).
Proof.
  unfold one, W.one. cbv zeta. rewrite plain_cdim, plain_tower. unfold plain_cell at 1. cbn [fst snd plain_tm]. rewrite (proj1 plain_subst), plain_list. cbn [plain_sub].
  assert (g : forall f n, plain_ty (Dag.lift_ty (W.globe f n)) = W.globe f n) by (intros f; induction n as [|n IH]; [reflexivity|]; cbn; now rewrite IH).
  assert (d : forall n, plain_ctx (Dag.lift_ctx (W.disk n)) = W.disk n) by (induction n as [|n IH]; [reflexivity|]; cbn [W.disk Dag.lift_ctx plain_ctx]; now rewrite IH, !g).
  assert (u : forall n, plain_ty (Dag.lift_ty (W.unit_type n)) = W.unit_type n) by (intros n; unfold W.unit_type; cbn; now rewrite g). now rewrite d, u.
Qed.

(* refl and |·| need the shape of the type: levels →, then levels ≡ *)
Lemma proper_shape (A : Ty K) : proper A = true -> exists m k, generic A = shape m k /\ dim A = m + k /\ len (poles A) = (m + k) + (m + k) /\ poles A = poles (shape m k).
Proof.
  induction A as [|B IH t u [|gg]|B IH t u]; cbn [proper]; try discriminate; intros h.
  - now exists 0, 0.
  - destruct (arrows_shape (arr B t u) h) as (m & g & d & l). exists m, 0. rewrite !Nat.add_0_r. repeat split; auto. cbn [shape]. rewrite <- g. unfold generic, poles. symmetry.
    clear - h. enough (all : forall A : Ty K, fst (sphere (generic A)) = fst (sphere A)) by (specialize (all (arr B t u)); unfold generic in all; now rewrite all).
    clear. intros A. pose proof (sphere_idem_at false A) as e. unfold generic. destruct (sphere A) as [[P G] s]. cbn [fst snd]. now rewrite e.
  - destruct (IH h) as (m & k & g & d & l & p). exists m, (S k). unfold generic, poles in *. cbn [sphere_at dim]. destruct (sphere B) as [[P G] s]. cbn [fst snd] in *. subst G.
    cbn [shape sphere_at len]. rewrite (proj1 (sphere_shape m k)) in *. cbn [fst] in *. unfold poles in p. subst P. cbn [len]. rewrite l. repeat split; lia.
Qed.
Lemma sphere_generic (A : Ty K) : fst (sphere (generic A)) = fst (sphere A).
Proof.
  pose proof (sphere_idem_at false A) as e. unfold generic. destruct (sphere A) as [[P G] s]. cbn [fst snd]. now rewrite e.
Qed.
Lemma generic_shape (A : Ty K) : proper (generic A) = true -> exists m k, generic A = shape m k /\ dim A = m + k /\ len (poles A) = (m + k) + (m + k) /\ poles A = poles (shape m k).
Proof.
  intros h. destruct (proper_shape _ h) as (m & k & g & d & l & p). pose proof (sphere_generic A) as e. rewrite generic_dim in d. unfold poles in *. rewrite e in *. exists m, k. repeat split; auto.
  rewrite <- g. unfold generic at 2. now rewrite e.
Qed.
Lemma plain_shape m k : plain_ty (shape m k) = W.globe id (m + k).
Proof.
  induction k as [|k IH].
  - rewrite Nat.add_0_r. cbn [shape]. induction m as [|m IH]; [reflexivity|]. cbn [arrows W.globe plain_ty plain_tm]. rewrite IH. do 2 f_equal; cbn beta; lia.
  - rewrite Nat.add_succ_r. cbn [shape W.globe plain_ty plain_tm]. rewrite IH. do 2 f_equal; cbn beta; lia.
Qed.
Lemma plain_shapes m k : plain_ctx (tower_ctx m k) = W.disk (m + k).
Proof.
  induction k as [|k IH].
  - rewrite Nat.add_0_r. unfold tower_ctx, ContractInduction.disk. induction m as [|m IH]; [reflexivity|]. pose proof (generic_of (K := K) m 0) as g. pose proof (generic_of (K := K) (S m) 0) as g'. cbn [shape] in *.
    rewrite g' in *. unfold poles. cbn [sphere_at arrows]. rewrite (proj1 (sphere_arrows m)). cbn [fst plain_ctx]. rewrite g in IH. cbn [plain_ctx] in IH. rewrite IH.
    pose proof (plain_shape m 0) as a. pose proof (plain_shape (S m) 0) as b. rewrite Nat.add_0_r in a, b. cbn [shape] in a, b. change (arr (arrows m) (var (m + m)) (var (S (m + m)))) with (arrows (K := K) (S m)). now rewrite a, b.
  - rewrite Nat.add_succ_r. cbn [tower_ctx plain_ctx W.disk]. rewrite IH, !plain_shape. now rewrite Nat.add_succ_r.
Qed.
Lemma boundary_list (A : Ty K) : low_gaps A = true -> Cells.boundary A = of_list (boundary A) sub_empty.
Proof.
  unfold Cells.boundary. induction A as [|B IH t u g|B IH t u]; intros lw; [reflexivity| |].
  - cbn [low_gaps] in lw. apply andb_true_iff in lw as [lg lw]. rewrite sphere_step by (intros [h _]; discriminate). specialize (IH lw).
    destruct g as [|[|g]]; [| |discriminate]; destruct (sphere B) as [[P G] s]; cbn [snd boundary] in *; rewrite IH, of_list_app; reflexivity.
  - cbn [low_gaps] in lw. specialize (IH lw). cbn [sphere_at boundary]. destruct (sphere B) as [[P G] s]; cbn [snd] in *; rewrite IH, of_list_app; reflexivity.
Qed.
Lemma tower_contracts m k : exists c, contraction rule all (tower_ctx m k) = Some c.
Proof. eexists. apply (contract_tower (refl_ rule) (refl_in rule) m k). intros _. apply refl_steady_. Qed.
Theorem plain_refl (c : cell) : proper (generic (fst c)) = true -> plain_cell (refl_cell rule c) = W.one (plain_cell c).
Proof.
  intros h. destruct (generic_shape _ h) as (m & k & g & d & l & p). destruct (tower_contracts m k) as [found e]. unfold refl_cell, W.one. cbv zeta. rewrite plain_cdim, plain_tower. unfold cdim. rewrite d.
  assert (unit : plain_ty (eqv (shape m k) (var ((m + k) + (m + k))) (var ((m + k) + (m + k)))) = W.unit_type (m + k)).
  { cbn [plain_ty plain_tm]. rewrite plain_shape. unfold W.unit_type. do 2 f_equal; lia. }
  assert (subs : plain_sub (sub_extend (Cells.boundary (fst c)) (snd c)) = W.of_list (map plain_tm (tower c)) Old.sub_empty).
  { unfold tower. rewrite map_app, C.of_list_app. cbn [map W.of_list plain_sub]. rewrite boundary_list by (rewrite <- low_generic; now apply proper_low). now rewrite plain_list. }
  assert (top : plain_tm (refl_ rule (fst c) (snd c)) = Old.coh (W.disk (m + k)) (W.unit_type (m + k)) (W.of_list (map plain_tm (tower c)) Old.sub_empty)).
  { rewrite (refl_of_shape rule _ m k) by auto. rewrite (plain_coh _ _ _ _ _ _ _ e eq_refl). now rewrite plain_shapes, unit, subs. }
  unfold plain_cell at 1. cbn [fst snd]. rewrite top. f_equal. cbn [plain_ty]. pose proof (WT.edge_one false (plain_cell c)) as low.
  unfold W.one, WT.edge in low. cbv zeta in low. rewrite plain_cdim, plain_tower in low. unfold cdim in low. rewrite d in low. unfold W.unit_type in low |- *. cbn [fst snd Old.subst_ty Old.subst_tm] in low |- *.
  exact (f_equal (fun e => Old.arr (fst e) (snd e) (snd e)) (eq_sym low)).
Qed.
Theorem plain_bar (c : cell) : proper (generic (fst (end_ false c))) = true -> plain_cell (bar rule c) = plain_cell c.
Proof.
  destruct c as [[|B a b|B a b] x]; try reflexivity. cbn [end_ fst]. intros h. destruct (generic_shape _ h) as (m & k & g & d & l & p). destruct (tower_contracts m (S k)) as [found e].
  unfold bar, plain_cell. cbn [fst snd]. f_equal. unfold arrow_of. cbv zeta. rewrite g, l, p.
  assert (ctx : extend (poles (shape (K := K) m k)) (shape m k) = tower_ctx m k) by (rewrite <- disk_shape; unfold ContractInduction.disk; now rewrite generic_of). rewrite ctx.
  unfold coh_, coherence. unfold contraction in e. cbn [tower_ctx shape] in e. rewrite e. cbn [option_map]. destruct (arranged found) as [[G0 k0] l0]. cbn [plain_tm index]. rewrite name_refl. cbn [is_bar].
  now rewrite (proj1 (eqb_refl K same name_refl)).
Qed.

(* ** The plain type of a typed term *)
Definition plain_typed (G : Ctx K) (t : Old.Tm N) (A : Old.Ty N) : Prop := exists t' A', plain_tm t' = t /\ plain_ty A' = A /\ inhabited (ok_tm G t' A').
Definition type_of (G : Ctx K) (t : Old.Tm N) : option (Old.Ty N) := match t with
  | Old.var i => option_map plain_ty (lookup G i)
  | Old.coh _ A s => Some (Old.subst_ty A s)
  | Old.former (term_name k ix) _ s => option_map (fun r => Old.subst_ty (plain_ty (result r)) s) (term_rows K T k ix)
  | _ => None end.
Definition reads_well (G : Ctx K) (t : Tm K) (A : Ty K) : Prop := type_of G (plain_tm t) = Some (plain_ty A) /\
  (forall D B s, plain_tm t = Old.coh D B s -> exists D' s', plain_ctx D' = D /\ plain_sub s' = s /\ ctx_in D' = true /\ inhabited (ok_sub G s' D')).
Lemma reads : forall t, forall G A, ok_tm G t A -> reads_well G t A.
Proof.
  refine (proj1 (proj2 (syntax_ind K (fun _ => True) (fun t => forall G A, ok_tm G t A -> reads_well G t A) (fun s => match s with sub_empty => True | sub_extend _ t => forall G A, ok_tm G t A -> reads_well G t A end) _ _ _ _ _ _ _ _))); auto.
  - intros i G A d. inversion d; subst. split; [cbn; now rewrite H1|discriminate].
  - intros D A s _ G B d. inversion d; subst. split; [cbn [plain_tm type_of]; now rewrite (proj1 plain_subst)|].
    intros D' B' s' e. cbn [plain_tm] in e. injection e as <- _ <-. exists D, s. repeat split; auto. eapply ctx_scope; eassumption.
  - intros k ix s Is G B d. inversion d as [| |? ? ? r ? row given_ args]; subst. assert (wD : ok_ctx (arity r)) by (inversion given_ as [|? ? first _]; subst; now inversion first).
    pose proof (ctx_scope K T _ wD) as iD. destruct (readings k ix) as [D C t u G0 A0 keep ek eix e|D A G0 A0 keep ek eix e|e].
    + subst k ix. destruct (plain _ _ _ _ _ _ row) as [ea er]. rewrite ea in args, iD. rewrite er. inversion args as [|? s' ? x ? ds dx]; subst.
      assert (same_ : forall t, tm_in (len D) t = true -> subst_tm t (sub_extend s' x) = subst_tm t s') by (intros t' h; apply (proj1 (proj2 unused)); now rewrite (sub_length T _ _ _ ds)).
      cbn [ctx_in ty_in] in iD. rewrite !andb_true_iff in iD. destruct iD as [_ [iC [it iu]]].
      destruct (Is G _ dx) as [h1 h2]. unfold reads_well. rewrite e. cbn [plain_sub last_tm]. split; [|exact h2]. rewrite h1. cbn [subst_ty plain_ty].
      rewrite (proj1 unused) by (rewrite (sub_length T _ _ _ ds); exact iC). now rewrite !same_.
    + subst k ix. destruct (plain _ _ _ _ _ _ row) as [ea er]. rewrite ea in args, iD. rewrite er. unfold reads_well. rewrite e. split; [cbn [type_of]; now rewrite (proj1 plain_subst)|].
      intros D' B' s' e'. injection e' as <- _ <-. exists D, s. repeat split; auto.
    + unfold reads_well. rewrite e. split; [cbn [type_of]; rewrite row; cbn [option_map]; now rewrite (proj1 plain_subst)|discriminate].
Qed.
Lemma plain_unique G t A B : plain_typed G t A -> plain_typed G t B -> A = B.
Proof. intros (t1 & A1 & e1 & <- & [d1]) (t2 & A2 & e2 & <- & [d2]). destruct (reads _ _ _ d1) as [h1 _], (reads _ _ _ d2) as [h2 _]. rewrite e1 in h1. rewrite e2 in h2. congruence. Qed.
Lemma plain_coh_type G D A s U : plain_typed G (Old.coh D A s) U -> U = Old.subst_ty A s.
Proof. intros (t1 & A1 & e1 & <- & [d1]). destruct (reads _ _ _ d1) as [h1 _]. rewrite e1 in h1. cbn in h1. congruence. Qed.
Lemma plain_coh_sub G D A s U i C : plain_typed G (Old.coh D A s) U -> Old.lookup D i = Some C -> plain_typed G (Old.sub_lookup _ s i) (Old.subst_ty C s).
Proof.
  intros (t1 & A1 & e1 & <- & [d1]) found. destruct (reads _ _ _ d1) as [_ h]. destruct (h _ _ _ e1) as (D' & s' & <- & <- & iD & [ds]). rewrite plain_lookup in found.
  destruct (lookup D' i) as [C'|] eqn:at_; [|discriminate]. injection found as <-. rewrite plain_sub_lookup, <- (proj1 plain_subst). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. constructor. now apply (var_subst K T D' G).
Qed.

(* ** What the typing of a term says about its arguments *)
Local Abbreviation typed_term G t := (exists C, inhabited (ok_tm G t C)).
Definition typed_in (G : Ctx K) (c : cell) : Prop := inhabited (ok_tm G (snd c) (fst c)).
Lemma typed_some G c : typed_in G c -> typed_term G (snd c). Proof. intros d. now exists (fst c). Qed.
Lemma coherence_typed G r D A s : typed_term G (coherence rule r D A s) -> inhabited (ok_ctx D) /\ inhabited (ok_sub G s D).
Proof.
  unfold coherence. destruct (option_map _ (contract _ _ _)) as [[[G0 k] l]|]; intros [C [d]]; [|inversion d].
  inversion d as [| |? ? ? w ? row given_ args]; subst. destruct (plain _ _ _ _ _ _ row) as [ea _]. destruct (row_scope K T w given_) as [wD _]. rewrite ea in args, wD. repeat split; auto.
Qed.

Lemma coh_typed G D A s : typed_term G (coh D A s) -> inhabited (ok_ctx D) /\ inhabited (ok_sub G s D).
Proof. intros [C [d]]. inversion d; subst. repeat split; auto. Qed.
Lemma last_typed G s t D A : ok_sub G (sub_extend s t) (extend D A) -> typed_term G t.
Proof. intros d. inversion d; subst. eexists. constructor. eassumption. Qed.
Lemma lookup_some (D : Ctx K) i : i < len D -> exists C, lookup D i = Some C.
Proof. induction D as [|D IH A]; cbn; [lia|]. intros lt. destruct (Nat.eqb_spec i (len D)); [eauto|]. apply IH. lia. Qed.
Lemma argument_typed G s D i : inhabited (ok_ctx D) -> inhabited (ok_sub G s D) -> i < sub_len s -> typed_term G (sub_lookup s i).
Proof.
  intros [wD] [d] lt. rewrite (proj2 (sub_scope K T _ _ _ d)) in lt. destruct (lookup_some D i lt) as [C found]. eexists. constructor. apply (var_subst K T D G s d (ctx_scope K T _ wD) i C found).
Qed.
Lemma generic_proper G (A : Ty K) : ok_ty G (generic A) -> last_gaps (generic A) = true -> proper (generic A) = true.
Proof.
  intros d l. exact (typed_proper T G _ d l).
Qed.
Lemma one_part G c : typed_term G (snd (one c)) -> typed_term G (snd c).
Proof.
  unfold one. cbn [snd]. intros d. apply coh_typed in d as [wD d]. pose proof (argument_typed _ _ _ (2 * cdim c) wD d) as a. rewrite of_list_len, (of_list_at _ _ (snd c)), tower_len in a by (rewrite tower_len; lia).
  unfold tower in a. rewrite app_nth2, boundary_len, Nat.sub_diag in a by (rewrite boundary_len; unfold cdim; lia). apply a. cbn. lia.
Qed.
Lemma refl_part G c : last_gaps (fst c) = true -> typed_term G (snd (refl_cell rule c)) -> typed_term G (snd c) /\ plain_cell (refl_cell rule c) = W.one (plain_cell c).
Proof.
  unfold refl_cell at 1. cbn [snd]. unfold refl_. cbn [refl_at]. intros lc d. pose proof (eq_trans (last_generic _) lc) as lA. apply coherence_typed in d as [[wD] [d]]. split; [exact (last_typed _ _ _ _ _ d)|].
  apply plain_refl. inversion wD; subst. eapply generic_proper; eassumption.
Qed.
Lemma unit_part G u c : last_gaps (fst c) = true -> typed_term G (snd (unit_ rule u c)) -> typed_term G (snd c) /\ plain_cell (unit_ rule u c) = W.one (plain_cell c).
Proof. destruct u; cbn [unit_]; [|apply refl_part]. intros _ d. split; [now apply one_part|apply plain_one]. Qed.
Lemma bar_part G c : last_gaps (fst c) = true -> typed_term G (snd (bar rule c)) -> typed_term G (snd c) /\ plain_cell (bar rule c) = plain_cell c.
Proof.
  destruct c as [[|B a b g|B a b] x]; try (intros _ typed; split; [exact typed|reflexivity]). unfold bar at 1. cbn [fst snd]. unfold arrow_of. cbv zeta. intros lA d. cbn [fst last_gaps] in lA. apply coherence_typed in d as [[wD] [d]]. split; [exact (last_typed _ _ _ _ _ d)|].
  apply plain_bar. cbn [end_ fst]. inversion wD as [|? ? w _]; subst. inversion w; subst. eapply generic_proper; try eassumption; rewrite ?last_generic in *; assumption.
Qed.
Lemma join_part G k c d : k < cdim c -> k < cdim d -> typed_term G (snd (join rule k c d)) -> typed_term G (snd c) /\ typed_term G (snd d).
Proof.
  intros lt lt'. unfold join, composite. cbv zeta. cbn [snd]. intros t.
  assert (a : forall i, i < sub_len (glue_sub k (tower c) (tower d)) -> typed_term G (sub_lookup (glue_sub k (tower c) (tower d)) i)).
  { unfold head in t. destruct (_ <=? _); [apply coherence_typed in t as [wD t]|apply coh_typed in t as [wD t]]; intros i; now apply (argument_typed _ _ _ i wD). }
  pose proof (tower_len c) as lc. pose proof (tower_len d) as ld. unfold glue_sub in a. rewrite of_list_len in a. cbn [sub_len] in a. rewrite Nat.add_0_r in a.
  assert (top : forall e : cell, nth (2 * cdim e) (tower e) (var 0) = snd e) by (intros e; unfold tower; rewrite app_nth2; rewrite boundary_len; unfold cdim; [now rewrite Nat.sub_diag|lia]).
  assert (n : length (skipn (2 * k + 1) (tower d)) = 2 * cdim d - 2 * k) by (rewrite length_skipn; lia). rewrite length_app, n, lc in a. split.
  - specialize (a (2 * cdim c) ltac:(lia)). rewrite (of_list_at _ _ (var 0)), app_nth1, top in a by (rewrite ?length_app; lia). exact a.
  - specialize (a (2 * cdim c + (2 * cdim d - 2 * k)) ltac:(lia)). rewrite (of_list_at _ _ (var 0)), app_nth2, lc in a by (rewrite ?length_app; lia).
    replace (2 * cdim c + (2 * cdim d - 2 * k) - (2 * cdim c + 1)) with (2 * cdim d - 2 * k - 1) in a by lia. rewrite nth_skipn in a. replace (2 * k + 1 + (2 * cdim d - 2 * k - 1)) with (2 * cdim d) in a by lia. now rewrite top in a.
Qed.
Lemma plain_face_cell l k c : k < cdim c -> plain_cell (face l k c) = W.face l k (plain_cell c).
Proof.
  intros lt. rewrite WT.face_edges by now rewrite plain_cdim. rewrite plain_cdim. unfold face. generalize (cdim c - k). clear lt. intros n.
  assert (step : forall c, plain_cell (end_ l c) = WT.edge l (plain_cell c)) by (intros [[|B a b g|B a b] x]; try reflexivity; destruct l; reflexivity).
  assert (out : forall n (c : @W.cell N), WT.edges l n (WT.edge l c) = WT.edge l (WT.edges l n c)) by (induction n0 as [|m IH]; intros e; [reflexivity|]; cbn [WT.edges]; now rewrite IH).
  induction n as [|n IH]; [reflexivity|]. change (plain_cell (end_ l (Nat.iter n (end_ l) c)) = WT.edges l n (WT.edge l (plain_cell c))). now rewrite step, IH, out.
Qed.
Lemma join_dim k c d : k < cdim c -> k < cdim d -> cdim (join rule k c d) = Nat.max (cdim c) (cdim d).
Proof. intros. rewrite <- !plain_cdim, plain_join by assumption. apply W.cdim_comp; now rewrite plain_cdim. Qed.
Lemma bar_dim c : cdim (bar rule c) = cdim c. Proof. now destruct c as [[| |] x]. Qed.
Lemma plain_composable k c d : composable k c d <-> W.composable k (plain_cell c) (plain_cell d).
Proof. unfold composable, W.composable. now rewrite !plain_cdim. Qed.

(* ** Words over the variables of a context *)
Section Over.
Context (G : Ctx K).
(* The variables of G are in the last gap (Cells.v, last_gaps); so are all the cells of words over them (SortedWords.v, word_last) *)
Hypothesis lG : last_ctx G = true.
Definition variable_of := { i | (i <? len G) = true }.
Definition entry_of i : Ty K := match lookup G i with Some A => A | None => star end.
Definition typed_var (x : variable_of) : cell := (entry_of (proj1_sig x), var (proj1_sig x)).
Definition at_ (x : variable_of) : @W.cell N := plain_cell (typed_var x).
Local Abbreviation adim := (WT.adim at_).
Local Abbreviation nf := (NormalForm.nf adim).
Local Abbreviation raw := (WT.raw at_).
Local Abbreviation composites := (NormalFormSound.composites adim).
Local Abbreviation atom := (fun c => exists x, at_ x = c).
Definition plain_ok (c : @W.cell N) : Prop := plain_typed G (snd c) (fst c).
Lemma plain_in c : typed_in G c -> plain_ok (plain_cell c).
Proof. intros d. now exists (snd c), (fst c). Qed.
Lemma var_atom i A : lookup G i = Some A -> exists x, typed_var x = (A, var i).
Proof. intros h. pose proof (lookup_below _ _ _ h) as lt. exists (exist _ i (proj2 (Nat.ltb_lt _ _) lt)). unfold typed_var, entry_of. cbn. now rewrite h. Qed.
Lemma atom_typed x : plain_typed G (snd (at_ x)) (fst (at_ x)).
Proof.
  apply (plain_in (typed_var x)). destruct x as [i lt]. unfold typed_in, typed_var, entry_of. cbn. apply Nat.ltb_lt in lt. destruct (lookup_some G i lt) as [A e]. rewrite e. constructor. now constructor.
Qed.

(* A word is read as a word of arrows *)
Theorem plain_word c : word rule G c -> typed_term G (snd c) -> W.word atom (plain_cell c).
Proof.
  induction 1 as [i A h|u c w IH|c e w IH|k c d cd w IH w' IH']; intros t.
  - destruct (var_atom i A h) as [x e]. apply W.word_atom. exists x. unfold at_. now rewrite e.
  - apply (unit_part _ _ _ (word_last rule G _ lG w)) in t as [t ->]. apply W.word_one. auto.
  - apply (bar_part _ _ (word_last rule G _ lG w)) in t as [t ->]. auto.
  - pose proof cd as (lt & lt' & _). apply join_part in t as [t t']; auto. rewrite plain_join by assumption. apply W.word_comp; [now apply plain_composable|auto..].
Qed.
Lemma plain_law c d : law rule c d -> last_gaps (fst d) = true -> typed_term G (snd c) -> typed_term G (snd d) -> W.law (plain_cell c) (plain_cell d) \/ plain_cell c = plain_cell d.
Proof.
  intros l lR tc td. destruct l as [k c d e cd de l r|u k c ok|u k c ok|u k c d lc cd ok le|u k c d ld cd ok le|k f a b pos one_ ab|k f a b pos one_ ab|c lc|k c d lc ld cd e|k c d ld cd lt|k c d lc cd lt].
  - left. pose proof cd as (? & ? & _). pose proof de as (? & ? & _). pose proof l as (? & ? & _). pose proof r as (? & ? & _). apply plain_composable in cd, de, l, r. rewrite !plain_join in * by assumption. now apply W.law_assoc.
  - left. pose proof ok as (? & ? & _). apply plain_composable in ok. rewrite plain_join in * by assumption. apply join_part in tc as [t _]; auto. apply (unit_part _ _ _ (face_last _ _ _ lR)) in t as [_ t]. rewrite t, plain_face_cell in * by assumption. now apply W.law_unit_left.
  - left. pose proof ok as (? & ? & _). apply plain_composable in ok. rewrite plain_join in * by assumption. apply join_part in tc as [_ t]; auto. apply (unit_part _ _ _ (face_last _ _ _ lR)) in t as [_ t]. rewrite t, plain_face_cell in * by assumption. now apply W.law_unit_right.
  - left. pose proof ok as (? & ? & _). pose proof cd as (? & ? & _). apply plain_composable in ok, cd. apply join_part in tc as [t _]; auto. apply (unit_part _ _ _ lc) in t as [_ t]. apply (unit_part _ _ _ (join_last rule _ _ _)) in td as [_ td].
    rewrite td, !plain_join, t in * by assumption. apply W.law_whisker_right; auto. now rewrite !plain_cdim.
  - left. pose proof ok as (? & ? & _). pose proof cd as (? & ? & _). apply plain_composable in ok, cd. apply join_part in tc as [_ t]; auto. apply (unit_part _ _ _ ld) in t as [_ t]. apply (unit_part _ _ _ (join_last rule _ _ _)) in td as [_ td].
    rewrite td, !plain_join, t in * by assumption. apply W.law_whisker_left; auto. now rewrite !plain_cdim.
  - left. pose proof ab as (? & ? & _). apply plain_composable in ab. rewrite !plain_join by (rewrite ?join_dim; lia). apply W.law_distribute_left; auto. now rewrite plain_cdim.
  - left. pose proof ab as (? & ? & _). apply plain_composable in ab. rewrite !plain_join by (rewrite ?join_dim; lia). apply W.law_distribute_right; auto. now rewrite plain_cdim.
  - right. apply (bar_part _ (refl_cell rule c) lc) in tc as [t ->]. apply (refl_part _ _ lc) in t as [_ ->]. now rewrite plain_one.
  - right. pose proof cd as (? & ? & _). apply (bar_part _ _ (join_last rule _ _ _)) in tc as [_ ->]. apply join_part in td as [t t']; rewrite ?bar_dim; auto. apply (bar_part _ _ lc) in t as [_ t]. apply (bar_part _ _ ld) in t' as [_ t'].
    rewrite !plain_join, t, t' by (rewrite ?bar_dim; assumption). reflexivity.
  - right. pose proof cd as (? & ? & _). apply (bar_part _ _ (join_last rule _ _ _)) in tc as [_ ->]. apply join_part in td as [_ t']; rewrite ?bar_dim; auto. apply (bar_part _ _ ld) in t' as [_ t'].
    rewrite !plain_join, t' by (rewrite ?bar_dim; assumption). reflexivity.
  - right. pose proof cd as (? & ? & _). apply (bar_part _ _ (join_last rule _ _ _)) in tc as [_ ->]. apply join_part in td as [t _]; rewrite ?bar_dim; auto. apply (bar_part _ _ lc) in t as [_ t].
    rewrite !plain_join, t by (rewrite ?bar_dim; assumption). reflexivity.
Qed.
Theorem plain_equal c d : word_eq rule G (typed_in G) c d -> W.word_eq atom plain_ok (plain_cell c) (plain_cell d).
Proof.
  induction 1 as [c w o|c d _ IH|c d e _ IH _ IH'|c d wc wd oc od l|u c d ecd IH oc od|c d _ _ ecd IH oc od|k c d c' d' cd cd' oc od _ IH _ IH'].
  - apply W.word_refl; [apply plain_word; auto using typed_some|now apply plain_in].
  - now apply W.word_sym.
  - eapply W.word_trans; eassumption.
  - pose proof (plain_word _ wc (typed_some _ _ oc)) as pc. pose proof (plain_word _ wd (typed_some _ _ od)) as pd. pose proof (plain_in _ oc). pose proof (plain_in _ od).
    destruct (plain_law _ _ l (word_last rule G _ lG wd) (typed_some _ _ oc) (typed_some _ _ od)) as [l'|e]; [now apply W.word_law|]. rewrite <- e. now apply W.word_refl.
  - pose proof (plain_in _ oc) as pc. pose proof (plain_in _ od) as pd. destruct (word_eq_ends _ _ _ _ _ ecd) as [[wc _] [wd _]]. destruct (unit_part _ _ _ (word_last rule G _ lG wc) (typed_some _ _ oc)) as [_ e], (unit_part _ _ _ (word_last rule G _ lG wd) (typed_some _ _ od)) as [_ e']. rewrite e in *. rewrite e' in *. now apply W.word_eq_one.
  - destruct (word_eq_ends _ _ _ _ _ ecd) as [[wc _] [wd _]]. destruct (bar_part _ _ (word_last rule G _ lG wc) (typed_some _ _ oc)) as [_ ->], (bar_part _ _ (word_last rule G _ lG wd) (typed_some _ _ od)) as [_ ->]. exact IH.
  - pose proof (plain_in _ oc) as pc. pose proof (plain_in _ od) as pd. pose proof cd as (? & ? & _). pose proof cd' as (? & ? & _). apply plain_composable in cd, cd'. rewrite !plain_join in * by assumption. now apply W.word_eq_comp.
Qed.

Context (aface : bool -> variable_of -> @NormalForm.expr variable_of).
(* The faces of a variable are words again *)
Hypothesis faces : forall l x, WT.exact at_ (aface l x) /\ raw (aface l x) = WT.edge l (at_ x).
Lemma once x y : snd (at_ x) = snd (at_ y) -> x = y.
Proof. destruct x as [i a], y as [j b]. cbn. intros [= ->]. f_equal. apply UIP_dec, bool_dec. Qed.
Lemma ok_exact e : composites e -> plain_ok (raw e) -> WT.exact at_ e.
Proof. intros cp o. exact (proj1 (WT.typed_exact at_ (fun _ => plain_typed G) Old.empty atom_typed (plain_unique G) (plain_coh_type G) (plain_coh_sub G) e _ cp o)). Qed.
(* Every typed word has a form: it is the expression of a word of arrows whose composites meet *)
Theorem form c : word rule G c -> typed_in G c -> exists e, composites e /\ WT.exact at_ e /\ raw e = plain_cell c.
Proof.
  intros w o. destruct (WT.word_raw at_ atom (fun _ h => h) _ (plain_word _ w (typed_some _ _ o))) as (e & cp & r). exists e. repeat split; auto. apply ok_exact; auto. rewrite r. now apply plain_in.
Qed.
Theorem equal_forms c d a b : word_eq rule G (typed_in G) c d -> composites a -> composites b -> raw a = plain_cell c -> raw b = plain_cell d -> nf a = nf b.
Proof.
  intros e ca cb ra rb. refine (WT.word_eq_nf at_ aface faces once _ _ atom plain_ok (fun _ h => h) ok_exact _ _ (plain_equal _ _ e) a b ca cb ra rb); intros [i lt]; discriminate.
Qed.

(* The words of Surface/TwoSorts.v as kernel terms *)
Fixpoint term_of (w : TS.word (Atom := variable_of)) : cell := match w with
  | TS.WLeaf x => typed_var x | TS.WOne e => one (term_of e) | TS.WRefl e => refl_cell rule (term_of e) | TS.WBar e => bar rule (term_of e)
  | TS.WComp a b => join rule (pred (Nat.min (cdim (term_of a)) (cdim (term_of b)))) (term_of a) (term_of b) end.
Lemma term_last w : last_gaps (fst (term_of w)) = true.
Proof.
  induction w as [x|w IH|w IH|a IHa b IHb|w IH]; cbn [term_of].
  - destruct x as [i lt]. unfold typed_var, entry_of. cbn [fst proj1_sig]. destruct (lookup G i) eqn:e; [exact (last_lookup G i _ lG e)|reflexivity].
  - exact (unit_last rule true _ IH).
  - exact (unit_last rule false _ IH).
  - apply join_last.
  - now rewrite bar_last.
Qed.
Lemma term_dim w : composites (TS.erase w) -> cdim (term_of w) = NormalForm.edim adim (TS.erase w).
Proof.
  induction w as [x|w IH|w IH|a IHa b IHb|w IH]; cbn [TS.erase term_of NormalFormSound.composites NormalForm.edim]; intros cp.
  - symmetry. apply plain_cdim.
  - rewrite <- plain_cdim, plain_one, W.cdim_one, plain_cdim. now rewrite IH.
  - unfold cdim, refl_cell. cbn [fst dim]. f_equal. now apply IH.
  - destruct cp as (ca & cb & pa & pb). rewrite IHa, IHb by assumption. rewrite join_dim; rewrite ?IHa, ?IHb by assumption; lia.
  - rewrite bar_dim. auto.
Qed.
Theorem plain_term w : composites (TS.erase w) -> typed_term G (snd (term_of w)) -> plain_cell (term_of w) = raw (TS.erase w).
Proof.
  induction w as [x|w IH|w IH|a IHa b IHb|w IH]; cbn [TS.erase term_of WT.raw NormalFormSound.composites]; intros cp t.
  - reflexivity.
  - apply one_part in t. rewrite plain_one. now rewrite IH.
  - apply (refl_part _ _ (term_last w)) in t as [t ->]. now rewrite IH.
  - destruct cp as (ca & cb & pa & pb).
    pose proof (term_dim a ca) as da. pose proof (term_dim b cb) as db. rewrite da, db in *. apply join_part in t as [t t']; [|lia|lia]. rewrite plain_join by lia. now rewrite IHa, IHb.
  - apply (bar_part _ _ (term_last w)) in t as [t ->]. auto.
Qed.
Corollary equal_words v w : composites (TS.erase v) -> composites (TS.erase w) -> word_eq rule G (typed_in G) (term_of v) (term_of w) -> nf (TS.erase v) = nf (TS.erase w).
Proof.
  intros cv cw e. destruct (word_eq_ends _ _ _ _ _ e) as [[_ ov] [_ ow]]. apply (equal_forms _ _ _ _ e cv cw); symmetry; apply plain_term; auto using typed_some.
Qed.
End Over.
End Forms.
