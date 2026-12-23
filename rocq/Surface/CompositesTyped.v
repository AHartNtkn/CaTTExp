From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting Weakening Subst TypingWith GraySupport DerivedWithBase Kernel.Worlds Kernel.Rules Kernel.Marks Kernel.Typing Surface.Words Surface.Composites Surface.CompositeSide.
Import ListNotations.

(* The composite of two typed cells that meet is typed, in every dimension: over every
   signature of constants, and in the kernel with every table of formers. *)
Theorem comp_wf (sig : Signature) (scoped : forall k, scoped_ty 0 (const_ty sig k))
  (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k)) G k c d :
  wf_ctx sig gray_side G -> composable k c d -> typed_cell (wf_tm sig gray_side) G c -> typed_cell (wf_tm sig gray_side) G d -> meet k c d ->
  wf_tm sig gray_side G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  apply (comp_typed gray_side (wf_ctx sig gray_side) (wf_ty sig gray_side) (wf_tm sig gray_side) (wf_sub sig gray_side)).
  - now apply pasting_wf.
  - apply wf_arr.
  - apply wf_var.
  - intros G' D A t u s ps ty side sub. apply wf_coh; auto. now apply pasting_wf.
  - apply wf_sub_empty.
  - apply wf_sub_extend.
  - exact composite_side.
Qed.

(* A typed term has a typed boundary, so [typed_cell] asks nothing more than that the cell is typed *)
Lemma wf_boundary (sig : Signature) (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k))
  (scoped : forall k, scoped_ty 0 (const_ty sig k)) G A : wf_ty sig gray_side G A -> typed_boundary (wf_tm sig gray_side) G A.
Proof. induction A as [|B IH t u]; intros d; [exact tt|]. inversion d; subst. cbn. repeat split; auto. apply IH. eapply tm_type_wf; eauto. Qed.
Lemma wf_cell (sig : Signature) (typed : forall k, valid sig k -> wf_ty sig gray_side empty (const_ty sig k))
  (scoped : forall k, scoped_ty 0 (const_ty sig k)) G c : wf_tm sig gray_side G (snd c) (fst c) -> typed_cell (wf_tm sig gray_side) G c.
Proof. intros d. split; [|exact d]. apply wf_boundary; auto. eapply tm_type_wf; eauto. Qed.

(* A coherence over data without formers and constants is read by the kernel as it
   stands, so there its side condition is the Gray one. *)
Section Bare.
Context {K : Type} (rules : K -> Data K -> option (rule K)).
Fixpoint bare_ty (A : Ty K) : Prop := match A with star => True | arr B t u => bare_ty B /\ bare_tm t /\ bare_tm u end
with bare_tm (t : Tm K) : Prop := match t with var _ => True | coh D A s => bare_ctx D /\ bare_ty A /\ bare_sub s | _ => False end
with bare_ctx (G : Ctx K) : Prop := match G with empty => True | extend G A => bare_ctx G /\ bare_ty A end
with bare_sub (s : Sub K) : Prop := match s with sub_empty => True | sub_extend s t => bare_sub s /\ bare_tm t end.

Fixpoint bare_shape_ty A : bare_ty A -> shape_ty rules A = Some A
with bare_shape_tm t : bare_tm t -> shape_tm rules t = Some t
with bare_shape_ctx G : bare_ctx G -> shape_ctx rules G = Some G
with bare_shape_sub s : bare_sub s -> shape_sub rules s = Some s.
Proof.
  - destruct A as [|B t u]; [reflexivity|]. intros (b & t' & u'). simpl. now rewrite (bare_shape_ty B b), (bare_shape_tm t t'), (bare_shape_tm u u').
  - destruct t; simpl; try contradiction; [reflexivity|]. intros (d & a & r). now rewrite (bare_shape_ctx _ d), (bare_shape_ty _ a), (bare_shape_sub _ r).
  - destruct G as [|G A]; [reflexivity|]. intros (g & a). simpl. now rewrite (bare_shape_ctx G g), (bare_shape_ty A a).
  - destruct s as [|s t]; [reflexivity|]. intros (r & t'). simpl. now rewrite (bare_shape_sub s r), (bare_shape_tm t t').
Qed.
Lemma bare_side D A t u : bare_ctx D -> bare_ty (arr A t u) -> kernel_side rules D A t u = gray_side D A t u.
Proof.
  intros d (a & t' & u'). unfold kernel_side, coherence_case, operation_case, shape_side, gray_side.
  now rewrite (bare_shape_ctx D d), (bare_shape_ty A a), (bare_shape_tm t t'), (bare_shape_tm u u').
Qed.

Lemma bare_lookup s i : bare_sub s -> bare_tm (sub_lookup K s i).
Proof. induction s as [|s IH t]; cbn; [easy|]. intros (r & b). destruct (Nat.eqb i (sub_len K s)); auto. Qed.
Fixpoint bare_subst_ty A s : bare_ty A -> bare_sub s -> bare_ty (subst_ty A s)
with bare_subst_tm t s : bare_tm t -> bare_sub s -> bare_tm (subst_tm K t s)
with bare_compose r s : bare_sub r -> bare_sub s -> bare_sub (compose K r s).
Proof.
  - destruct A as [|B t u]; [easy|]. intros (b & t' & u') h. repeat split; [now apply bare_subst_ty|now apply bare_subst_tm|now apply bare_subst_tm].
  - destruct t; cbn; try contradiction; intros b h; [now apply bare_lookup|]. destruct b as (d & a & r). repeat split; auto.
  - destruct r as [|r t]; [easy|]. intros (b & t') h. split; [now apply bare_compose|now apply bare_subst_tm].
Qed.
Lemma bare_globe name n : bare_ty (globe name n).
Proof. induction n; cbn; auto. Qed.
Lemma bare_glued k p q : bare_ctx (glued k p q).
Proof.
  unfold glued. induction (q - k) as [|n IH]; cbn [glued_from bare_ctx].
  - induction p as [|p IH]; cbn [disk bare_ctx]; repeat split; auto using bare_globe.
  - repeat split; auto using bare_globe.
Qed.
Lemma bare_of_list ts s : Forall bare_tm ts -> bare_sub s -> bare_sub (of_list ts s).
Proof. intros all. revert s. induction all; intros s b; [exact b|]. apply IHall. now split. Qed.
Lemma bare_vars (f : nat -> nat) xs : Forall bare_tm (map (fun i => var (f i)) xs).
Proof. induction xs; cbn; constructor; easy. Qed.
Lemma bare_face_sub k p q side : bare_sub (face_sub k p q side).
Proof.
  unfold face_sub, glue_sub, disk_names. cbv zeta. apply bare_of_list; [|exact I]. apply Forall_app. split; [apply (bare_vars (fun i => i))|].
  rewrite skipn_map. apply bare_vars.
Qed.
Lemma bare_composite fuel k p q : bare_ty (composite_type fuel k p q).
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q; [exact I|]. cbn [composite_type]. destruct (_ && _).
  - repeat split. apply bare_globe.
  - cbv zeta. repeat split; auto using bare_glued, bare_face_sub, bare_subst_ty.
Qed.
End Bare.

Section Kernel.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K).
Local Abbreviation okctx := (ok_ctx sig kit). Local Abbreviation okty := (ok_ty sig kit).
Local Abbreviation oktm := (ok_tm sig kit). Local Abbreviation oksub := (ok_sub sig kit).

(* Pasting contexts, whose types mention only variables, are typed in every world *)
Lemma ok_star_inv w G (A : Ty K) t u : okty w G (arr A t u) -> oktm w G t A * oktm w G u A * okctx w G.
Proof. intros d. pose proof (ok_ty_ambient _ _ _ _ _ d). inversion d; auto. Qed.
Fixpoint of_variables (A : Ty K) : Prop := match A with star => True | arr B (var _) (var _) => of_variables B | _ => False end.
Lemma variable_weaken w G i A B : okctx w (extend G B) -> oktm w G (var i) A -> oktm w (extend G B) (var i) A.
Proof.
  intros wf d. inversion d; subst. apply ok_var; [exact wf|]. now apply lookup_old.
Qed.
Lemma variables_weaken w G A B : of_variables A -> okctx w (extend G B) -> okty w G A -> okty w (extend G B) A.
Proof.
  intros vars wf d. induction A as [|A IH t u]; [now apply ok_star|]. destruct t, u; try contradiction.
  apply ok_star_inv in d as [[t u] _]. apply ok_arr; now apply variable_weaken.
Qed.
(* A type that is typed together with the types below it *)
Fixpoint typed_below w G (A : Ty K) : Type := okty w G A * match A with star => unit | arr B _ _ => typed_below w G B end.
Lemma typed_top w G A : typed_below w G A -> okty w G A.
Proof. destruct A; exact fst. Qed.
Lemma below_weaken w G A B : of_variables A -> okctx w (extend G B) -> typed_below w G A -> typed_below w (extend G B) A.
Proof.
  intros vars wf d. induction A as [|A IH t u]; destruct d as [top low]; (split; [now apply variables_weaken|]); [exact tt|].
  destruct t, u; try contradiction. now apply IH.
Qed.
Lemma dangling_ok w G i A : dangling G i A -> okctx w G * oktm w G (var i) A * typed_below w G A * of_variables A.
Proof.
  intros d. induction d as [|G x A d [[[wf tx] below] vars]|G f A x y d [[[wf _] [ty below]] vars]].
  - assert (okctx w (extend empty star)) by (apply ok_extend; [apply ok_empty|apply ok_star, ok_empty]).
    repeat split; [assumption|now apply ok_var|now apply ok_star].
  - assert (wf' : okctx w (extend G A)) by (apply ok_extend; [exact wf|now apply typed_top]).
    assert (ty' : okty w (extend G A) (arr A (var x) (var (len G))))
      by (apply ok_arr; [now apply variable_weaken|apply ok_var; [exact wf'|apply lookup_top]]).
    assert (wf'' : okctx w (extend (extend G A) (arr A (var x) (var (len G))))) by now apply ok_extend.
    split; [split; [split; [exact wf''|apply ok_var; [exact wf''|apply (lookup_top (extend G A))]]|]|exact vars].
    apply below_weaken; [exact vars|exact wf''|]. split; [exact ty'|now apply below_weaken].
  - pose proof (ok_star_inv w G A (var x) (var y) ty) as [[_ typed] _]. auto.
Qed.
Lemma pasting_ok w G : pasting G -> okctx w G.
Proof. intros [D x d]. exact (fst (fst (fst (dangling_ok w D x star d)))). Qed.

Lemma kernel_composite_side fuel k p q (A : Ty K) t u : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel ->
  composite_type fuel k p q = arr A t u -> kernel_side (rule_of kit) (glued k p q) A t u = true.
Proof.
  intros a b e f eq. rewrite bare_side; [eapply composite_side; eassumption|apply bare_glued|]. rewrite <- eq. apply bare_composite.
Qed.

Theorem comp_ok w G k c d :
  okctx w G -> composable k c d -> typed_cell (oktm w) G c -> typed_cell (oktm w) G d -> meet k c d ->
  oktm w G (snd (comp k c d)) (fst (comp k c d)).
Proof.
  intros ctx (lt & lt' & thin) tc td fits. unfold comp. cbn [fst snd].
  assert (nil : forall w G, okctx w G -> oksub w G sub_empty empty []) by (intros; now apply ok_nil).
  assert (snoc : forall w G s D t A, oksub w G s D [] -> oktm w G t (subst_ty A s) -> oksub w G (sub_extend s t) (extend D A) [])
    by (intros; now apply ok_snoc).
  destruct (glue_typed (okctx w) (oktm w) (fun G s D => oksub w G s D []) (nil w) (snoc w) G k c d ctx lt ltac:(lia) tc td fits) as [sub _].
  (* the generic composite is typed in every world *)
  assert (typed : forall w, okty w (glued k (cdim c) (cdim d)) (glued_type k (cdim c) (cdim d))).
  { apply (generic_typed (kernel_side (rule_of kit)) (fun G => forall w, okctx w G) (fun G A => forall w, okty w G A)
      (fun G t A => forall w, oktm w G t A) (fun G s D => forall w, oksub w G s D [])); auto.
    - intros G' ps w'. now apply pasting_ok.
    - intros G' A t u one two w'. now apply ok_arr.
    - intros G' i A wf here w'. now apply ok_var.
    - intros G' D A t u s ps ty side sub' w'. apply ok_coh; auto. now apply pasting_ok.
    - intros fuel k' p q A t u a b e f eq. eapply kernel_composite_side; eassumption. }
  pose proof (dim_composite (K := K) _ k _ _ lt lt' (le_n _)) as dA. unfold glued_type in *.
  destruct (composite_type _ k (cdim c) (cdim d)) as [|A t u] eqn:type; [cbn in dA; lia|].
  assert (ps : pasting (glued (K := K) k (cdim c) (cdim d))) by now apply glued_pasting.
  apply ok_coh; auto; [now apply pasting_ok|]. eapply kernel_composite_side; eauto.
Qed.
End Kernel.
