From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith Subst GrayMarks Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing
  Kernel.Definitions.
Import ListNotations.

(* Chapter 8 as formers (S86 part R8). A multimap (S₁ … Sₙ ▸ Z) is an ordinary
   term of type ⟪S₁ … Sₙ⟫ → Z, so no second judgment and no new type former is
   needed (notes/rocq-kernel-design.md, "Chapter 8").

   - [mm_list n] is the list former ⟪S₁ … S_{n+2}⟫, a head on n + 2 objects.
     A list of one object is that object, so a singleton list is never formed.
   - [mm_psub a b c] is planar substitution at a slot: from f : ⟪L₁, X, L₂⟫ → Z
     and g : ⟪Φ⟫ → X, with |L₁| = a, |Φ| = b + 1 and |L₂| = c, it gives
     ⟪L₁, Φ, L₂⟫ → Z. It is a head and not a judgmental operation: a judgmental
     planar substitution would force a strictly associative model of the Gray
     multicategory (spec ch. 8, §8.1).

<<<<<<< HEAD
   Neither has premises, and neither has declared marks: marks of multimaps are
   not encoded yet, so a composite of two inv maps is not inv (sound, a restriction). The nullary list ⟪⟫ needs the unit ⊤, so Φ is nonempty here. *)
=======
   Neither has premises, and neither has declared marks: marks of multimaps wait
   for R1b. The nullary list ⟪⟫ needs the unit ⊤, so Φ is nonempty here. *)
>>>>>>> origin/main
Inductive mm_name := mm_list (n : nat) | mm_psub (a b c : nat).

Definition mm_eqb x y :=
  match x, y with
  | mm_list n, mm_list m => Nat.eqb n m
  | mm_psub a b c, mm_psub a' b' c' => Nat.eqb a a' && (Nat.eqb b b' && Nat.eqb c c')
  | _, _ => false
  end.

Lemma mm_eqb_sound x y : mm_eqb x y = true -> x = y.
Proof.
  destruct x, y; cbn [mm_eqb]; try discriminate; rewrite ?andb_true_iff, ?Nat.eqb_eq;
    [intros ->|intros (-> & -> & ->)]; reflexivity.
Qed.

Lemma mm_eqb_refl x : mm_eqb x x = true.
Proof. destruct x; cbn [mm_eqb]; now rewrite ?Nat.eqb_refl. Qed.

Section Multimap.
Context {K : Type} (mm : mm_name -> K).

Fixpoint stars (n : nat) : Ctx K :=
  match n with 0 => empty | S m => extend (stars m) star end.

Lemma stars_len n : len (stars n) = n.
Proof. induction n; cbn [stars len]; congruence. Qed.

Lemma lookup_stars n i : i < n -> lookup (stars n) i = Some star.
Proof.
  induction n as [|n IH]; intros below; [lia|]. cbn [stars lookup]. rewrite stars_len.
  destruct (Nat.eqb_spec i n); [reflexivity|]. apply IH. lia.
Qed.

(* The arguments of a list, read from the right. *)
Fixpoint sub_rev (rvs : list nat) : Sub K :=
  match rvs with [] => sub_empty | v :: r => sub_extend (sub_rev r) (var v) end.
Definition sub_of vs := sub_rev (rev vs).

(* ⟪vs⟫ for a nonempty list of object variables. *)
Definition objlist (vs : list nat) : Tm K :=
  match vs with
  | [v] => var v
  | _ => former (mm (mm_list (length vs - 2))) d_nil (sub_of vs)
  end.

Definition mm_hom (vs : list nat) (z : nat) : Ty K := arr star (objlist vs) (var z).

(* The arity of planar substitution: L₁, X, L₂, Φ, Z, f, g. *)
Definition psub_objects a b c := a + c + b + 3.
Definition psub_L1 a := seq 0 a.
Definition psub_L2 a c := seq (S a) c.
Definition psub_Phi a b c := seq (S (a + c)) (S b).
Definition psub_Z a b c := a + c + b + 2.
Definition psub_f_ty a b c := mm_hom (psub_L1 a ++ [a] ++ psub_L2 a c) (psub_Z a b c).
Definition psub_g_ty a b c := mm_hom (psub_Phi a b c) a.
Definition psub_arity a b c : Ctx K :=
  extend (extend (stars (psub_objects a b c)) (psub_f_ty a b c)) (psub_g_ty a b c).
Definition psub_result a b c := mm_hom (psub_L1 a ++ psub_Phi a b c ++ psub_L2 a c) (psub_Z a b c).

Definition mm_rule (p : mm_name) : rule K :=
  match p with
  | mm_list n =>
      {| parameters := 0; premises := []; arity := stars (S (S n)); arity_marks := [];
         result := star; declared := no_marks; is_lift := false; shape := None |}
  | mm_psub a b c =>
      {| parameters := 0; premises := []; arity := psub_arity a b c; arity_marks := [];
         result := psub_result a b c; declared := no_marks; is_lift := false; shape := None |}
  end.

(* Scoping. *)
Lemma sub_rev_scoped n rvs : Forall (fun v => v < n) rvs -> sub_scoped n (sub_rev rvs) = true.
Proof.
  induction rvs as [|v r IH]; intros all; [reflexivity|]. inversion all; subst.
  cbn [sub_rev sub_scoped tm_scoped]. rewrite IH by assumption. cbn. now apply Nat.ltb_lt.
Qed.

Lemma objlist_scoped n vs : Forall (fun v => v < n) vs -> tm_scoped n (objlist vs) = true.
Proof.
  intros all. unfold objlist.
  destruct vs as [|v [|w r]]; cbn [tm_scoped]; try (apply sub_rev_scoped; now apply Forall_rev).
  inversion all. now apply Nat.ltb_lt.
Qed.

Lemma seq_below start k n : start + k <= n -> Forall (fun v => v < n) (seq start k).
Proof. intros enough. apply Forall_forall. intros v member. apply in_seq in member. lia. Qed.

Lemma stars_scoped n : ctx_scoped (stars n) = true.
Proof. induction n; [reflexivity|]. cbn [stars ctx_scoped ty_scoped]. now rewrite IHn. Qed.

Lemma psub_L_below a b c n : psub_objects a b c <= n ->
  Forall (fun v => v < n) (psub_L1 a ++ [a] ++ psub_L2 a c) /\
  Forall (fun v => v < n) (psub_L1 a ++ psub_Phi a b c ++ psub_L2 a c) /\
  Forall (fun v => v < n) (psub_Phi a b c) /\ a < n /\ psub_Z a b c < n.
Proof.
  unfold psub_objects, psub_L1, psub_L2, psub_Phi, psub_Z. intros enough.
  assert (l1 : Forall (fun v => v < n) (seq 0 a)) by (apply seq_below; lia).
  assert (l2 : Forall (fun v => v < n) (seq (S a) c)) by (apply seq_below; lia).
  assert (ph : Forall (fun v => v < n) (seq (S (a + c)) (S b))) by (apply seq_below; lia).
  assert (x : Forall (fun v => v < n) [a]) by (constructor; [lia|constructor]).
  split; [apply Forall_app; split; [exact l1|apply Forall_app; split; [exact x|exact l2]]|].
  split; [apply Forall_app; split; [exact l1|apply Forall_app; split; [exact ph|exact l2]]|].
  split; [exact ph|]. split; lia.
Qed.

Lemma mm_scoped p : rule_scoped (mm_rule p) = true.
Proof.
  unfold rule_scoped. destruct p as [n|a b c]; cbn [mm_rule parameters arity result].
  - rewrite stars_scoped. reflexivity.
  - unfold psub_arity, psub_result, psub_f_ty, psub_g_ty, mm_hom.
    cbn [ctx_scoped ty_scoped len tm_scoped]. rewrite stars_len, stars_scoped.
    destruct (psub_L_below a b c (psub_objects a b c)) as (f & r & g & x & z); [lia|].
    destruct (psub_L_below a b c (S (psub_objects a b c))) as (f' & r' & g' & x' & z'); [lia|].
    destruct (psub_L_below a b c (S (S (psub_objects a b c)))) as (f'' & r'' & g'' & x'' & z''); [lia|].
    rewrite (objlist_scoped _ _ f), (objlist_scoped _ _ g'), (objlist_scoped _ _ r'').
    apply Nat.ltb_lt in z, x', z''. rewrite z, x', z''. cbn. first [reflexivity|apply Nat.leb_le; lia].
Qed.
End Multimap.

(* Unfolding definitions leaves these rules alone, when no definition has one of
   their names. *)
Section Unfold.
Context (sig : Signature) (defs : definitions sig).
Context (tags : mm_name -> constants sig) (fresh : forall p, defs (tags p) = None).

Lemma unfold_sub_rev rvs : unfold_sub sig defs (sub_rev (K:=constants sig) rvs) = sub_rev rvs.
Proof. induction rvs; cbn [sub_rev unfold_sub unfold_tm]; congruence. Qed.

Lemma unfold_objlist vs : unfold_tm sig defs (@objlist _ tags vs) = objlist tags vs.
Proof.
  unfold objlist. destruct vs as [|v [|w r]]; [|reflexivity|];
    cbn [unfold_tm unfold_data]; rewrite fresh; unfold sub_of; now rewrite unfold_sub_rev.
Qed.

Lemma unfold_stars n : unfold_ctx sig defs (stars (K:=constants sig) n) = stars n.
Proof. induction n; cbn [stars unfold_ctx unfold_ty]; congruence. Qed.

Lemma unfold_mm_rule p : unfold_rule sig defs (@mm_rule _ tags p) = mm_rule tags p.
Proof.
  unfold unfold_rule. destruct p as [n|a b c]; cbn [mm_rule parameters premises arity arity_marks
    result declared is_lift shape map].
  - now rewrite unfold_stars.
  - unfold psub_arity, psub_result, psub_f_ty, psub_g_ty, mm_hom.
    cbn [unfold_ctx unfold_ty unfold_tm]. now rewrite unfold_stars, !unfold_objlist.
Qed.
End Unfold.

(* The results are well-formed types, in every kernel that has these formers. *)
Section Typed.
Context (sig : Signature) (kit : formers (constants sig)).
Context (tags : mm_name -> constants sig).
Hypothesis has_mm : forall p, head (rule_of kit) (tags p) d_nil = Some (mm_rule tags p).

Lemma sub_rev_typed ms G rvs : ok_ctx sig kit ms G ->
  Forall (fun v => lookup G v = Some star) rvs ->
  ok_sub sig kit ms G (sub_rev rvs) (stars (length rvs)) [].
Proof.
  intros w. induction rvs as [|v r IH]; intros all; cbn [sub_rev stars length].
  - now apply ok_nil.
  - apply ok_snoc; [apply IH; exact (Forall_inv_tail all)| |reflexivity].
    cbn [subst_ty]. apply ok_var; [exact w|exact (Forall_inv all)].
Qed.

Lemma objlist_typed ms G vs : ok_ctx sig kit ms G -> vs <> [] ->
  Forall (fun v => lookup G v = Some star) vs ->
  ok_tm sig kit ms G (objlist tags vs) star.
Proof.
  intros w nonempty all. unfold objlist.
  destruct vs as [|v [|w' r]]; [contradiction|apply ok_var; [exact w|exact (Forall_inv all)]|].
  change star with (subst_ty (K:=constants sig) (result (mm_rule tags (mm_list (length (v :: w' :: r) - 2))))
    (sub_of (v :: w' :: r))).
  apply (ok_former sig kit ms G _ d_nil); [apply has_mm| |apply no_premise].
  cbn [mm_rule arity]. unfold sub_of.
  replace (S (S (length (v :: w' :: r) - 2))) with (length (rev (v :: w' :: r)))
    by (rewrite length_rev; cbn [length]; lia).
  apply sub_rev_typed; [exact w|now apply Forall_rev].
Qed.

Lemma lookup_extend_below (G : Ctx (constants sig)) A i : i < len G -> lookup (extend G A) i = lookup G i.
Proof. intros below. cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.

Lemma stars_ctx ms n : ok_ctx sig kit ms (stars n).
Proof. induction n; cbn [stars]; [apply ok_empty|]. apply ok_extend; [exact IHn|now apply ok_star]. Qed.

Lemma hom_typed ms G vs z : ok_ctx sig kit ms G -> vs <> [] ->
  Forall (fun v => lookup G v = Some star) vs -> lookup G z = Some star ->
  ok_ty sig kit ms G (mm_hom tags vs z).
Proof.
  intros w nonempty all found. apply ok_arr; [now apply objlist_typed|now apply ok_var].
Qed.

Lemma stars_below n vs : Forall (fun v => v < n) vs ->
  Forall (fun v => lookup (stars (K:=constants sig) n) v = Some star) vs.
Proof. intros all. eapply Forall_impl; [|exact all]. intros v below. now apply lookup_stars. Qed.

Lemma extend_below (G : Ctx (constants sig)) A vs : Forall (fun v => v < len G) vs ->
  Forall (fun v => lookup G v = Some star) vs ->
  Forall (fun v => lookup (extend G A) v = Some star) vs.
Proof.
  intros below found. apply Forall_forall. intros v member.
  rewrite lookup_extend_below by (now apply (proj1 (Forall_forall _ _) below)).
  now apply (proj1 (Forall_forall _ _) found).
Qed.

Theorem mm_result_typed ms p :
  ok_ty sig kit ms (arity (mm_rule tags p)) (result (mm_rule tags p)).
Proof.
  destruct p as [n|a b c]; cbn [mm_rule arity result].
  - apply ok_star, stars_ctx.
  - set (n := psub_objects a b c).
    destruct (psub_L_below a b c n) as (f & r & g & x & z); [lia|].
    assert (base : forall vs, Forall (fun v => v < n) vs ->
      Forall (fun v => lookup (stars (K:=constants sig) n) v = Some star) vs) by apply stars_below.
    assert (nonempty_f : psub_L1 a ++ [a] ++ psub_L2 a c <> []) by (intros e; apply app_eq_nil in e as [_ e]; discriminate).
    assert (nonempty_r : psub_L1 a ++ psub_Phi a b c ++ psub_L2 a c <> []).
    { intros e. apply app_eq_nil in e as [_ e]. apply app_eq_nil in e as [e _]. discriminate. }
    assert (nonempty_g : psub_Phi a b c <> []) by discriminate.
    assert (len0 : len (stars (K:=constants sig) n) = n) by apply stars_len.
    assert (wf : ok_ctx sig kit ms (extend (stars n) (psub_f_ty tags a b c))).
    { apply ok_extend; [apply stars_ctx|]. apply hom_typed; [apply stars_ctx|exact nonempty_f|now apply base|].
      now apply lookup_stars. }
    assert (len1 : len (extend (stars (K:=constants sig) n) (psub_f_ty tags a b c)) = S n)
      by (cbn [len]; now rewrite len0).
    assert (below1 : forall vs, Forall (fun v => v < n) vs ->
      Forall (fun v => lookup (extend (stars n) (psub_f_ty tags a b c)) v = Some star) vs).
    { intros vs all. apply extend_below; [rewrite len0; exact all|now apply base]. }
    assert (wf2 : ok_ctx sig kit ms (psub_arity tags a b c)).
    { apply ok_extend; [exact wf|]. apply hom_typed; [exact wf|exact nonempty_g|now apply below1|].
      rewrite lookup_extend_below by (rewrite ?len0, ?stars_len; exact x). now apply lookup_stars. }
    unfold psub_result. apply hom_typed; [exact wf2|exact nonempty_r| |].
    + unfold psub_arity. apply extend_below; [cbn [len]; rewrite ?stars_len; eapply Forall_impl; [|exact r]; intros v hv; unfold n in *; cbn [len] in *; rewrite ?stars_len in *; lia|].
      now apply below1.
    + unfold psub_arity. rewrite lookup_extend_below by (rewrite ?len1; cbn [len]; rewrite ?stars_len; lia).
      rewrite lookup_extend_below by (rewrite ?len0, ?stars_len; exact z). now apply lookup_stars.
Qed.
End Typed.
