(* The shapes of cells, for the rules about t ≡ u (Core/Contract.v): the generic
   cell of a type with its poles, composites and units of 1-cells of a type as
   coherences, the context of a cell with a varying end, and the context of
   inverse data. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst.
Import ListNotations.

Section Cells.
Context {K : Type}.

(* The generic type of A's shape, over its generic boundary, and A's boundary as a
   substitution. [mid] says that A is the type of maps under cells in a middle gap
   (code g ≥ 2, Typing.v's gap_ok). The source of such maps is a list ⟪S₁ … S_m⟫ of
   inputs, and its generic type keeps them: the poles are m inputs and the target,
   and the source is the list of the first m, with the list's head. Elsewhere the
   source is one pole. *)
Fixpoint sphere_at (mid : bool) (A : Ty K) : Ctx K * Ty K * Sub K := match A with
  | star => (empty, star, sub_empty)
  | arrg B t u g => match mid, B, t with
      | true, star, former k ix l => let m := sub_len l in
          (fold_left extend (repeat star (S m)) empty, arrg star (former k ix (ids m)) (var m) g, sub_extend l u)
      | _, _, _ => let '(P, G, s) := sphere_at (match g with S (S _) => true | _ => mid end) B in
          (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g, sub_extend (sub_extend s t) u) end
  | eqv B t u => let '(P, G, s) := sphere_at mid B in
      (extend (extend P G) G, eqv G (var (len P)) (var (S (len P))), sub_extend (sub_extend s t) u) end.
Notation sphere := (sphere_at false).
Definition is_star (A : Ty K) := match A with star => true | _ => false end.
(* The generic type replaces the source of a map by a variable, so it has a type only
   when the gap is the first or the last (Typing.v, gap_ok) *)
Fixpoint low_gaps (A : Ty K) : bool := match A with
  | star => true | arrg B _ _ g => Nat.leb g 1 && low_gaps B | eqv B _ _ => low_gaps B end.
(* Only the last gap: the types that the shapes of Contract*.v describe *)
Fixpoint last_gaps (A : Ty K) : bool := match A with
  | star => true | arrg B _ _ g => Nat.eqb g 0 && last_gaps B | eqv B _ _ => last_gaps B end.
Lemma last_low A : last_gaps A = true -> low_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; discriminate. Qed.
Fixpoint last_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => last_ctx G && last_gaps A end.
Lemma last_lookup G x A : last_ctx G = true -> lookup G x = Some A -> last_gaps A = true.
Proof.
  induction G as [|G IH B]; cbn; [discriminate|]. intros h. apply andb_true_iff in h as [h b].
  destruct (Nat.eqb x (len G)); [now intros [= <-]|auto].
Qed.
Lemma low_subst A s : low_gaps (subst_ty A s) = low_gaps A.
Proof. induction A as [|B IH t u g|B IH t u]; cbn; congruence. Qed.
Fixpoint low_ctx (G : Ctx K) : bool := match G with empty => true | extend G A => low_ctx G && low_gaps A end.
Lemma low_lookup G x A : low_ctx G = true -> lookup G x = Some A -> low_gaps A = true.
Proof.
  induction G as [|G IH B]; cbn; [discriminate|]. intros h. apply andb_true_iff in h as [h b].
  destruct (Nat.eqb x (len G)); [now intros [= <-]|auto].
Qed.
(* Low gaps at the chosen cells of type ≡ only: the cells that a contraction puts refl at *)
Definition low_at (chosen : nat -> bool) (D : Ctx K) : Prop :=
  forall c B a b, chosen c = true -> lookup D c = Some (eqv B a b) -> low_gaps B = true.
Lemma low_ctx_at chosen D : low_ctx D = true -> low_at chosen D.
Proof. intros h c B a b _ e. exact (low_lookup D c _ h e). Qed.
Lemma last_ctx_low G : last_ctx G = true -> low_ctx G = true.
Proof. induction G as [|G IH B]; cbn; [reflexivity|]. intros h. apply andb_true_iff in h as [h b]. now rewrite IH, last_low. Qed.
Lemma last_subst A s : last_gaps (subst_ty A s) = last_gaps A.
Proof. induction A as [|B IH t u g|B IH t u]; cbn; congruence. Qed.
Lemma pure_last A : pure_ty A = true -> last_gaps A = true.
Proof. induction A as [|B IH t u [|g]|B IH t u]; cbn; auto; try discriminate. intros h. parts. auto. Qed.
Definition poles A := fst (fst (sphere A)).
Definition generic A := snd (fst (sphere A)).
Definition boundary A := snd (sphere A).
(* Induction over sphere_at: the middle case, or a step over the sphere of B *)
Local Ltac sphere_cases IH mid B t :=
  cbn [sphere_at]; destruct mid; [destruct B as [|? ? ? ?|? ? ?]; [destruct t as [?| ? ? ?|? ? ?]|..]|];
  try (match goal with |- context [sphere_at ?m ?B0] => specialize (IH m); destruct (sphere_at m B0) as [[? ?] ?] end).
Lemma last_generic_at mid A : last_gaps (snd (fst (sphere_at mid A))) = last_gaps A.
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [reflexivity|..]; sphere_cases IH mid B t; cbn [fst snd last_gaps] in *; congruence.
Qed.
Lemma low_generic_at mid A : low_gaps (snd (fst (sphere_at mid A))) = low_gaps A.
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [reflexivity|..]; sphere_cases IH mid B t; cbn [fst snd low_gaps] in *; congruence.
Qed.
Lemma len_fold_stars m : len (fold_left extend (repeat (@star K) m) empty) = m.
Proof.
  enough (e : forall G, len (fold_left extend (repeat (@star K) m) G) = len G + m) by (rewrite e; reflexivity).
  induction m as [|m IH]; intros G; cbn; [lia|]. rewrite IH. cbn. lia.
Qed.
Lemma sub_len_ids m : sub_len (@ids K m) = m. Proof. induction m; cbn; auto. Qed.
(* The generic type is its own generic type, over the same poles, with the identity boundary *)
(* The two cases of sphere_at at a cell type *)
Lemma sphere_arrg_cases mid B t u g :
  (exists k ix l, mid = true /\ B = star /\ t = former k ix l /\ sphere_at mid (arrg B t u g) =
     (fold_left extend (repeat star (S (sub_len l))) empty, arrg star (former k ix (ids (sub_len l))) (var (sub_len l)) g, sub_extend l u)) \/
  sphere_at mid (arrg B t u g) = let '(P, G, s) := sphere_at (match g with S (S _) => true | _ => mid end) B in
     (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g, sub_extend (sub_extend s t) u).
Proof. destruct mid; [destruct B; [destruct t as [| |k ix l]|..]|]; try (right; reflexivity). left. now exists k, ix, l. Qed.
Lemma sphere_idem_at mid A : let '(P, G, s) := sphere_at mid A in sphere_at mid G = (P, G, ids (len P)).
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [reflexivity|..].
  - destruct (sphere_arrg_cases mid B t u g) as [(k & ix & l & -> & -> & -> & ->) | ->].
    + cbn [sphere_at]. rewrite sub_len_ids, len_fold_stars. reflexivity.
    + specialize (IH (match g with S (S _) => true | _ => mid end)). destruct (sphere_at _ B) as [[P G] r].
      destruct (sphere_arrg_cases mid G (var (len P)) (var (S (len P))) g) as [(k & ix & l & _ & _ & e & _) | ->]; [discriminate|].
      rewrite IH. reflexivity.
  - specialize (IH mid). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] r]. cbn [sphere_at]. rewrite IH. reflexivity.
Qed.
Lemma boundary_len_at mid A : sub_len (snd (sphere_at mid A)) = len (fst (fst (sphere_at mid A))).
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [reflexivity|..]; sphere_cases IH mid B t; cbn [fst snd sub_len len] in *;
    rewrite ?len_fold_stars; congruence.
Qed.
(* The sources that sphere_at reads as lists: the source of each map under a cell in a
   middle gap. The other lemmas about spheres hold when each of them is a list
   (substitution) or stays one (maps). *)
Fixpoint mid_srcs_at (mid : bool) (A : Ty K) : list (Tm K) := match A with
  | star => []
  | arrg B t u g => match mid, B with true, star => [t] | _, _ => mid_srcs_at (match g with S (S _) => true | _ => mid end) B end
  | eqv B _ _ => mid_srcs_at mid B end.
Lemma low_mid_srcs A : low_gaps A = true -> mid_srcs_at false A = [].
Proof. induction A as [|B IH t u [|[|g]]|B IH t u]; cbn; intros h; parts; auto; discriminate. Qed.
Definition is_former (t : Tm K) : bool := match t with former _ _ _ => true | _ => false end.
(* At a cell type that is not in the middle case, sphere_at steps over B *)
Lemma sphere_step mid B t u g : ~ (mid = true /\ B = star /\ is_former t = true) ->
  sphere_at mid (arrg B t u g) = let '(P, G, s) := sphere_at (match g with S (S _) => true | _ => mid end) B in
     (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g, sub_extend (sub_extend s t) u).
Proof.
  intros h. destruct (sphere_arrg_cases mid B t u g) as [(k & ix & l & e1 & e2 & e3 & _) | e]; [|exact e].
  exfalso. apply h. subst. now repeat split.
Qed.
(* Each source that sphere_at reads as a list is one. Typing gives it (Typing.v, gap_ok,
   width_list), and the sphere then commutes with substitution (ContractInduction.v). *)
Definition lists_at mid A := forallb is_former (mid_srcs_at mid A).
Lemma low_lists A : low_gaps A = true -> lists_at false A = true.
Proof. intros h. unfold lists_at. now rewrite low_mid_srcs. Qed.
Lemma mid_srcs_subst mid A s : mid_srcs_at mid (subst_ty A s) = map (fun t => subst_tm t s) (mid_srcs_at mid A).
Proof. revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; cbn [subst_ty mid_srcs_at]; auto. destruct mid; [destruct B|]; cbn [subst_ty]; auto. Qed.
Lemma lists_subst mid A s : lists_at mid A = true -> lists_at mid (subst_ty A s) = true.
Proof.
  unfold lists_at. rewrite mid_srcs_subst. induction (mid_srcs_at mid A) as [|[| |k ix l] ts IH]; cbn; auto; discriminate.
Qed.
Lemma mid_srcs_step mid B t u g : ~ (mid = true /\ B = star) ->
  mid_srcs_at mid (arrg B t u g) = mid_srcs_at (match g with S (S _) => true | _ => mid end) B.
Proof. intros h. cbn [mid_srcs_at]. destruct mid; [destruct B|]; auto. exfalso. now apply h. Qed.
Lemma generic_star_at mid B : snd (fst (sphere_at mid B)) = star -> B = star.
Proof.
  destruct B as [|B t u g|B t u]; [auto|..].
  - destruct (sphere_arrg_cases mid B t u g) as [(k & ix & l & _ & _ & _ & ->) | ->]; [discriminate|]. destruct (sphere_at _ B) as [[? ?] ?]. discriminate.
  - cbn [sphere_at]. destruct (sphere_at _ B) as [[? ?] ?]. discriminate.
Qed.
Lemma lists_generic_at mid A : lists_at mid A = true -> lists_at mid (snd (fst (sphere_at mid A))) = true.
Proof.
  unfold lists_at. revert mid. induction A as [|B IH t u g|B IH t u]; intros mid hs; [reflexivity|..].
  - destruct (sumbool_of_bool (mid && is_star B)) as [ms|ms].
    + apply andb_true_iff in ms as [-> sB]. destruct B; try discriminate. cbn [mid_srcs_at forallb] in hs. destruct t as [| |k ix l]; try discriminate. reflexivity.
    + assert (nm : ~ (mid = true /\ B = star)) by (intros [-> ->]; discriminate).
      rewrite (sphere_step mid B t u g) by (intros (f1 & f2 & _); tauto). rewrite (mid_srcs_step mid B t u g nm) in hs. specialize (IH _ hs).
      pose proof (generic_star_at (match g with S (S _) => true | _ => mid end) B) as gs.
      destruct (sphere_at _ B) as [[P G] r]. cbn [fst snd] in *. rewrite mid_srcs_step; [exact IH|]. intros [f1 f2]. apply nm. split; [exact f1|]. now apply gs.
  - cbn [mid_srcs_at] in hs. specialize (IH _ hs). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] r]. cbn [fst snd mid_srcs_at] in *. exact IH.
Qed.
Lemma last_generic A : last_gaps (generic A) = last_gaps A. Proof. apply last_generic_at. Qed.
Lemma low_generic A : low_gaps (generic A) = low_gaps A. Proof. apply low_generic_at. Qed.

(* Θ, b : B, c : a ≡ b *)
Definition motive_ctx (P : Ctx K) (B : Ty K) (a : Tm K) : Ctx K := extend (extend P B) (eqv B a (var (len P))).

(* p ; q for p : x → y and q : y → z, and 1_x, as coherences over the shape of A *)
Definition then_ctx (A : Ty K) : Ctx K := let G := generic A in let n := len (poles A) in
  extend (extend (extend (extend (extend (poles A) G) G) (arr G (var n) (var (S n)))) G) (arr G (var (S n)) (var (n + 3))).
Definition then_ (A : Ty K) (x y z p q : Tm K) : Tm K := let n := len (poles A) in
  coh (then_ctx A) (arr (generic A) (var n) (var (n + 3)))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) x) y) p) z) q).
Definition unit_ (A : Ty K) (x : Tm K) : Tm K := let n := len (poles A) in
  coh (extend (poles A) (generic A)) (arr (generic A) (var n) (var n)) (sub_extend (boundary A) x).

(* a b : A, t : a → b, s s' : b → a, l : s ; t ≡ 1_b, r : t ; s' ≡ 1_a *)
Definition data_ctx (G : Ty K) : Ctx K := let n := len (poles G) in
  let a := var n in let b := var (n + 1) in let t := var (n + 2) in
  extend (extend (extend (extend (extend (extend (extend (poles G) G) G) (arr G a b)) (arr G b a)) (arr G b a))
    (eqv (arr G b b) (then_ G b a b (var (n + 3)) t) (unit_ G b))) (eqv (arr G a a) (then_ G a b a t (var (n + 4))) (unit_ G a)).
Definition data_sub A (a b t s s' l r : Tm K) : Sub K :=
  sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) a) b) t) s) s') l) r.

End Cells.
(* Induction over sphere_at: the middle case, or a step over the sphere of B *)
Ltac sphere_cases IH mid B t :=
  cbn [sphere_at]; destruct mid; [destruct B as [|? ? ? ?|? ? ?]; [destruct t as [?| ? ? ?|? ? ?]|..]|];
  try (match goal with |- context [sphere_at ?m ?B0] => specialize (IH m); destruct (sphere_at m B0) as [[? ?] ?] end).
(* Destruct the sphere of B at whatever flag the goal has *)
Ltac destruct_sphere B := match goal with |- context [sphere_at ?m B] => destruct (sphere_at m B) as [[? ?] ?] end.
Notation sphere := (sphere_at false).
