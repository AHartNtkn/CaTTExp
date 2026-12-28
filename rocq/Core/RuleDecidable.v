(* Typing with the coherence rule is decidable: the rank of Core/CheckerComplete.v exists.

   The rank of a head with its index is one more than the ranks of the heads inside the
   index and the dimensions of the context Δ of the index. The dimensions are there for
   one reason. Contracting c : u ≡_B y puts refl_u into the premises, and refl_u is a head
   that the index need not contain. Its own context is the sphere of B with a cell, so its
   rank is dim B + 1, which is the dimension of the entry c. In a middle gap the generic type
   of B also keeps the list of inputs of its map, with the list's head. So a constant [cap]
   that bounds the rank of these heads is added to the dimensions ([refl_height]). That they
   are bounded is a condition on the table ([typed_calm] in [rule_falls]). It holds with
   cap = 0 when every source has one input, since then no gap is a middle one. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractPoint Core.ContractSteps Core.ContractTable Core.CheckerComplete.
Import ListNotations.

Section Rank.
Context {K : Type} (cell : coh_name -> K) (bonus : K -> nat).
(* A bound for the heads of lists of inputs. The generic type of a cell in a middle gap keeps
   the list of its map, so refl of such a cell has that head in its index. *)
Context (cap : nat).
(* What a head counts of its index beyond this: it reads the index, the height of the
   index's first context and the height of the whole index. It is 0 for the rule's heads.
   For the heads of structures (Core/StructuresDecidable.v) it counts the length and the
   dimension of the signature, since their rows recurse on its prefixes. *)
Context (weight : K -> Data K -> nat -> nat -> nat).
(* The highest dimension of an entry *)
Fixpoint dims (G : Ctx K) : nat := match G with empty => 0 | extend G A => Nat.max (dims G) (dim A) end.
Definition size (ix : Data K) : nat := match ix with d_ctx D _ _ => cap + dims D | d_ty G _ => cap + dim G | _ => 0 end.
Fixpoint h_ty (A : Ty K) : nat := match A with star => 0 | arrg B t u _ | eqv B t u => Nat.max (h_ty B) (Nat.max (h_tm t) (h_tm u)) end
with h_tm (t : Tm K) : nat := match t with
  | var _ => 0 | coh D A s => Nat.max (h_ctx D) (Nat.max (h_ty A) (h_sub s))
  | former k ix s => Nat.max (bonus k + S (Nat.max (Nat.max (h_data ix) (size ix)) (weight k ix (match ix with d_ctx D _ _ => h_ctx D | _ => 0 end) (h_data ix)))) (h_sub s) end
with h_ctx (G : Ctx K) : nat := match G with empty => 0 | extend G A => Nat.max (h_ctx G) (h_ty A) end
with h_sub (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend s t => Nat.max (h_sub s) (h_tm t) end
with h_data (d : Data K) : nat := match d with
  | d_nil => 0 | d_ctx G _ d => Nat.max (h_ctx G) (h_data d) | d_ty A d => Nat.max (h_ty A) (h_data d)
  | d_tm t d => Nat.max (h_tm t) (h_data d) | d_sub s d => Nat.max (h_sub s) (h_data d) end.
Definition h_first (ix : Data K) : nat := match ix with d_ctx D _ _ => h_ctx D | _ => 0 end.
Definition rank (k : K) (ix : Data K) : nat := bonus k + S (Nat.max (Nat.max (h_data ix) (size ix)) (weight k ix (h_first ix) (h_data ix))).
Lemma high_is : (forall A, high_ty K rank A = h_ty A) /\ (forall t, high_tm K rank t = h_tm t) /\ (forall G, high_ctx K rank G = h_ctx G) /\ (forall s, high_sub K rank s = h_sub s) /\ (forall d : Data K, True).
Proof. apply syntax_data_ind; intros; cbn; auto. Qed.

(* Substitution brings in only the heads of the substitution. *)
Lemma h_lookup s i : h_tm (sub_lookup s i) <= h_sub s.
Proof. induction s as [|s IH t]; cbn; [lia|]. destruct (Nat.eqb i (sub_len s)); lia. Qed.
Lemma h_subst : (forall A s, h_ty (subst_ty A s) <= Nat.max (h_ty A) (h_sub s)) /\ (forall t s, h_tm (subst_tm t s) <= Nat.max (h_tm t) (h_sub s)) /\
  (forall r s, h_sub (compose r s) <= Nat.max (h_sub r) (h_sub s)).
Proof.
  apply syntax_ind; intros; cbn;
    repeat match goal with H : forall s : Sub K, _ <= _ |- context [subst_ty _ ?s] => specialize (H s) | H : forall s : Sub K, _ <= _ |- context [subst_tm _ ?s] => specialize (H s)
      | H : forall s : Sub K, _ <= _ |- context [compose _ ?s] => specialize (H s) end; try lia. apply h_lookup.
Qed.
Lemma h_arguments n ts : Forall (fun t => h_tm t <= n) ts -> h_sub (arguments ts) <= n.
Proof.
  unfold arguments. assert (g : forall s, h_sub s <= n -> Forall (fun t => h_tm t <= n) ts -> h_sub (fold_left sub_extend ts s) <= n).
  { induction ts as [|t ts IH]; cbn; intros s l a; [exact l|]. inversion a; subst. apply IH; [cbn; lia|assumption]. }
  apply g. cbn. lia.
Qed.
Lemma h_context n As : Forall (fun A => h_ty A <= n) As -> h_ctx (context As) <= n.
Proof.
  unfold context. assert (g : forall G, h_ctx G <= n -> Forall (fun A => h_ty A <= n) As -> h_ctx (fold_left extend As G) <= n).
  { induction As as [|A As IH]; cbn; intros G l a; [exact l|]. inversion a; subst. apply IH; [cbn; lia|assumption]. }
  apply g. cbn. lia.
Qed.
Lemma forall_map {X Y} (f : X -> Y) (P : Y -> Prop) l : (forall x, P (f x)) -> Forall P (map f l).
Proof. intros h. induction l; cbn; constructor; auto. Qed.
Lemma h_ids n : h_sub (ids n) = 0. Proof. induction n; cbn; lia. Qed.
Lemma h_entry D x : h_ty (entry D x) <= h_ctx D /\ dim (entry D x) <= dims D.
Proof.
  unfold entry. induction D as [|D IH A]; cbn; [lia|]. destruct (Nat.eqb x (len D)); [lia|]. destruct (lookup D x); cbn in *; lia.
Qed.
(* The lists that the generic type of A keeps have heads of rank at most [cap]. *)
Definition low_list (t : Tm K) : Prop := match t with former k ix _ => rank k ix <= cap | _ => False end.
Definition calm (A : Ty K) : Prop := Forall low_list (mid_srcs_at false A).
Lemma calm_subst A s : calm A -> calm (subst_ty A s).
Proof. unfold calm. rewrite mid_srcs_subst. induction 1 as [|t ts l _ IH]; cbn; constructor; [now destruct t|exact IH]. Qed.
Lemma low_calm A : low_gaps A = true -> calm A. Proof. intros h. unfold calm. rewrite (low_mid_srcs A h). constructor. Qed.
Lemma h_stars m : h_ctx (fold_left extend (repeat star m) empty) = 0 /\ dims (fold_left extend (repeat star m) empty) = 0.
Proof.
  enough (e : forall G, h_ctx (fold_left extend (repeat star m) G) = h_ctx G /\ dims (fold_left extend (repeat star m) G) = dims G) by apply e.
  induction m as [|m IH]; intros G; cbn [repeat fold_left]; [auto|]. destruct (IH (extend G star)) as [-> ->]. cbn [h_ctx dims h_ty dim]. lia.
Qed.
Lemma calm_mid A : Forall low_list (mid_srcs_at true A) -> calm A.
Proof.
  unfold calm. induction A as [|B IH t u g|B IH t u]; cbn [mid_srcs_at]; auto. intros h. destruct B; [constructor|..]; destruct g as [|[|]]; auto.
Qed.
Definition calm_ctx (D : Ctx K) : Prop := forall x A, lookup D x = Some A -> calm A.
Lemma calm_extend D A : calm_ctx D -> calm A -> calm_ctx (extend D A).
Proof. intros h a x B. cbn [lookup]. destruct (Nat.eqb x (len D)); [now intros [= <-]|apply h]. Qed.
Lemma calm_stars m : calm_ctx (fold_left extend (repeat star m) empty).
Proof.
  enough (e : forall G, calm_ctx G -> calm_ctx (fold_left extend (repeat star m) G)) by (apply e; intros x A; discriminate).
  induction m as [|m IH]; intros G h; cbn [repeat fold_left]; [exact h|]. apply IH, calm_extend; [exact h|constructor].
Qed.
Lemma h_sphere mid B : Forall low_list (mid_srcs_at mid B) -> let '(P, G, s) := sphere_at mid B in
  h_ctx P <= cap /\ h_ty G <= cap /\ h_sub s <= h_ty B /\ dims P <= dim B /\ dim G = dim B /\ Forall low_list (mid_srcs_at mid G) /\ is_star G = is_star B /\ calm_ctx P.
Proof.
  revert mid. induction B as [|B IH t u g|B IH t u]; intros mid l.
  - cbn. repeat split; auto; try lia. intros x A; discriminate.
  - destruct (mid && is_star B) eqn:here.
    + apply andb_true_iff in here as [-> b]. destruct B; try discriminate. cbn [mid_srcs_at] in l. inversion l as [|? ? l1 _]; subst. destruct t as [| |k ix s]; try contradiction.
      cbn [low_list] in l1. cbn [sphere_at]. destruct (h_stars (S (sub_len s))) as [-> ->]. unfold rank in *.
      cbn [dims dim is_star mid_srcs_at h_ty h_tm h_sub]. rewrite h_ids. fold (h_first ix). repeat split; try lia; [constructor; [exact l1|constructor]|apply calm_stars].
    + assert (nm : ~ (mid = true /\ B = star)) by (intros [-> ->]; discriminate). rewrite (sphere_step mid B t u g) by tauto. rewrite (mid_srcs_step mid B t u g nm) in l.
      specialize (IH _ l). destruct (sphere_at _ B) as [[P G] s]. destruct IH as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8).
      assert (cG : calm G) by (destruct g as [|[|]]; [destruct mid|destruct mid|]; auto using calm_mid).
      rewrite (mid_srcs_step mid G) by (intros [-> ->]; destruct B; discriminate). cbn [h_ctx dims dim is_star h_ty h_tm h_sub]. repeat split; try lia; [exact a6|auto using calm_extend].
  - cbn [mid_srcs_at] in l. specialize (IH _ l). cbn [sphere_at]. destruct (sphere_at mid B) as [[P G] s]. destruct IH as (a1 & a2 & a3 & a4 & a5 & a6 & a7 & a8).
    assert (cG : calm G) by (destruct mid; auto using calm_mid).
    cbn [h_ctx dims dim is_star h_ty h_tm h_sub mid_srcs_at]. repeat split; try lia; [exact a6|auto using calm_extend].
Qed.
Lemma h_shape B : calm B -> h_ctx (poles B) <= cap /\ h_ty (generic B) <= cap /\ h_sub (boundary B) <= h_ty B /\ dims (poles B) <= dim B /\ dim (generic B) = dim B /\ calm (generic B) /\ calm_ctx (poles B).
Proof. intros l. pose proof (h_sphere false B l) as h. unfold poles, generic, boundary, calm. destruct (sphere_at false B) as [[P G] s]. cbn [fst snd]. tauto. Qed.
Lemma calm_entry D x : calm_ctx D -> calm (entry D x).
Proof. intros h. unfold entry. destruct (lookup D x) as [A|] eqn:e; [exact (h x A e)|constructor]. Qed.

(* Contraction *)
Section Steps.
Context (r : Ty K -> Tm K -> Tm K) (chosen : nat -> bool) (D : Ctx K) (n : nat).
Hypothesis low : h_ctx D <= n.
Hypothesis small : cap + dims D <= n.
Hypothesis quiet : calm_ctx D.
Hypothesis good : forall B u, calm B -> dim B < dims D -> h_ty B <= n -> h_tm u <= n -> h_tm (r B u) <= n.
Lemma h_take s c s' : h_sub s <= n -> take r chosen D s c = Some s' -> h_sub s' <= n.
Proof.
  intros l. unfold take. destruct (h_entry D c) as [e1 e2]. pose proof (proj1 h_subst (entry D c) s) as e3. pose proof (dim_subst (entry D c) s) as e4. pose proof (calm_subst _ s (calm_entry D c quiet)) as e5.
  destruct (subst_ty (entry D c) s) as [| |B a b] eqn:shape; try discriminate. cbn in e3, e4.
  destruct (gone_end chosen a b) as [[y u]|] eqn:g; [|discriminate]. destruct (_ || _); [discriminate|]. intros [= <-].
  assert (hu : h_tm u <= n) by (unfold gone_end in g; destruct a, b; repeat match type of g with (if ?x then _ else _) = _ => destruct x end; try discriminate; injection g as _ <-; cbn in *; lia).
  eapply Nat.le_trans; [apply h_subst|]. apply Nat.max_lub; [exact l|]. unfold step, put. apply h_arguments, forall_map. intros i.
  destruct (Nat.eqb i c); [|destruct (Nat.eqb i y); [exact hu|cbn; lia]].
  change (calm B) in e5. apply good; [now apply calm_subst|rewrite dim_subst; lia| |exact hu]. eapply Nat.le_trans; [apply h_subst|]. apply Nat.max_lub; [lia|].
  unfold set_var. apply h_arguments, forall_map. intros j. destruct (Nat.eqb j y); [exact hu|cbn; lia].
Qed.
Lemma h_reduce fuel : forall s s', h_sub s <= n -> reduce r chosen fuel D s = Some s' -> h_sub s' <= n.
Proof.
  induction fuel as [|fuel IH]; intros s s' l; cbn [reduce]; destruct (next chosen D s) as [c|]; try discriminate; try (intros [= <-]; exact l).
  destruct (take r chosen D s c) as [s1|] eqn:t; [|discriminate]. apply IH. exact (h_take s c s1 l t).
Qed.
Lemma h_contract G k keep : contract r chosen D = Some (G, k, keep) -> h_ctx G <= n /\ h_sub k <= n /\ h_sub keep = 0.
Proof.
  unfold contract. destruct (reduce r chosen (len D) D (ids (len D))) as [s|] eqn:e; [|discriminate]. apply h_reduce in e; [|rewrite h_ids; lia]. intros [= <- <- <-].
  match goal with |- _ /\ h_sub ?k <= _ /\ _ => assert (hk : h_sub k <= n) end.
  { eapply Nat.le_trans; [apply h_subst|]. apply Nat.max_lub; [exact e|]. eapply Nat.le_trans; [apply (h_arguments 0), forall_map; intros; cbn; lia|lia]. }
  split; [|split; [exact hk|]].
  - apply h_context, forall_map. intros x. eapply Nat.le_trans; [apply h_subst|]. apply Nat.max_lub; [|exact hk]. destruct (h_entry D x). lia.
  - apply Nat.le_0_r, h_arguments, forall_map. intros; cbn; lia.
Qed.
End Steps.
Lemma h_ctx_lookup (G : Ctx K) x A : lookup G x = Some A -> h_ty A <= h_ctx G.
Proof. induction G as [|G IH B]; cbn; [discriminate|]. destruct (Nat.eqb x (len G)); [intros [= ->]; lia|]. intros e. specialize (IH e). lia. Qed.
Lemma h_arranged n G k l G' k' l' : h_ctx G <= n -> h_sub k <= n -> h_sub l = 0 -> arranged (G, k, l) = (G', k', l') -> h_ctx G' <= n /\ h_sub k' <= n /\ h_sub l' = 0.
Proof.
  intros a b c. unfold arranged. destruct (_ || _); [now intros [= <- <- <-]|]. intros [= <- <- <-].
  assert (z : forall l0 : Sub K, h_sub (reordering l l0) = 0) by (intros l0; apply Nat.le_0_r, h_arguments, forall_map; intros; cbn; lia).
  split; [|split].
  - apply h_context, forall_map. intros y. destruct (lookup G _) as [T|] eqn:e; [|cbn; lia]. apply h_ctx_lookup in e. eapply Nat.le_trans; [apply h_subst|]. rewrite z. lia.
  - eapply Nat.le_trans; [apply h_subst|]. rewrite z. lia.
  - apply Nat.le_0_r, h_arguments, forall_map. intros i. pose proof (h_lookup l i). lia.
Qed.

(* A coherence, and refl in it one dimension down *)
Hypothesis plain_low : bonus (cell plain_name) = 0.
Hypothesis light : forall c ix a b, weight (cell c) ix a b = 0.
Lemma h_coherence r D A s n : calm_ctx D -> (forall B u, calm B -> dim B < dims D -> h_ty B <= n -> h_tm u <= n -> h_tm (r B u) <= n) ->
  h_ctx D <= n -> h_ty A <= n -> cap + dims D <= n -> h_tm (coherence cell r D A s) <= Nat.max (S n) (h_sub s).
Proof.
  intros quiet good l1 l2 l3. unfold coherence. destruct (contract r all D) as [[[G k] l]|] eqn:c; [|cbn [option_map h_tm h_ctx h_ty]; lia]. apply (h_contract r all D n l1 l3 quiet good) in c as (a & b & d). cbn [option_map].
  destruct (arranged (G, k, l)) as [[G' k'] l'] eqn:e. apply (h_arranged n _ _ _ _ _ _ a b d) in e as (a' & b' & d').
  cbn [h_tm]. rewrite plain_low, light. unfold index. cbn [h_data size]. pose proof (proj1 h_subst A k'). lia.
Qed.
Lemma h_refl_at m : forall B u, calm B -> dim B < m -> h_tm (refl_at cell m B u) <= Nat.max (S (cap + dim B)) (Nat.max (h_ty B) (h_tm u)).
Proof.
  induction m as [|m IH]; intros B u qB l; [lia|]. cbn [refl_at]. destruct (h_shape B qB) as (p & g & b & q & d & qG & qP).
  eapply Nat.le_trans; [apply (h_coherence _ _ _ _ (cap + dim B)); [now apply calm_extend|..]|]; cbn [dims h_ctx h_ty h_tm h_sub]; try lia.
  intros B' u' q' l1 l2 l3. eapply Nat.le_trans; [apply IH; [exact q'|lia]|]. lia.
Qed.
Lemma refl_height B u : calm B -> h_tm (refl_ cell B u) <= Nat.max (S (cap + dim B)) (Nat.max (h_ty B) (h_tm u)).
Proof. intros q. unfold refl_. apply h_refl_at; [exact q|lia]. Qed.
Lemma h_contraction chosen D G k l n : calm_ctx D -> h_ctx D <= n -> cap + dims D <= n -> contraction cell chosen D = Some (G, k, l) -> h_ctx G <= n /\ h_sub k <= n /\ h_sub l = 0.
Proof. intros q a b. apply h_contract; auto. intros B u w x y z. eapply Nat.le_trans; [now apply refl_height|]. lia. Qed.
Lemma h_full D G k l n : calm_ctx D -> h_ctx D <= n -> cap + dims D <= n -> full_contraction cell D = Some (G, k, l) -> h_ctx G <= n /\ h_sub k <= n /\ h_sub l = 0.
Proof.
  intros q a b. unfold full_contraction. destruct (contraction cell all D) as [[[G0 k0] l0]|] eqn:c; [|discriminate]. apply (h_contraction _ _ _ _ _ n q a b) in c as (x & y & z).
  cbn [option_map]. destruct (arranged (G0, k0, l0)) as [[G1 k1] l1] eqn:e. intros [= <- <- <-]. exact (h_arranged n _ _ _ _ _ _ x y z e).
Qed.
Lemma h_arrow_of B a b c : calm B -> h_tm (arrow_of cell B a b c) <= Nat.max (S (S (cap + dim B))) (Nat.max (h_ty B) (Nat.max (h_tm a) (Nat.max (h_tm b) (h_tm c)))).
Proof.
  intros qB. unfold arrow_of, coh_. destruct (h_shape B qB) as (p & g & l & q & d & qG & qP).
  eapply Nat.le_trans; [apply (h_coherence _ _ _ _ (S (cap + dim B))); [repeat apply calm_extend; auto|..]|]; cbn [dims dim h_ctx h_ty h_tm h_sub]; try lia.
  intros B' u' q' l1 l2 l3. eapply Nat.le_trans; [now apply refl_height|]. lia.
Qed.

Ltac inside := first [exact (le_n _) | eapply Nat.le_trans; [|apply Nat.le_max_l]; inside | eapply Nat.le_trans; [|apply Nat.le_max_r]; inside].
(* The rows of the rule fall, for any condition on the pattern. (coh-β) names (coh′) at
   the same index, and (eqv) has cells up to two dimensions above its type. *)
Hypothesis via_low : bonus (cell (via_name true)) = S (bonus (cell (via_name false))).
Hypothesis con_low : bonus (cell (con_name true)) = S (bonus (cell (con_name false))).
Hypothesis eqv_low : 2 <= bonus (cell (eqv_name false)) /\ bonus (cell (eqv_name true)) = S (bonus (cell (eqv_name false))).
Context (same : K -> K -> bool) (extra : K -> bool) (accept : Ctx K -> Ty K -> bool) (same_sound : forall k l, same k l = true -> k = l).
Definition falls_at (k : K) (ix : Data K) (r : row K) : Prop := high_ctx K rank (arity r) < rank k ix /\ high_ty K rank (result r) < rank k ix /\
  Forall (fun h => high_premise K rank h < rank k ix) (premises r).
(* The premises of a typed row say that Δ, or the type of (eqv), is calm, if typed types are. *)
Context (T : table K) (typed_calm : forall G A, ok_ty K T G A -> calm A).
Lemma typed_calm_ctx G : ok_ctx K T G -> calm_ctx G.
Proof. induction 1 as [|G A g IH a]; [intros x A; discriminate|apply calm_extend; eauto]. Qed.
Theorem rule_falls c ix r : coh_rows_with cell same extra accept c ix = Some r -> ok_all K T (given r) -> falls_at (cell c) ix r.
Proof.
  destruct high_is as (h1 & h2 & h3 & h4 & _). unfold falls_at, high_premise. rewrite h3, h1.
  destruct c as [|co|co|co]; cbn [coh_rows_with].
  - destruct ix as [|D [|] [| |A [|G0 [|] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate.
    destruct (full_contraction cell D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (_ && _); [|discriminate]. intros [= <-] all. cbn [arity result premises] in *.
    assert (qD : calm_ctx D) by (inversion all as [|? ? here _]; inversion here; subst; now apply typed_calm_ctx).
    destruct (h_full D G k l (Nat.max (h_ctx D) (cap + dims D)) qD ltac:(lia) ltac:(lia) c) as (_ & b & _). unfold rank. rewrite !light. cbn [h_data size].
    split; [|split]; [lia..|]. repeat apply Forall_cons; [|apply Forall_nil]. rewrite h3, h4. lia.
  - destruct ix as [|D ls [| |A [|G0 [|] [|P [|] [| |B [| | |b [| | | |r0 [| | | |]]|]| |]| | |]| | |]| |]| | |]; try discriminate.
    destruct (contraction cell (marked ls) D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (_ && _); [|discriminate].
    match goal with |- context [rank _ ?ix] => set (M := Nat.max (h_data ix) (size ix)); assert (m : (h_ctx D <= M /\ cap + dims D <= M /\ h_ty A <= M /\ h_ctx G0 <= M) /\ h_ctx P <= M /\ h_ty B <= M /\ h_tm b <= M /\ h_sub r0 <= M) by (unfold M; cbn [h_data size]; repeat split; inside); assert (R : forall co, rank (cell (via_name co)) ix = bonus (cell (via_name co)) + S M) by (intros co'; unfold rank; rewrite light, Nat.max_0_r; reflexivity); set (whole := ix) in * end.
    clearbody M. destruct m as ((m1 & m2 & m3 & m4) & m5 & m6 & m7 & m8).
    intros found all. assert (qD : calm_ctx D) by (destruct co; injection found as <-; inversion all as [|? ? _ more]; inversion more as [|? ? here _]; inversion here; subst; now apply typed_calm_ctx).
    destruct (h_contraction _ D G k l M qD m1 m2 c) as (_ & bk & _). revert found. clear all.
    pose proof (proj1 h_subst A k) as s1. pose proof (proj1 (proj2 h_subst) b r0) as s2.
    assert (low1 : forall co, S M <= rank (cell (via_name co)) whole) by (intros co'; rewrite R; lia).
    assert (four : Forall (fun h => high_premise K rank h <= M) [is_ty D A; is_sub G0 k D; is_sub G0 r0 P; is_tm P b B])
      by (repeat apply Forall_cons; try apply Forall_nil; cbn [high_premise]; rewrite ?h1, ?h2, ?h3, ?h4; apply Nat.max_lub; assumption).
    assert (four' : forall co, Forall (fun h => high_premise K rank h < rank (cell (via_name co)) whole) [is_ty D A; is_sub G0 k D; is_sub G0 r0 P; is_tm P b B])
      by (intros co'; specialize (low1 co'); revert four; apply Forall_impl; intros h; lia).
    destruct co; intros [= <-]; cbn [arity result premises]; (split; [|split; [|exact (four' _)]]).
    + specialize (low1 true). lia.
    + change (h_ty (eqv (subst_ty A k) (former (cell (via_name false)) whole k) (subst_tm b r0))) with
        (Nat.max (h_ty (subst_ty A k)) (Nat.max (Nat.max (rank (cell (via_name false)) whole) (h_sub k)) (h_tm (subst_tm b r0)))).
      rewrite !R, via_low. clear R low1 four four'. lia.
    + specialize (low1 false). lia.
    + specialize (low1 false). lia.
  - destruct ix as [| |G [| | | |]| |]; try discriminate. destruct (_ && _); [|discriminate]. intros [= <-] all. cbn [arity result premises] in *.
    assert (qG : calm G) by (inversion all as [|? ? _ more]; inversion more as [|? ? here _]; inversion here; subst; eauto).
    destruct (h_shape G qG) as (p & g & b & _).
    assert (z : h_ctx (inverse_ctx G) <= Nat.max cap (h_ty G)) by (unfold inverse_ctx, data_ctx, then_, unit_, then_ctx; cbn [h_ctx h_ty h_tm h_sub]; repeat apply Nat.max_lub; try apply Nat.le_0_l; first [apply Nat.le_max_r | eapply Nat.le_trans; [first [exact g|exact p]|apply Nat.le_max_l] | eapply Nat.le_trans; [exact b|apply Nat.le_max_r]]).
    pose proof (h_arrow_of G (var (len (poles G))) (var (len (poles G) + 1)) (former (cell (eqv_name false)) (d_ty G d_nil) (ids (len (poles G) + 7))) qG) as s1.
    cbn [h_tm h_data size] in s1. rewrite h_ids, light in s1.
    split; [|split]; [| |repeat apply Forall_cons; [|apply Forall_nil]; rewrite h1, h3]; unfold rank; rewrite ?light; cbn [h_data size]; try lia. destruct co; cbn [h_ty h_tm]; rewrite ?light; lia.
  - destruct ix as [|D [|] [| |C [| | | |]| |]| | |]; try discriminate. destruct (contractible same D) as [[[P B] u]|] eqn:c; [|discriminate]. destruct (negb _); [|discriminate].
    apply (contractible_sound same same_sound) in c as [_ [d ->]]. intros found all. set (C0 := subst_ty C (start cell P B u)) in *. set (D := pair_ctx d P B u) in *.
    assert (qB : calm B).
    { assert (qD : calm_ctx D) by (destruct co; injection found as <-; inversion all as [|? ? _ more]; inversion more as [|? ? here _]; inversion here; subst; now apply typed_calm_ctx).
      refine (qD (len P) B _). unfold D, pair_ctx. cbn [lookup len]. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec (len P) (S (len P))); [lia|reflexivity]. }
    set (M := Nat.max (h_data (con_ix D C)) (size (con_ix D C))). assert (R : forall co, rank (cell (con_name co)) (con_ix D C) = S M + bonus (cell (con_name co))) by (intros; unfold rank, M; rewrite light; lia).
    assert (m : h_ctx P <= M /\ h_ty B <= M /\ h_tm u <= M /\ S (cap + dim B) <= M /\ h_ctx D <= M /\ h_ty C <= M).
    { unfold M, con_ix, D, pair_ctx, towards. destruct d; cbn [h_data size h_ctx h_ty h_tm dims dim]; lia. }
    clearbody M. destruct m as (m1 & m2 & m3 & m4 & m5 & m6). pose proof (refl_height B u qB) as r1.
    assert (hs : h_sub (start cell P B u) <= M) by (unfold start; cbn [h_sub]; rewrite h_ids; lia).
    assert (hC : h_ty C0 <= M) by (unfold C0; eapply Nat.le_trans; [apply h_subst|lia]).
    change (d_ctx D [] (d_ty C d_nil)) with (con_ix D C) in *. rewrite R.
    assert (two : Forall (fun h => high_premise K rank h <= M) [is_ty D C; is_sub P (start cell P B u) D])
      by (repeat apply Forall_cons; try apply Forall_nil; cbn [high_premise]; rewrite ?h1, ?h2, ?h3, ?h4; lia).
    destruct co; injection found as <-; cbn [arity result premises]; rewrite ?h1, ?h3; (split; [|split; [|revert two; apply Forall_impl; intros h; unfold high_premise; lia]]).
    + cbn [h_ctx]. lia.
    + change (h_ty (eqv C0 (former (cell (con_name false)) (con_ix D C) (sub_extend (start cell P B u) (var (len P)))) (var (len P)))) with
        (Nat.max (h_ty C0) (Nat.max (Nat.max (rank (cell (con_name false)) (con_ix D C)) (Nat.max (h_sub (start cell P B u)) 0)) 0)). rewrite (R false), con_low. lia.
    + cbn [h_ctx]. lia.
    + lia.
Qed.
End Rank.

(* The table with the rule alone: a term is typed exactly when one run of the checker,
   with fuel computed from the term, accepts it. *)
Section Table.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation T := (kernel_table eq_name eq_sound).
Definition rule_bonus (k : named N) : nat := match k with rule (via_name true) | rule (con_name true) => 1 | rule (eqv_name co) => if co then 3 else 2 | _ => 0 end.
Definition no_weight {K} (k : K) (ix : Data K) (a b : nat) : nat := 0.
Definition typed_dec : Ctx (named N) -> Tm (named N) -> Ty (named N) -> bool := decide (named N) T (rank rule_bonus 0 no_weight).
Theorem typing_decided G t A : typed_dec G t A = true <-> inhabited (ok_ctx (named N) T G * ok_tm (named N) T G t A).
Proof.
  apply decide_iff; [exact (same_named_refl eq_name eq_refl_)|]. intros [c|n] ix r; [|discriminate].
  apply (rule_falls rule rule_bonus 0 no_weight); [reflexivity|reflexivity|reflexivity|reflexivity|split; [apply le_n|reflexivity]|exact (same_name_sound _ T)|].
  intros G' A' d. apply low_calm. exact (typed_low T (fun _ => le_n 1) G' A' d).
Qed.
End Table.
(* Two runs, with the fuel that [typed_dec] computes: refl of a map is typed at f ≡ f and
   not at f → f. *)
Definition no_names (a b : Empty_set) : bool := true.
Lemma no_names_sound a b : no_names a b = true -> a = b. Proof. destruct a. Qed.
Definition map_ctx_ : Ctx (named Empty_set) := extend (extend (extend empty star) star) (arr star (var 0) (var 1)).
Example runs : let H := arr star (var 0) (var 1) in let d := typed_dec no_names no_names_sound map_ctx_ (refl_ rule H (var 2)) in
  (d (eqv H (var 2) (var 2)), d (arr H (var 2) (var 2))) = (true, false).
Proof. vm_compute. reflexivity. Qed.
