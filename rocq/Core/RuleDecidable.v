(* Typing with the coherence rule is decidable: the rank of Core/CheckerComplete.v exists.

   The rank of a head with its index is one more than the ranks of the heads inside the
   index and the dimensions of the context Δ of the index. The dimensions are there for
   one reason. Contracting c : u ≡_B y puts refl_u into the premises, and refl_u is a head
   that the index need not contain. Its own context is the sphere of B with a cell, so its
   rank is dim B + 1, which is the dimension of the entry c ([refl_height]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractSteps Core.ContractTable Core.CheckerComplete.
Import ListNotations.

Section Rank.
Context {K : Type} (cell : coh_name -> K) (bonus : K -> nat).
(* The highest dimension of an entry *)
Fixpoint dims (G : Ctx K) : nat := match G with empty => 0 | extend G A => Nat.max (dims G) (dim A) end.
Definition size (ix : Data K) : nat := match ix with d_ctx D _ _ => dims D | d_ty G _ => dim G | _ => 0 end.
Fixpoint h_ty (A : Ty K) : nat := match A with star => 0 | arrg B t u _ | eqv B t u => Nat.max (h_ty B) (Nat.max (h_tm t) (h_tm u)) end
with h_tm (t : Tm K) : nat := match t with
  | var _ => 0 | coh D A s => Nat.max (h_ctx D) (Nat.max (h_ty A) (h_sub s))
  | former k ix s => Nat.max (bonus k + S (Nat.max (h_data ix) (size ix))) (h_sub s) end
with h_ctx (G : Ctx K) : nat := match G with empty => 0 | extend G A => Nat.max (h_ctx G) (h_ty A) end
with h_sub (s : Sub K) : nat := match s with sub_empty => 0 | sub_extend s t => Nat.max (h_sub s) (h_tm t) end
with h_data (d : Data K) : nat := match d with
  | d_nil => 0 | d_ctx G _ d => Nat.max (h_ctx G) (h_data d) | d_ty A d => Nat.max (h_ty A) (h_data d)
  | d_tm t d => Nat.max (h_tm t) (h_data d) | d_sub s d => Nat.max (h_sub s) (h_data d) end.
Definition rank (k : K) (ix : Data K) : nat := bonus k + S (Nat.max (h_data ix) (size ix)).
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
Lemma h_shape B : h_ctx (poles B) = 0 /\ h_ty (generic B) = 0 /\ h_sub (boundary B) <= h_ty B /\ dims (poles B) <= dim B /\ dim (generic B) = dim B.
Proof.
  unfold poles, generic, boundary. induction B as [|B IH t u g|B IH t u]; cbn; [lia|..]; destruct (sphere B) as [[P G] s]; cbn in *; lia.
Qed.

(* Contraction *)
Section Steps.
Context (r : Ty K -> Tm K -> Tm K) (chosen : nat -> bool) (D : Ctx K) (n : nat).
Hypothesis low : h_ctx D <= n.
Hypothesis small : dims D <= n.
Hypothesis good : forall B u, dim B < dims D -> h_ty B <= n -> h_tm u <= n -> h_tm (r B u) <= n.
Lemma h_take s c s' : h_sub s <= n -> take r chosen D s c = Some s' -> h_sub s' <= n.
Proof.
  intros l. unfold take. destruct (h_entry D c) as [e1 e2]. pose proof (proj1 h_subst (entry D c) s) as e3. pose proof (dim_subst (entry D c) s) as e4.
  destruct (subst_ty (entry D c) s) as [| |B a b] eqn:shape; try discriminate. cbn in e3, e4.
  destruct (gone_end chosen a b) as [[y u]|] eqn:g; [|discriminate]. destruct (_ || _); [discriminate|]. intros [= <-].
  assert (hu : h_tm u <= n) by (unfold gone_end in g; destruct a, b; repeat match type of g with (if ?x then _ else _) = _ => destruct x end; try discriminate; injection g as _ <-; cbn in *; lia).
  eapply Nat.le_trans; [apply h_subst|]. apply Nat.max_lub; [exact l|]. unfold step, put. apply h_arguments, forall_map. intros i.
  destruct (Nat.eqb i c); [|destruct (Nat.eqb i y); [exact hu|cbn; lia]].
  apply good; [rewrite dim_subst; lia| |exact hu]. eapply Nat.le_trans; [apply h_subst|]. apply Nat.max_lub; [lia|].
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
Lemma h_coherence r D A s n : (forall B u, dim B < dims D -> h_ty B <= n -> h_tm u <= n -> h_tm (r B u) <= n) ->
  h_ctx D <= n -> h_ty A <= n -> dims D <= n -> h_tm (coherence cell r D A s) <= Nat.max (S n) (h_sub s).
Proof.
  intros good l1 l2 l3. unfold coherence. destruct (contract r all D) as [[[G k] l]|] eqn:c; [|cbn [option_map h_tm h_ctx h_ty]; lia]. apply (h_contract r all D n l1 l3 good) in c as (a & b & d). cbn [option_map].
  destruct (arranged (G, k, l)) as [[G' k'] l'] eqn:e. apply (h_arranged n _ _ _ _ _ _ a b d) in e as (a' & b' & d').
  cbn [h_tm]. rewrite plain_low. unfold index. cbn [h_data size]. pose proof (proj1 h_subst A k'). lia.
Qed.
Lemma h_refl_at m : forall B u, dim B < m -> h_tm (refl_at cell m B u) <= Nat.max (S (dim B)) (Nat.max (h_ty B) (h_tm u)).
Proof.
  induction m as [|m IH]; intros B u l; [lia|]. cbn [refl_at]. destruct (h_shape B) as (p & g & b & q & d).
  eapply Nat.le_trans; [apply (h_coherence _ _ _ _ (dim B))|]; cbn [dims h_ctx h_ty h_tm h_sub]; try lia.
  intros B' u' l1 l2 l3. eapply Nat.le_trans; [apply IH; lia|]. lia.
Qed.
Lemma refl_height B u : h_tm (refl_ cell B u) <= Nat.max (S (dim B)) (Nat.max (h_ty B) (h_tm u)).
Proof. unfold refl_. apply h_refl_at. lia. Qed.
Lemma h_contraction chosen D G k l n : h_ctx D <= n -> dims D <= n -> contraction cell chosen D = Some (G, k, l) -> h_ctx G <= n /\ h_sub k <= n /\ h_sub l = 0.
Proof. intros a b. apply h_contract; auto. intros B u x y z. eapply Nat.le_trans; [apply refl_height|]. lia. Qed.
Lemma h_full D G k l n : h_ctx D <= n -> dims D <= n -> full_contraction cell D = Some (G, k, l) -> h_ctx G <= n /\ h_sub k <= n /\ h_sub l = 0.
Proof.
  intros a b. unfold full_contraction. destruct (contraction cell all D) as [[[G0 k0] l0]|] eqn:c; [|discriminate]. apply (h_contraction _ _ _ _ _ n a b) in c as (x & y & z).
  cbn [option_map]. destruct (arranged (G0, k0, l0)) as [[G1 k1] l1] eqn:e. intros [= <- <- <-]. exact (h_arranged n _ _ _ _ _ _ x y z e).
Qed.
Lemma h_arrow_of B a b c : h_tm (arrow_of cell B a b c) <= Nat.max (S (S (dim B))) (Nat.max (h_ty B) (Nat.max (h_tm a) (Nat.max (h_tm b) (h_tm c)))).
Proof.
  unfold arrow_of, coh_. destruct (h_shape B) as (p & g & l & q & d).
  eapply Nat.le_trans; [apply (h_coherence _ _ _ _ (S (dim B)))|]; cbn [dims dim h_ctx h_ty h_tm h_sub]; try lia.
  intros B' u' l1 l2 l3. eapply Nat.le_trans; [apply refl_height|]. lia.
Qed.

Ltac inside := first [exact (le_n _) | eapply Nat.le_trans; [|apply Nat.le_max_l]; inside | eapply Nat.le_trans; [|apply Nat.le_max_r]; inside].
(* The rows of the rule fall, for any condition on the pattern. (coh-β) names (coh′) at
   the same index, and (eqv) has cells up to two dimensions above its type. *)
Hypothesis via_low : bonus (cell (via_name true)) = S (bonus (cell (via_name false))).
Hypothesis eqv_low : 2 <= bonus (cell (eqv_name false)) /\ bonus (cell (eqv_name true)) = S (bonus (cell (eqv_name false))).
Context (same : K -> K -> bool) (extra : K -> bool) (accept : Ctx K -> Ty K -> bool).
Definition falls_at (k : K) (ix : Data K) (r : row K) : Prop := high_ctx K rank (arity r) < rank k ix /\ high_ty K rank (result r) < rank k ix /\
  Forall (fun h => high_premise K rank h < rank k ix) (premises r).
Theorem rule_falls c ix r : coh_rows_with cell same extra accept c ix = Some r -> falls_at (cell c) ix r.
Proof.
  destruct high_is as (h1 & h2 & h3 & h4 & _). unfold falls_at, high_premise. rewrite h3, h1.
  destruct c as [|co|co]; cbn [coh_rows_with].
  - destruct ix as [|D [|] [| |A [|G0 [|] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate.
    destruct (full_contraction cell D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (_ && _); [|discriminate]. intros [= <-]. cbn [arity result premises].
    destruct (h_full D G k l (Nat.max (h_ctx D) (dims D)) ltac:(lia) ltac:(lia) c) as (_ & b & _). unfold rank. cbn [h_data size].
    split; [|split]; [lia..|]. repeat apply Forall_cons; [|apply Forall_nil]. rewrite h3, h4. lia.
  - destruct ix as [|D ls [| |A [|G0 [|] [|P [|] [| |B [| | |b [| | | |r0 [| | | |]]|]| |]| | |]| | |]| |]| | |]; try discriminate.
    destruct (contraction cell (marked ls) D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (_ && _); [|discriminate].
    match goal with |- context [rank _ ?ix] => set (M := Nat.max (h_data ix) (size ix)); assert (m : (h_ctx D <= M /\ dims D <= M /\ h_ty A <= M /\ h_ctx G0 <= M) /\ h_ctx P <= M /\ h_ty B <= M /\ h_tm b <= M /\ h_sub r0 <= M) by (unfold M; cbn [h_data size]; repeat split; inside); assert (R : forall co, rank (cell (via_name co)) ix = bonus (cell (via_name co)) + S M) by reflexivity; set (whole := ix) in * end.
    clearbody M. destruct m as ((m1 & m2 & m3 & m4) & m5 & m6 & m7 & m8).
    destruct (h_contraction _ D G k l M m1 m2 c) as (_ & bk & _).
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
  - destruct ix as [| |G [| | | |]| |]; try discriminate. destruct (_ && _); [|discriminate]. intros [= <-]. destruct (h_shape G) as (p & g & b & _). cbn [arity result premises].
    assert (z : h_ctx (inverse_ctx G) <= h_ty G) by (unfold inverse_ctx, data_ctx, then_, unit_, then_ctx; cbn [h_ctx h_ty h_tm h_sub]; repeat apply Nat.max_lub; rewrite ?p, ?g; try apply Nat.le_0_l; first [exact (le_n _) | exact b]).
    pose proof (h_arrow_of G (var (len (poles G))) (var (len (poles G) + 1)) (former (cell (eqv_name false)) (d_ty G d_nil) (ids (len (poles G) + 7)))) as s1.
    cbn [h_tm h_data size] in s1. rewrite h_ids in s1.
    split; [|split]; [| |repeat apply Forall_cons; [|apply Forall_nil]; rewrite h1, h3]; unfold rank; cbn [h_data size]; try lia. destruct co; cbn [h_ty h_tm]; lia.
Qed.
End Rank.

(* The table with the rule alone: a term is typed exactly when one run of the checker,
   with fuel computed from the term, accepts it. *)
Section Table.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Notation T := (kernel_table eq_name eq_sound).
Definition rule_bonus (k : named N) : nat := match k with rule (via_name true) => 1 | rule (eqv_name co) => if co then 3 else 2 | _ => 0 end.
Definition typed_dec : Ctx (named N) -> Tm (named N) -> Ty (named N) -> bool := decide (named N) T (rank rule_bonus).
Theorem typing_decided G t A : typed_dec G t A = true <-> inhabited (ok_ctx (named N) T G * ok_tm (named N) T G t A).
Proof.
  apply decide_iff; [exact (same_named_refl eq_name eq_refl_)|]. intros [c|n] ix r; [|discriminate].
  apply (rule_falls rule rule_bonus); [reflexivity|reflexivity|split; [apply le_n|reflexivity]].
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
