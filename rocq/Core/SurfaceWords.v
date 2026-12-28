(* The values of words, and that equal words have one value
   (notes/drafts/surface-normal-form-converse.md §4, Lemmas 4 and 5).

   The value of a cell is the value of its term at its home, whatever type is written
   beside the term. A composite, an identity or a |·| that is at home has the composite, the
   identity or the value of its factors, which are at home too ([join_has], [unit_has],
   [bar_has]). A word is a variable or a term of the coherence rule, and so are its factors
   ([wordy]), so each has one home. Hence the laws of [word_eq] keep the value
   ([law_value], [word_eq_value]).

   This holds in every gap. The generic type of a cell in a middle gap keeps the list
   former, so its poles are not those of a disk, but their dimensions never descend
   ([sphere_rises]), so the value of refl and of |·| over them reads only the top
   argument ([refl_has], [bar_has]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Dag Core.Contract Core.ContractDeep Core.ContractOrder Core.PairContexts Core.Words Core.SortedWords Core.SortedComposites Core.SortedTyped.
From CaTTExp Require Surface.Words.
From CaTTExp Require Import Surface.Values Core.SurfaceValue Core.SurfaceSound Core.SurfaceComposites.
Import ListNotations.
Local Abbreviation sphere := (@Values.sphere atom).
Local Abbreviation vcell := (@Values.cell atom).
Local Abbreviation vdim := (@Values.cdim atom).
Local Abbreviation id := (fun i : nat => i).
Local Abbreviation goods := (Forall good).

Lemma fit_pair p v : fit p (p, v) = v. Proof. exact (fit_same (p, v)). Qed.

Lemma leaf_differ i j a b : i <> j -> same_value (leaf (generic i a)) (leaf (generic j b)) = false.
Proof. intros ne. unfold same_value. destruct eq_value as [h|]; [exfalso|reflexivity]. apply leaf_inj in h. congruence. Qed.

(* ** The difference between → and ≡ does not matter for values *)
Section Flat.
Context {K : Type} (rule_name : K -> option bool).
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation fits := (fits rule_name). Local Abbreviation ty_home := (ty_home rule_name).
Fixpoint flat_ty (A : Ty K) : Ty K := match A with star => star | arrg B t u _ | eqv B t u => arr (flat_ty B) t u end.
Fixpoint flat_ctx (D : Ctx K) : Ctx K := match D with empty => empty | extend D A => extend (flat_ctx D) (flat_ty A) end.
Lemma flat_value A r : ty_value (flat_ty A) r = ty_value A r.
Proof. induction A as [|B IH t u|B IH t u]; [reflexivity|..]; cbn [flat_ty]; rewrite ?value_arr, ?value_eqv; now rewrite IH. Qed.
Lemma flat_fits D r : fits (flat_ctx D) r <-> fits D r.
Proof. revert r. induction D as [|D IH A]; intros [|c r]; cbn; try easy. rewrite IH. now rewrite flat_value. Qed.
Lemma flat_dims D : dims (flat_ctx D) = dims D.
Proof. assert (d : forall A, dim (flat_ty A) = dim A) by (induction A; cbn; auto). induction D as [|D IH A]; cbn; [reflexivity|]. now rewrite IH, d. Qed.
Lemma flat_globe m name n : flat_ty (lift_ty (W.globe name n)) = flat_ty (globe (K := K) m name n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [globe W.globe lift_ty lift_tm flat_ty]. unfold cell_ty. destruct (m <=? S n); cbn [flat_ty]; now rewrite IH. Qed.
Lemma flat_disk m n : flat_ctx (lift_ctx (W.disk n)) = flat_ctx (disk (K := K) m n).
Proof. induction n as [|n IH]; [reflexivity|]. cbn [disk W.disk lift_ctx flat_ctx]. now rewrite IH, !(flat_globe m). Qed.
(* A context of the shape of a disk *)
Definition is_disk D n : Prop := flat_ctx D = flat_ctx (disk 1 n).
Lemma is_disk_fits D n r : is_disk D n -> fits D r -> exists x, hd_error r = Some x /\ vdim x = n /\ named r id x /\ good x.
Proof.
  intros e f. pose proof (fits_good rule_name _ _ f) as g. apply (proj2 (flat_fits _ _)) in f. rewrite e in f. apply (proj1 (flat_fits _ _)) in f. destruct (disk_fits rule_name 1 n r f) as (x & h & d & nx). exists x. repeat split; try apply nx; auto.
  all: rewrite Forall_forall in g; destruct r as [|c r]; [discriminate|]; injection h as ->; apply (g x); now left.
Qed.
Lemma is_disk_tree D n : is_disk D n -> tree_of (dims D) = Leaf (2 * n).
Proof. intros e. rewrite <- flat_dims, e, flat_dims. apply tree_disk. Qed.
Lemma is_disk_shape D n : is_disk D n -> shape (dims D) = None.
Proof. intros e. rewrite <- flat_dims, e, flat_dims. apply shape_disk. Qed.
End Flat.

(* ** Dimensions that never descend: a disk, and the sphere of a cell in any gap *)
Fixpoint rises (a : nat) (l : list nat) : bool := match l with [] => true | k :: l => (a <=? k) && rises k l end.
Lemma rises_descent i a l : rises a l = true -> descent i a l = None.
Proof.
  revert i a. induction l as [|k l IH]; intros i a; cbn [descent descents rises]; [reflexivity|]. intros h. apply andb_true_iff in h as [le h]. apply Nat.leb_le in le.
  destruct (Nat.ltb_spec k a); [lia|]. now apply IH.
Qed.
Lemma rises_descents i a l : rises a l = true -> descents i a l = [].
Proof.
  revert i a. induction l as [|k l IH]; intros i a; cbn [descent descents rises]; [reflexivity|]. intros h. apply andb_true_iff in h as [le h]. apply Nat.leb_le in le.
  destruct (Nat.ltb_spec k a); [lia|]. now apply IH.
Qed.
Lemma rises_snoc a l x : rises a l = true -> a <= x -> forallb (fun k => k <=? x) l = true -> rises a (l ++ [x]) = true.
Proof.
  revert a. induction l as [|k l IH]; intros a; cbn; intros h ax all.
  - rewrite andb_true_r. now apply Nat.leb_le.
  - apply andb_true_iff in h as [le h]. apply andb_true_iff in all as [kx all]. rewrite le. apply IH; auto. now apply Nat.leb_le.
Qed.
Lemma rising_shape l : rises 0 l = true -> shape l = None /\ tree_of l = Leaf (length l - 1).
Proof.
  destruct l as [|a l]; [now split|]. cbn [rises]. intros h. apply andb_true_iff in h as [_ h]. unfold shape, tree_of.
  rewrite (rises_descent 0 a l h), (rises_descents 0 a l h). cbn. split; [reflexivity|]. f_equal. lia.
Qed.

Lemma forallb_le d d' l : d <= d' -> forallb (fun k => k <=? d) l = true -> forallb (fun k => k <=? d') l = true.
Proof. intros le. rewrite !forallb_forall. intros h k hk. specialize (h k hk). apply Nat.leb_le in h. apply Nat.leb_le. lia. Qed.

Section Spheres.
Context {K : Type}.
Lemma dims_stars n (G : Ctx K) : dims (fold_left extend (repeat star n) G) = dims G ++ repeat 0 n.
Proof.
  revert G. induction n as [|n IH]; intros G; cbn [repeat fold_left]; [now rewrite app_nil_r|]. rewrite IH. cbn [dims]. now rewrite <- app_assoc.
Qed.
Lemma ty_in_mono :
  (forall (A : Ty K) n n', n <= n' -> ty_in n A = true -> ty_in n' A = true) /\
  (forall (t : Tm K) n n', n <= n' -> tm_in n t = true -> tm_in n' t = true) /\
  (forall (s : Sub K) n n', n <= n' -> sub_in n s = true -> sub_in n' s = true).
Proof.
  apply syntax_ind; intros; cbn [ty_in tm_in sub_in] in *; rewrite ?andb_true_iff in *; try easy.
  - destruct H3 as [a [b c]]. split; [eauto|split; eauto].
  - destruct H3 as [a [b c]]. split; [eauto|split; eauto].
  - apply Nat.ltb_lt in H0. apply Nat.ltb_lt. lia.
  - eauto.
  - eauto.
  - destruct H2 as [a b]. split; eauto.
Qed.
(* The sphere of a type, read in a middle gap or not: its dimensions never descend, and the
   generic type has the dimension of the type and only the variables of the poles *)
Lemma sphere_rises mid (A : Ty K) : let '(P, G, s) := sphere_at mid A in
  dim G = dim A /\ ty_in (len P) G = true /\ rises 0 (dims P) = true /\ forallb (fun k => k <=? dim A) (dims P) = true.
Proof.
  revert mid. induction A as [|B IH t u g|B IH t u]; intros mid; [cbn; auto|..].
  - assert (step : forall mid', (let '(P, G, s) := sphere_at mid' B in
        dim G = dim B /\ ty_in (len P) G = true /\ rises 0 (dims P) = true /\ forallb (fun k => k <=? dim B) (dims P) = true) ->
      let '(P, G, s) := (let '(P, G, s) := sphere_at mid' B in (extend (extend P G) G, arrg G (var (len P)) (var (S (len P))) g, sub_extend (sub_extend s t) u)) in
      dim G = dim (arrg B t u g) /\ ty_in (len P) G = true /\ rises 0 (dims P) = true /\ forallb (fun k => k <=? dim (arrg B t u g)) (dims P) = true).
    { intros mid' h. destruct (sphere_at mid' B) as [[P G] s]. destruct h as (d & i & r & b). cbn [dim len dims ty_in tm_in]. rewrite d. split; [reflexivity|]. split.
      - rewrite (proj1 ty_in_mono G (len P) (S (S (len P))) ltac:(lia) i). cbn [andb]. rewrite !(proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
      - assert (b' : forallb (fun k => k <=? dim B) (dims P ++ [dim B]) = true) by (rewrite forallb_app, b; cbn; now rewrite Nat.leb_refl).
        split; [apply rises_snoc; [apply rises_snoc; auto; lia|lia|exact b']|].
        apply (forallb_le (dim B)); [lia|]. rewrite !forallb_app, b. cbn. now rewrite Nat.leb_refl. }
    cbn [sphere_at]. destruct mid; [destruct B as [|B' t' u' g'|B' t' u']; [destruct t as [i|D A0 s0|k ix l]|..]|]; try apply step; try apply IH.
    cbn [dim len ty_in tm_in sub_in]. split; [reflexivity|]. rewrite len_fold_stars, ids_in by lia. split; [now rewrite (proj2 (Nat.ltb_lt _ _)) by lia|].
    rewrite dims_stars. cbn [dims app]. split; [induction (S (sub_len l)) as [|n IHn]; cbn; auto|]. induction (S (sub_len l)) as [|n IHn]; cbn; auto.
  - cbn [sphere_at]. specialize (IH mid). destruct (sphere_at mid B) as [[P G] s]. destruct IH as (d & i & r & b). cbn [dim len dims ty_in tm_in]. rewrite d. split; [reflexivity|]. split.
    + rewrite (proj1 ty_in_mono G (len P) (S (S (len P))) ltac:(lia) i). cbn [andb]. rewrite !(proj2 (Nat.ltb_lt _ _)) by lia. reflexivity.
    + assert (b' : forallb (fun k => k <=? dim B) (dims P ++ [dim B]) = true) by (rewrite forallb_app, b; cbn; now rewrite Nat.leb_refl).
      split; [apply rises_snoc; [apply rises_snoc; auto; lia|lia|exact b']|].
      apply (forallb_le (dim B)); [lia|]. rewrite !forallb_app, b. cbn. now rewrite Nat.leb_refl.
Qed.
End Spheres.


(* ** Terms whose top arguments are again variables or terms of the coherence rule *)
Section Words.
Context {K : Type} (rule : coh_name -> K) (rule_name : K -> option bool).
Hypothesis plain_is : rule_name (rule plain_name) = Some true.
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation generic_env := (generic_env rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation sub_home := (sub_home rule_name).
Local Abbreviation args_home := (args_home rule_name). Local Abbreviation ctx_home := (ctx_home rule_name). Local Abbreviation head := (head rule_name).
Local Abbreviation cell := (@Words.cell K). Local Abbreviation cdim := (@Words.cdim K).
Definition two (l : list nat) (ps : list Prop) : Prop := hd False ps /\ match shape l with Some (i, _) => nth i (rev ps) False | None => True end.
Fixpoint wordy (t : Tm K) : Prop := match t with
  | var _ => True | coh D _ s => two (dims D) (sub_wordy s)
  | former k ix s => match rule_name k, ix with Some _, d_ctx D _ (d_ty _ _) => two (dims D) (sub_wordy s) | _, _ => False end end
with sub_wordy (s : Sub K) : list Prop := match s with sub_empty => [] | sub_extend s t => wordy t :: sub_wordy s end.
Lemma wordy_head t b D A s : head t = Some (b, D, A, s) -> wordy t = two (dims D) (sub_wordy s).
Proof.
  destruct t as [i|D' A' s'|k ix s']; cbn; [discriminate|now intros [= <- <- <- <-]|]. destruct (rule_name k) as [b'|]; [|discriminate]. destruct ix as [|D0 ms d|A0 d|v d|v d]; try discriminate; destruct d as [|D' ms' d|A0 d|v d|v d]; try discriminate.
  now intros [= <- <- <- <-].
Qed.
Lemma wordy_one t r p q : wordy t -> tm_home t r p -> tm_home t r q -> p = q.
Proof.
  destruct (head t) as [[[[b D] A] s]|] eqn:h; [intros _; now apply (one_home rule_name t b D A s)|]. destruct t as [i|D A s|k ix s]; [intros _; apply (one_home_var rule_name)|discriminate|].
  intros w. exfalso. cbn in h, w. destruct (rule_name k) as [b'|]; [|exact w]. destruct ix as [|D0 ms d|A0 d|v d|v d]; try exact w; destruct d as [|D' ms' d|A0 d|v d|v d]; try exact w. discriminate.
Qed.
Lemma sub_wordy_len s : length (sub_wordy s) = sub_len s. Proof. induction s; cbn; auto. Qed.
Lemma sub_wordy_at s i : i < sub_len s -> nth i (rev (sub_wordy s)) False = wordy (sub_lookup s i).
Proof.
  induction s as [|s IH t]; cbn; [lia|]. intros lt. destruct (Nat.eqb_spec i (sub_len s)) as [->|ne].
  - now rewrite app_nth2, length_rev, sub_wordy_len, Nat.sub_diag by (rewrite length_rev, sub_wordy_len; lia).
  - rewrite app_nth1 by (rewrite length_rev, sub_wordy_len; lia). apply IH. lia.
Qed.

(* ** The value of a cell in an environment *)
Definition has (r : env) (c : cell) (x : vcell) : Prop := tm_home (snd c) r (fst x) /\ snd x = tm_value (snd c) r (fst x) /\ vdim x = cdim c /\ good x.
Lemma has_one r c x y : wordy (snd c) -> has r c x -> has r c y -> x = y.
Proof. intros w (h & v & _) (h' & v' & _). pose proof (wordy_one _ _ _ _ w h h') as e. destruct x, y. cbn in *. subst. reflexivity. Qed.
(* The cell is at home at the value of the type that is written *)
Definition full (r : env) (c : cell) : Prop := ty_home (fst c) r /\ tm_home (snd c) r (ty_value (fst c) r).
Definition value_of (r : env) (c : cell) : vcell := (ty_value (fst c) r, tm_value (snd c) r (ty_value (fst c) r)).
Lemma value_dim A r : length (ty_value A r) = dim A.
Proof. induction A as [|B IH t u|B IH t u]; [reflexivity|..]; rewrite ?value_arr, ?value_eqv, length_app; cbn; rewrite IH; lia. Qed.
Lemma full_has r c : goods r -> full r c -> has r c (value_of r c).
Proof. intros g [a b]. split; [exact b|]. split; [reflexivity|]. split; [apply value_dim|]. apply (good_tm rule_name); [exact g|]. now apply good_ty. Qed.
(* An argument, read off the environment of the arguments *)
Lemma argument_has D s r i (x : vcell) (c : cell) : goods r -> args_home D (sub_value s r) (sub_home s r) -> entry (bind D (sub_value s r)) i = Some x -> sub_lookup s i = snd c -> vdim x = cdim c -> has r c x.
Proof.
  intros g a e same d. pose proof (args_len _ _ _ _ a) as [size _]. rewrite sub_value_len in size. destruct (entry_value rule_name r D s i x size e) as [v h]. rewrite same in v, h.
  split; [now apply h|]. split; [now symmetry|]. split; [exact d|]. pose proof (fits_good rule_name _ _ (args_fits rule_name D s r g a)) as gs. rewrite Forall_forall in gs. now apply gs, (entry_in _ i).
Qed.

(* ** The terms of the coherence rule *)
Lemma coherence_head f D A s r p : tm_home (coherence rule f D A s) r p -> head (coherence rule f D A s) = Some (true, D, A, s).
Proof. unfold coherence. destruct (option_map _ _) as [[[G0 k] l]|]; [intros _; cbn; now rewrite plain_is|]. now intros (_ & _ & [] & _). Qed.
Lemma coherence_wordy f D A s n : is_disk D n -> wordy (coherence rule f D A s) = two (dims D) (sub_wordy s) \/ wordy (coherence rule f D A s) = two [] (sub_wordy s).
Proof. intros _. unfold coherence. destruct (option_map _ _) as [[[G0 k] l]|]; cbn; [rewrite plain_is; now left|now right]. Qed.
Lemma coherence_last f D A s t n : is_disk D n -> wordy (coherence rule f D A (sub_extend s t)) <-> wordy t.
Proof.
  intros h. pose proof (is_disk_shape D n h) as sh. destruct (coherence_wordy f D A (sub_extend s t) n h) as [-> | ->]; unfold two; [rewrite sh|cbn [shape]]; cbn [sub_wordy hd]; tauto.
Qed.

(* ** Identities *)
Lemma identity_has t D G n A s (c : cell) r z : is_disk D n -> flat_ty G = flat_ty (globe 1 id n) -> A = arr G (var (2 * n)) (var (2 * n)) \/ A = eqv G (var (2 * n)) (var (2 * n)) ->
  head t = Some (true, D, A, sub_extend s (snd c)) -> n = cdim c -> goods r -> tm_home t r (fst z) -> snd z = tm_value t r (fst z) -> exists x, has r c x /\ z = unit x.
Proof.
  intros isD eG eA h nc g home val. apply (home_head rule_name _ _ _ _ _ _ _ h) in home. rewrite (value_head rule_name _ _ _ _ _ _ _ h) in val. destruct home as (_ & _ & _ & a & e).
  pose proof (args_fits rule_name _ _ r g a) as f. destruct (is_disk_fits rule_name D n _ isD f) as (x & hx & dx & nx & gx).
  set (E := bind D (sub_value (sub_extend s (snd c)) r)) in *.
  assert (vA : forall q y, named q id y -> vdim y = n -> ty_value A q = fst y ++ [(snd y, snd y)]).
  { intros q y ny dy. assert (vG : ty_value G q = fst y) by (rewrite <- flat_value, eG, flat_value; destruct (globe_value rule_name 1 id q y n ny ltac:(lia)) as [-> _]; rewrite <- dy; apply firstn_cdim).
    pose proof (proj2 ny) as top. cbn beta in top. rewrite dy in top. destruct eA as [-> | ->]; rewrite ?value_arr, ?value_eqv, vG; now destruct (var_value rule_name _ _ _ (fst y) top eq_refl) as [-> _]. }
  exists x. split.
  - apply (argument_has D (sub_extend s (snd c)) r (2 * n)); auto; [rewrite <- dx; apply nx| |congruence].
    pose proof (args_len _ _ _ _ a) as [size _]. rewrite sub_value_len in size. cbn [sub_len sub_lookup] in *. assert (l : len D = 2 * n + 1).
    { rewrite <- (len_disk (K := K) 1 n). assert (fl : forall D : Ctx K, len (flat_ctx D) = len D) by (induction D0 as [|D0 IH B]; cbn; auto). now rewrite <- (fl D), isD, fl. }
    now rewrite (proj2 (Nat.eqb_eq _ _)) by lia.
  - rewrite (vA E x nx dx) in e. destruct z as [p v]. cbn [fst snd] in *. subst p v. unfold unit. f_equal. unfold head_value. rewrite (vA E x nx dx), fit_pair. unfold coherence_value.
    destruct (is_disk_fits rule_name D n _ isD (generic_fits rule_name D)) as (y & _ & dy & ny & _). rewrite (vA _ y ny dy), agree_snoc, (proj2 (same_value_iff _ _) eq_refl).
    unfold fill. now rewrite ends_snoc, (proj2 (same_value_iff _ _) eq_refl).
Qed.
Lemma one_sub (c : cell) : of_list (tower c) sub_empty = sub_extend (of_list (boundary (fst c)) sub_empty) (snd c).
Proof. unfold tower. now rewrite of_list_app. Qed.
(* ** Identities. In any gap: the poles of a cell in a middle gap are not those of a disk,
   but the value of refl reads only the top argument (refl_has). *)
Lemma sphere_of (B : Ty K) : dim (Cells.generic B) = dim B /\ ty_in (len (poles B)) (Cells.generic B) = true /\ rises 0 (dims (poles B)) = true /\ forallb (fun k => k <=? dim B) (dims (poles B)) = true.
Proof. unfold poles, Cells.generic. pose proof (sphere_rises false B) as h. destruct (sphere_at false B) as [[P G] s]. exact h. Qed.
Lemma coherence_rises f D A s t : shape (dims D) = None -> wordy (coherence rule f D A (sub_extend s t)) <-> wordy t.
Proof. intros sh. unfold coherence. destruct (option_map _ _) as [[[G0 k] l]|]; cbn; [rewrite plain_is|]; unfold two; [rewrite sh|cbn [shape]]; cbn [sub_wordy hd]; tauto. Qed.
Lemma refl_wordy (c : cell) : wordy (snd (refl_cell rule c)) <-> wordy (snd c).
Proof.
  unfold refl_cell, refl_. cbn [snd refl_at]. apply coherence_rises. destruct (sphere_of (fst c)) as (dG & _ & r & b). cbn [dims]. apply rising_shape. apply rises_snoc; [exact r|lia|now rewrite dG].
Qed.
Lemma refl_has (c : cell) r z : goods r -> tm_home (snd (refl_cell rule c)) r (fst z) -> snd z = tm_value (snd (refl_cell rule c)) r (fst z) -> exists x, has r c x /\ z = unit x.
Proof.
  intros g home val. unfold refl_cell, refl_ in home, val. cbn [snd refl_at] in home, val.
  destruct (sphere_of (fst c)) as (dG & iG & _ & _). set (P := poles (fst c)) in *. set (G := Cells.generic (fst c)) in *.
  pose proof (coherence_head _ _ _ _ _ _ home) as h.
  apply (home_head rule_name _ _ _ _ _ _ _ h) in home. rewrite (value_head rule_name _ _ _ _ _ _ _ h) in val. clear h.
  destruct home as (_ & _ & _ & a & e). pose proof (args_fits rule_name _ _ r g a) as f.
  set (E := bind P (sub_value (Cells.boundary (fst c)) r)) in *. set (x := (ty_value G E, tm_value (snd c) r (ty_value G E))) in *.
  assert (bE : bind (extend P G) (sub_value (sub_extend (Cells.boundary (fst c)) (snd c)) r) = x :: E) by reflexivity.
  rewrite bE in f, e, val. destruct a as [_ hc].
  destruct f as (fE & _ & gx). pose proof (fits_len rule_name _ _ fE) as lenE.
  assert (weak : ty_value G (x :: E) = ty_value G E) by (apply (proj1 (value_weaken rule_name x E)); now rewrite lenE).
  assert (vA : ty_value (eqv G (var (len P)) (var (len P))) (x :: E) = fst x ++ [(snd x, snd x)]).
  { rewrite value_eqv, weak. destruct (var_value rule_name (len P) (x :: E) x (ty_value G E)) as [-> _]; [cbn [entry]; now rewrite lenE, Nat.eqb_refl|reflexivity|reflexivity]. }
  exists x. split.
  - split; [exact hc|]. split; [reflexivity|]. split; [|exact gx]. unfold Values.cdim, Words.cdim, x. cbn [fst]. now rewrite value_dim, dG.
  - destruct z as [p v]. cbn [fst snd] in *. rewrite vA in e. subst p. rewrite val. unfold head_value. rewrite vA, fit_pair. unfold coherence_value.
    rewrite value_eqv, agree_snoc, (proj2 (same_value_iff _ _) eq_refl). unfold fill. now rewrite ends_snoc, (proj2 (same_value_iff _ _) eq_refl).
Qed.
Lemma unit_home u (c : cell) r z : goods r -> tm_home (snd (unit_ rule u c)) r (fst z) -> snd z = tm_value (snd (unit_ rule u c)) r (fst z) -> exists x, has r c x /\ z = unit x.
Proof.
  intros g home val. destruct u; cbn [unit_] in *; [|exact (refl_has c r z g home val)].
  unfold one in home, val. cbv zeta in home, val. cbn [snd] in home, val. rewrite one_sub in home, val.
    apply (identity_has (coh (lift_ctx (W.disk (cdim c))) (lift_ty (W.unit_type (cdim c))) (sub_extend (of_list (boundary (fst c)) sub_empty) (snd c))) (lift_ctx (W.disk (cdim c))) (lift_ty (W.globe id (cdim c))) (cdim c) (lift_ty (W.unit_type (cdim c))) (of_list (boundary (fst c)) sub_empty)); auto.
  + apply flat_disk.
  + apply flat_globe.
Qed.
Lemma unit_has u (c : cell) r z : goods r -> has r (unit_ rule u c) z -> exists x, has r c x /\ z = unit x.
Proof. intros g (home & val & _). now apply (unit_home u c r z g). Qed.
Lemma unit_wordy u (c : cell) : wordy (snd (unit_ rule u c)) <-> wordy (snd c).
Proof.
  destruct u; cbn [unit_]; [|apply refl_wordy].
  unfold one. cbv zeta. cbn [snd wordy]. rewrite one_sub. unfold two. rewrite (is_disk_shape _ (cdim c)) by apply flat_disk. cbn. tauto.
Qed.
(* ** |·|, in any gap *)
Lemma dims_len (D : Ctx K) : length (dims D) = len D.
Proof. induction D as [|D IH A]; cbn [dims len]; [reflexivity|]. rewrite length_app, IH. cbn. lia. Qed.
Lemma bar_rises (B : Ty K) : rises 0 (dims (extend (extend (extend (poles B) (Cells.generic B)) (Cells.generic B)) (eqv (Cells.generic B) (var (len (poles B))) (var (S (len (poles B))))))) = true.
Proof.
  destruct (sphere_of B) as (dG & _ & r & b). cbn [dims dim]. rewrite dG.
  assert (b1 : forallb (fun k => k <=? dim B) (dims (poles B) ++ [dim B]) = true) by (rewrite forallb_app, b; cbn; now rewrite Nat.leb_refl).
  apply rises_snoc; [apply rises_snoc; [apply rises_snoc; [exact r|lia|exact b]|lia|exact b1]|lia|].
  apply (forallb_le (dim B)); [lia|]. rewrite forallb_app, b1. cbn. now rewrite Nat.leb_refl.
Qed.
Lemma bar_wordy (c : cell) : wordy (snd (bar rule c)) <-> wordy (snd c).
Proof.
  destruct c as [[|B a b|B a b] x]; try reflexivity. unfold bar. cbn [fst snd]. unfold arrow_of, coh_. cbv zeta. apply coherence_rises.
  apply rising_shape, bar_rises.
Qed.
Lemma bar_has (c : cell) r z : goods r -> has r (bar rule c) z -> has r c z.
Proof.
  intros g. destruct c as [[|B a b|B a b] x]; try (intros h; exact h). intros (home & val & dz & gz). unfold bar in home, val. cbn [fst snd] in home, val. unfold arrow_of, coh_ in home, val. cbv zeta in home, val.
  pose proof (bar_rises B) as rD. destruct (sphere_of B) as (dG & iG & _ & _). set (P := poles B) in *. set (G := Cells.generic B) in *. set (n := len P) in *.
  pose proof (coherence_head _ _ _ _ _ _ home) as h.
  apply (home_head rule_name _ _ _ _ _ _ _ h) in home. rewrite (value_head rule_name _ _ _ _ _ _ _ h) in val. clear h.
  destruct home as (_ & _ & _ & ah & e). pose proof (args_fits rule_name _ _ r g ah) as f.
  set (E := bind P (sub_value (Cells.boundary B) r)) in *.
  set (y0 := (ty_value G E, tm_value a r (ty_value G E))) in *.
  set (y1 := (ty_value G (y0 :: E), tm_value b r (ty_value G (y0 :: E)))) in *.
  set (w := (ty_value (eqv G (var n) (var (S n))) (y1 :: y0 :: E), tm_value x r (ty_value (eqv G (var n) (var (S n))) (y1 :: y0 :: E)))) in *.
  set (D := extend (extend (extend P G) G) (eqv G (var n) (var (S n)))) in *.
  assert (bE : bind D (sub_value (sub_extend (sub_extend (sub_extend (Cells.boundary B) a) b) x) r) = w :: y1 :: y0 :: E) by reflexivity.
  rewrite bE in f, e, val. destruct ah as [_ hx].
  destruct f as (f1 & _ & gw). destruct f1 as (f2 & _ & _). destruct f2 as (fE & _ & _). pose proof (fits_len rule_name _ _ fE) as lenE.
  assert (wk : forall q R, n <= length R -> ty_value G (q :: R) = ty_value G R).
  { intros q R le. apply (proj1 (value_weaken rule_name q R)). apply (proj1 ty_in_mono G n); [exact le|exact iG]. }
  assert (inA : ty_in (length (y1 :: y0 :: E)) (arr G (var n) (var (S n))) = true).
  { assert (l2 : length (y1 :: y0 :: E) = S (S n)) by (cbn [length]; f_equal; f_equal; exact lenE). rewrite l2. cbn [ty_in tm_in].
    rewrite (proj1 ty_in_mono G n (S (S n)) ltac:(lia) iG). cbn [andb]. rewrite !(proj2 (Nat.ltb_lt _ _)) by lia. reflexivity. }
  assert (vA : ty_value (arr G (var n) (var (S n))) (w :: y1 :: y0 :: E) = fst w) by (etransitivity; [apply (proj1 (proj1 (value_weaken rule_name w _) _ inA))|reflexivity]).
  destruct z as [p v]. cbn [fst snd] in *. rewrite vA in e. subst p.
  assert (v = snd w) as ->.
  { rewrite val. unfold head_value. rewrite vA, fit_pair. unfold coherence_value.
    set (g0 := generic_env P). pose proof (fits_len rule_name _ _ (generic_fits rule_name P)) as lg. fold g0 in lg.
    set (c0 := (ty_value G g0, leaf (generic (length g0) (length (ty_value G g0))))).
    set (c1 := (ty_value G (c0 :: g0), leaf (generic (length (c0 :: g0)) (length (ty_value G (c0 :: g0)))))).
    set (c2 := (ty_value (eqv G (var n) (var (S n))) (c1 :: c0 :: g0), leaf (generic (length (c1 :: c0 :: g0)) (length (ty_value (eqv G (var n) (var (S n))) (c1 :: c0 :: g0)))))).
    assert (gE : generic_env D = c2 :: c1 :: c0 :: g0) by reflexivity. rewrite gE.
    assert (pG : ty_value G (c2 :: c1 :: c0 :: g0) = ty_value G g0) by (rewrite !wk by (cbn [length]; lia); reflexivity).
    rewrite value_arr, pG.
    destruct (var_value rule_name n (c2 :: c1 :: c0 :: g0) c0 (ty_value G g0)) as [-> _].
    { cbn [entry length]. repeat (match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end); try (exfalso; lia). reflexivity. }
    { reflexivity. }
    destruct (var_value rule_name (S n) (c2 :: c1 :: c0 :: g0) c1 (ty_value G g0)) as [-> _].
    { cbn [entry length]. repeat (match goal with |- context [Nat.eqb ?a ?b] => destruct (Nat.eqb_spec a b) end); try (exfalso; lia). reflexivity. }
    { cbn [fst]. apply wk. lia. }
    rewrite agree_snoc. cbn [snd c0 c1]. rewrite leaf_differ by (cbn [length]; apply Nat.neq_succ_diag_r).
    unfold composite. rewrite (proj2 (rising_shape _ rD)), dims_len. cbn [eval len D]. cbn [entry length].
    replace (S (S (S n)) - 1) with (S (S n)) by lia. rewrite lenE, Nat.eqb_refl. apply fit_same. }
  split; [exact hx|]. split; [reflexivity|]. split; [exact dz|exact gz].
Qed.
End Words.

(* ** Composites *)
Section Joins.
Context {K : Type} (rule : coh_name -> K) (rule_name : K -> option bool) (T : table K).
Hypothesis plain_is : rule_name (rule plain_name) = Some true.
Hypothesis rows : forall c ix r, coh_rows rule (same_name K T) c ix = Some r -> deep_index rule (same_name K T) c ix = true -> term_rows K T (rule c) ix = Some r.
Hypothesis plain : plain_reads rule T.
Hypothesis name_refl : forall k, same_name K T k k = true.
Local Abbreviation ty_value := (ty_value rule_name). Local Abbreviation tm_value := (tm_value rule_name). Local Abbreviation sub_value := (sub_value rule_name).
Local Abbreviation bind := (bind rule_name). Local Abbreviation fits := (fits rule_name).
Local Abbreviation ty_home := (ty_home rule_name). Local Abbreviation tm_home := (tm_home rule_name). Local Abbreviation sub_home := (sub_home rule_name).
Local Abbreviation args_home := (args_home rule_name). Local Abbreviation head := (head rule_name).
Local Abbreviation cell := (@Words.cell K). Local Abbreviation cdim := (@Words.cdim K).
Local Abbreviation has := (has rule_name). Local Abbreviation full := (full rule_name). Local Abbreviation valof := (value_of rule_name). Local Abbreviation wordy := (wordy rule_name).
Local Abbreviation vjoin := (@Values.join atom).
Lemma composite_head m k p q A s : 0 < m -> k < p -> k < q -> head (SortedWords.head rule m k p q A s) = Some (true, glued m k p q, A, s).
Proof.
  intros pos lt lt'. unfold SortedWords.head. destruct (Nat.leb_spec m (Nat.max p q)) as [big|small]; [|reflexivity]. destruct m as [|M]; [lia|].
  destruct (glued_pairs rule M T rows name_refl k p q lt lt') as [r [pr _]]. destruct (contraction_pairs rule T rows plain name_refl _ _ _ pr) as [l [c _]]. rewrite <- raised_glued in c.
  unfold coh_, coherence. unfold contraction in c. rewrite c. cbn [option_map]. destruct (arranged _) as [[G0 k'] l']. cbn. now rewrite plain_is.
Qed.
(* The composite of the sort m, for any m *)
Definition join_at m k (c d : cell) : cell := let s := glue_sub k (tower c) (tower d) in
  (subst_ty (SortedWords.glued_type rule m k (cdim c) (cdim d)) s, SortedWords.composite rule m k (cdim c) (cdim d) s).
Lemma sort_positive (A : Ty K) : 0 < sort A. Proof. induction A as [| |B IH t u]; cbn; try lia. destruct (has_arrows B); lia. Qed.
Lemma join_is k (c d : cell) : exists m, 0 < m /\ SortedWords.join rule k c d = join_at m k c d.
Proof. eexists. split; [|reflexivity]. destruct (_ <? _); apply sort_positive. Qed.
Lemma tower_top (e : cell) z : nth (2 * cdim e) (tower e) z = snd e.
Proof. unfold tower. rewrite app_nth2; rewrite boundary_len; unfold Words.cdim; [now rewrite Nat.sub_diag|lia]. Qed.
Lemma glue_len k (c d : cell) : k < cdim d -> sub_len (glue_sub k (tower c) (tower d)) = 2 * cdim c + 1 + (2 * cdim d - 2 * k).
Proof. intros lt. unfold glue_sub. rewrite of_list_len, length_app, length_skipn, !tower_len. cbn. lia. Qed.
Lemma glue_first k (c d : cell) : k < cdim d -> sub_lookup (glue_sub k (tower c) (tower d)) (2 * cdim c) = snd c.
Proof. intros lt. unfold glue_sub. rewrite (of_list_at _ _ (var 0)) by (rewrite length_app, tower_len; lia). rewrite app_nth1 by (rewrite tower_len; lia). apply tower_top. Qed.
Lemma glue_last k (c d : cell) : k < cdim d -> sub_lookup (glue_sub k (tower c) (tower d)) (2 * cdim c + (2 * cdim d - 2 * k)) = snd d.
Proof.
  intros lt. unfold glue_sub. rewrite (of_list_at _ _ (var 0)) by (rewrite length_app, length_skipn, !tower_len; lia). rewrite app_nth2, tower_len by (rewrite tower_len; lia). rewrite nth_skipn.
  replace (2 * k + 1 + (2 * cdim c + (2 * cdim d - 2 * k) - (2 * cdim c + 1))) with (2 * cdim d) by lia. apply tower_top.
Qed.
Theorem join_has m k (c d : cell) r z : 0 < m -> goods r -> SortedWords.composable k c d -> has r (join_at m k c d) z -> exists x y, has r c x /\ has r d y /\ meet k x y /\ z = vjoin k x y.
Proof.
  intros pos g (lt & lt' & thin) (home & val & _ & _). unfold join_at in home, val. cbv zeta in home, val. cbn [snd] in home, val. set (s := glue_sub k (tower c) (tower d)) in *.
  assert (heads : forall k p q A s, k < p -> k < q -> head (SortedWords.head rule m k p q A s) = Some (true, glued m k p q, A, s)) by (intros; now apply composite_head).
  pose proof (composite_head m k _ _ (SortedWords.glued_type rule m k (cdim c) (cdim d)) s pos lt lt') as h. apply (home_head rule_name _ _ _ _ _ _ _ h) in home as (_ & _ & _ & a & e).
  pose proof (args_fits rule_name _ s r g a) as f. destruct (glued_fits rule_name m k _ _ _ lt lt' f) as (x & y & t).
  destruct (composite_value rule rule_name m heads k _ _ s r x y lt lt' thin a g t) as (_ & _ & v & _).
  destruct (generic_value rule rule_name m heads (cdim c + cdim d) k _ _ lt lt' thin (le_n _)) as (_ & _ & _ & vA). fold (SortedWords.glued_type rule m k (cdim c) (cdim d)) in vA. rewrite (vA _ x y f t) in e.
  destruct t as (dx & dy & nx & ny & me & _). exists x, y. split; [|split; [|split; [exact me|]]].
  - apply (argument_has rule_name (glued m k (cdim c) (cdim d)) s r (2 * cdim c)); auto; [pose proof (proj2 nx) as top; rewrite dx in top; exact top|now apply glue_first].
  - apply (argument_has rule_name (glued m k (cdim c) (cdim d)) s r (2 * cdim c + (2 * cdim d - 2 * k))); auto; [|now apply glue_last].
    pose proof (proj2 ny) as top. rewrite dy, right_high in top by lia. rewrite <- top. f_equal; lia.
  - destruct z as [p w]. cbn [fst snd] in *. subst p. unfold SortedWords.composite in v. rewrite val. unfold SortedWords.composite. rewrite v. now destruct (vjoin k x y).
Qed.
Lemma join_wordy m k (c d : cell) : 0 < m -> k < cdim c -> k < cdim d -> wordy (snd (join_at m k c d)) <-> wordy (snd c) /\ wordy (snd d).
Proof.
  intros pos lt lt'. unfold join_at, SortedWords.composite. cbv zeta. cbn [snd]. rewrite (wordy_head rule_name _ _ _ _ _ (composite_head m k _ _ _ _ pos lt lt')). unfold two. rewrite shape_glued by assumption.
  pose proof (glue_len k c d lt') as size. set (s := glue_sub k (tower c) (tower d)) in *. rewrite (sub_wordy_at rule_name s (2 * cdim c)) by lia. unfold s at 2. rewrite glue_first by exact lt'.
  assert (e : hd False (sub_wordy rule_name s) = wordy (sub_lookup s (2 * cdim c + (2 * cdim d - 2 * k)))).
  { destruct s as [|s t]; [cbn in size; lia|]. cbn [sub_len] in size. cbn [sub_wordy hd sub_lookup]. now rewrite (proj2 (Nat.eqb_eq _ _)) by lia. }
  rewrite e. unfold s. rewrite glue_last by exact lt'. tauto.
Qed.

(* ** Faces *)
Lemma end_full r l (c : cell) : full r c -> 0 < cdim c -> full r (end_ l c) /\ valof r (end_ l c) = face l (cdim c - 1) (valof r c) /\ cdim (end_ l c) = cdim c - 1.
Proof.
  destruct c as [A x]. intros [a _] pos. destruct A as [|B t u|B t u]; [cbn in pos; lia|..]; destruct a as (hB & ht & hu).
  all: split; [split; [exact hB|now destruct l]|split; [|cbn; lia]].
  all: unfold Values.face, value_of; cbn [end_ fst snd]; rewrite ?value_arr, ?value_eqv.
  all: match goal with |- context [Words.cdim (?C, ?y)] => assert (d : length (ty_value B r) = Words.cdim (C, y) - 1) by (rewrite value_dim; cbn; lia) end.
  all: rewrite <- d, firstn_app, Nat.sub_diag, firstn_all, app_nil_r; f_equal; unfold at_; cbn [fst snd]; rewrite nth_error_app2, Nat.sub_diag by lia; now destruct l.
Qed.
Lemma face_full r l k (c : cell) : full r c -> k <= cdim c -> full r (SortedWords.face l k c) /\ valof r (SortedWords.face l k c) = face l k (valof r c) /\ cdim (SortedWords.face l k c) = k.
Proof.
  intros f le. assert (dv : vdim (valof r c) = cdim c) by apply value_dim. unfold SortedWords.face.
  assert (all : forall j, j <= cdim c -> full r (Nat.iter j (end_ l) c) /\ valof r (Nat.iter j (end_ l) c) = face l (cdim c - j) (valof r c) /\ cdim (Nat.iter j (end_ l) c) = cdim c - j).
  { induction j as [|j IH]; intros small; cbn [Nat.iter].
    - split; [exact f|]. rewrite Nat.sub_0_r. split; [|reflexivity]. symmetry. apply face_top, Nat.eq_le_incl, dv.
    - destruct IH as (f' & v & d); [lia|]. destruct (end_full r l _ f' ltac:(rewrite d; lia)) as (f'' & v' & d'). change (Nat.iter (S j) (end_ l) c) with (end_ l (Nat.iter j (end_ l) c)). split; [exact f''|]. split; [|rewrite d', d; lia]. rewrite v', v, d, face_face; [f_equal; lia|lia|]. eapply Nat.le_trans; [|apply Nat.eq_le_incl; symmetry; exact dv]. lia. }
  destruct (all (cdim c - k) ltac:(lia)) as (f' & v & d). replace (cdim c - (cdim c - k)) with k in v, d by lia. now split.
Qed.

(* ** The laws *)
Lemma ty_subst_dim (A : Ty K) s : dim (subst_ty A s) = dim A. Proof. induction A; cbn; auto. Qed.
Lemma dim_composite m fuel k p q : k < p -> k < q -> p = S k \/ q = S k -> p + q <= fuel -> dim (composite_type rule m fuel k p q) = Nat.max p q.
Proof.
  revert p q. induction fuel as [|fuel IH]; intros p q lt lt' thin enough; [lia|]. cbn [composite_type]. assert (c : forall j (A : Ty K) t u, dim (cell_ty m j A t u) = S (dim A)) by (intros j A t u; unfold cell_ty; now destruct (m <=? j)).
  destruct (Nat.eqb_spec p (S k)) as [e|ne], (Nat.eqb_spec q (S k)) as [e'|ne']; cbn [andb]; cbv zeta; rewrite c; rewrite ?dim_globe, ?ty_subst_dim; [lia|..]; unfold W.first_face, W.second_face; destruct (Nat.ltb_spec p q), (Nat.ltb_spec q p); try lia; rewrite IH; lia.
Qed.
Lemma sorted_join_dim k (c d : cell) : SortedWords.composable k c d -> cdim (SortedWords.join rule k c d) = Nat.max (cdim c) (cdim d).
Proof. intros (lt & lt' & thin). destruct (join_is k c d) as (m & _ & ->). unfold join_at, Words.cdim. cbn [fst]. rewrite ty_subst_dim. now apply dim_composite. Qed.
Lemma sorted_bar_dim (c : cell) : cdim (bar rule c) = cdim c. Proof. now destruct c as [[| |] x]. Qed.
Lemma joins k (c d : cell) r z : goods r -> SortedWords.composable k c d -> has r (SortedWords.join rule k c d) z -> exists x y, has r c x /\ has r d y /\ meet k x y /\ z = vjoin k x y.
Proof. intros g on h. destruct (join_is k c d) as (m & pos & e). rewrite e in h. now apply (join_has m k c d r z pos g on). Qed.
Lemma joins_wordy k (c d : cell) : SortedWords.composable k c d -> wordy (snd (SortedWords.join rule k c d)) <-> wordy (snd c) /\ wordy (snd d).
Proof. intros (lt & lt' & _). destruct (join_is k c d) as (m & pos & e). rewrite e. now apply join_wordy. Qed.
Lemma on_values k (c d : cell) r x y : has r c x -> has r d y -> SortedWords.composable k c d -> Values.composable k x y.
Proof. intros (_ & _ & dx & _) (_ & _ & dy & _) (a & b & e). unfold Values.composable. now rewrite dx, dy. Qed.
Lemma word_wordy G (c : cell) : word rule G c -> wordy (snd c).
Proof.
  induction 1 as [i A h|u c w IH|c e w IH|k c d on w IH w' IH']; [exact I|now apply (unit_wordy rule rule_name plain_is)|now apply (bar_wordy rule rule_name plain_is)|].
  now apply joins_wordy.
Qed.
Local Ltac open := repeat match goal with
  | g : goods ?r, on : SortedWords.composable ?k ?c ?d, h : has ?r (SortedWords.join rule ?k ?c ?d) _ |- _ => let x := fresh "x" in let y := fresh "y" in pose proof (proj1 (proj2 (proj2 h))); destruct (joins k c d r _ g on h) as (x & y & ? & ? & ? & ->); clear h
  | g : goods ?r, h : has ?r (unit_ rule ?u ?c) _ |- _ => let x := fresh "x" in pose proof (proj1 (proj2 (proj2 h))); destruct (unit_has rule rule_name plain_is u c r _ g h) as (x & ? & ->); clear h
  | g : goods ?r, h : has ?r (bar rule ?c) _ |- _ => apply (bar_has rule rule_name plain_is c r _ g) in h end.
Local Ltac words := repeat match goal with
  | on : SortedWords.composable ?k ?c ?d, h : wordy (snd (SortedWords.join rule ?k ?c ?d)) |- _ => apply (proj1 (joins_wordy k c d on)) in h; destruct h
  | h : wordy (snd (unit_ rule ?u ?c)) |- _ => apply (proj1 (unit_wordy rule rule_name plain_is u c)) in h
  | h : wordy (snd (bar rule ?c)) |- _ => apply (proj1 (bar_wordy rule rule_name plain_is c)) in h end.
Local Ltac same := repeat match goal with
  | w : wordy (snd ?c), a : has ?r ?c ?x, b : has ?r ?c ?y |- _ => first [constr_eq x y; fail 1|let e := fresh in pose proof (has_one rule_name r c x y w a b) as e; first [subst y|subst x|rewrite <- e in *; clear e]; clear b] end.
Local Ltac sizes := repeat match goal with h : has _ _ ?x |- _ => lazymatch goal with _ : good x |- _ => fail | _ => pose proof (proj1 (proj2 (proj2 h))); pose proof (proj2 (proj2 (proj2 h))) end end.
Local Ltac good_ := assumption.
Local Ltac fits_ := first [solve [eapply on_values; [eassumption|eassumption|eassumption]]|congruence|idtac]; unfold Values.composable, SortedWords.composable in *; rewrite ?Values.join_dim, ?unit_dim in *; lia.
Theorem law_value r c d : goods r -> law rule c d -> wordy (snd c) -> wordy (snd d) -> full r c -> full r d -> valof r c = valof r d.
Proof.
  intros g l wc wd fc fd. pose proof (full_has rule_name r c g fc) as hc. pose proof (full_has rule_name r d g fd) as hd. revert hc hd. generalize (valof r c) as v. generalize (valof r d) as w. intros w v hc hd.
  destruct l as [k c d e cd de l l'|u k c ok|u k c ok|u k c d lc cd ok le|u k c d ld cd ok le|k f a b pos one_ ab|k f a b pos one_ ab|c lc|k c d lc ld cd e|k c d ld cd lt|k c d lc cd lt].
  - words. open. same. sizes. apply join_assoc; try good_; try fits_.
  - words. open. same. destruct (face_full r false k c fd ltac:(destruct ok; lia)) as (ff & vf & _). pose proof (full_has rule_name r _ g ff) as hf. pose proof (full_has rule_name r _ g fd) as hc'. rewrite vf in hf. same. sizes. apply join_unit_left; [assumption|fits_].
  - words. open. same. destruct (face_full r true k c fd ltac:(destruct ok; lia)) as (ff & vf & _). pose proof (full_has rule_name r _ g ff) as hf. pose proof (full_has rule_name r _ g fd) as hc'. rewrite vf in hf. same. sizes. apply join_unit_right; [assumption|fits_].
  - words. open. same. sizes. apply join_whisker_right; try good_; try fits_.
  - words. open. same. sizes. apply join_whisker_left; try good_; try fits_.
  - pose proof (sorted_join_dim k a b ab) as dab. assert (o1 : SortedWords.composable 0 f (SortedWords.join rule k a b)) by fits_. assert (o2 : SortedWords.composable 0 f a) by fits_. assert (o3 : SortedWords.composable 0 f b) by fits_.
    pose proof (sorted_join_dim 0 f a o2) as da. pose proof (sorted_join_dim 0 f b o3) as db. assert (o4 : SortedWords.composable k (SortedWords.join rule 0 f a) (SortedWords.join rule 0 f b)) by fits_.
    words. open. same. sizes. apply join_distribute_left; try good_; try fits_.
  - pose proof (sorted_join_dim k a b ab) as dab. assert (o1 : SortedWords.composable 0 (SortedWords.join rule k a b) f) by fits_. assert (o2 : SortedWords.composable 0 a f) by fits_. assert (o3 : SortedWords.composable 0 b f) by fits_.
    pose proof (sorted_join_dim 0 a f o2) as da. pose proof (sorted_join_dim 0 b f o3) as db. assert (o4 : SortedWords.composable k (SortedWords.join rule 0 a f) (SortedWords.join rule 0 b f)) by fits_.
    words. open. same. sizes. apply join_distribute_right; try good_; try fits_.
  - assert (e0 : refl_cell rule c = unit_ rule false c) by reflexivity. assert (e1 : one c = unit_ rule true c) by reflexivity. rewrite e0 in wc, hc. rewrite e1 in wd, hd. clear e0 e1. words. open. same. reflexivity.
  - assert (o : SortedWords.composable k (bar rule c) (bar rule d)) by (unfold SortedWords.composable in *; rewrite !sorted_bar_dim; exact cd). words. open. same. reflexivity.
  - assert (o : SortedWords.composable k c (bar rule d)) by (unfold SortedWords.composable in *; rewrite !sorted_bar_dim; exact cd). words. open. same. reflexivity.
  - assert (o : SortedWords.composable k (bar rule c) d) by (unfold SortedWords.composable in *; rewrite !sorted_bar_dim; exact cd). words. open. same. reflexivity.
Qed.
Theorem word_eq_value G (ok : cell -> Prop) r c d : goods r -> (forall c, ok c -> full r c) -> word_eq rule G ok c d -> valof r c = valof r d.
Proof.
  intros g fulls e. induction e as [c w o|c d _ IH|c d e _ IH _ IH'|c d wc wd oc od l|u c d e IH oc od|c d ec ed e IH oc od|k c d c' d' on on' oc od e IH e' IH'].
  - reflexivity.
  - now symmetry.
  - congruence.
  - apply law_value; auto; eapply word_wordy; eassumption.
  - pose proof (full_has rule_name r _ g (fulls _ oc)) as hc. pose proof (full_has rule_name r _ g (fulls _ od)) as hd. destruct (word_eq_ends rule G ok _ _ e) as [[wc kc] [wd kd]].
    pose proof (word_wordy _ _ wc) as yc. pose proof (word_wordy _ _ wd) as yd. revert hc hd. generalize (valof r (unit_ rule u c)) as v. generalize (valof r (unit_ rule u d)) as w. intros w v hc hd. open.
    pose proof (full_has rule_name r _ g (fulls _ kc)) as hc'. pose proof (full_has rule_name r _ g (fulls _ kd)) as hd'. match goal with a : has r c ?x, b : has r d ?y |- unit ?x = unit ?y => rewrite (has_one rule_name _ _ _ _ yc a hc'), (has_one rule_name _ _ _ _ yd b hd') end. now rewrite IH.
  - pose proof (full_has rule_name r _ g (fulls _ oc)) as hc. pose proof (full_has rule_name r _ g (fulls _ od)) as hd. destruct (word_eq_ends rule G ok _ _ e) as [[wc kc] [wd kd]].
    pose proof (word_wordy _ _ wc) as yc. pose proof (word_wordy _ _ wd) as yd. apply (bar_has rule rule_name plain_is c _ _ g) in hc; apply (bar_has rule rule_name plain_is d _ _ g) in hd.
    pose proof (full_has rule_name r _ g (fulls _ kc)) as hc'. pose proof (full_has rule_name r _ g (fulls _ kd)) as hd'. rewrite (has_one rule_name _ _ _ _ yc hc hc'), (has_one rule_name _ _ _ _ yd hd hd'). exact IH.
  - pose proof (full_has rule_name r _ g (fulls _ oc)) as hc. pose proof (full_has rule_name r _ g (fulls _ od)) as hd. destruct (word_eq_ends rule G ok _ _ e) as [[wc kc] [wd kd]]. destruct (word_eq_ends rule G ok _ _ e') as [[wc' kc'] [wd' kd']].
    destruct (joins k c d r _ g on hc) as (x & y & hx & hy & _ & ->). destruct (joins k c' d' r _ g on' hd) as (x' & y' & hx' & hy' & _ & ->).
    rewrite (has_one rule_name _ _ _ _ (word_wordy _ _ wc) hx (full_has rule_name r _ g (fulls _ kc))), (has_one rule_name _ _ _ _ (word_wordy _ _ wc') hy (full_has rule_name r _ g (fulls _ kc'))).
    rewrite (has_one rule_name _ _ _ _ (word_wordy _ _ wd) hx' (full_has rule_name r _ g (fulls _ kd))), (has_one rule_name _ _ _ _ (word_wordy _ _ wd') hy' (full_has rule_name r _ g (fulls _ kd'))). now rewrite IH, IH'.
Qed.
End Joins.
