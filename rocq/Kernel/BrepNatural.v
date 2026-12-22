From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Weakening Subst DesArity DesHeads GrayMarks
  Kernel.Rules Kernel.Definitions Kernel.Brep.
Import ListNotations.

(* BREP's rules commute with unfolding opaque definitions (the obligation
   `natural` of Kernel/Definitions.v), for any table whose bodies mention only
   their arity and that defines no BREP name which has a rule at some index
   (what `plain` gives). Every BREP name a result mentions has a rule. *)
Section Natural.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (brep : brep_name -> K) (eqk : K -> K -> bool) (defs : definitions sig).
Hypothesis eqk_sound : forall k l, eqk k l = true -> k = l.
Hypothesis eqk_refl : forall k, eqk k k = true.
Hypothesis separate : forall b ix r, brep_rule brep eqk b ix = Some r -> defs (brep b) = None.
Hypothesis bodies : scoped_bodies sig defs.

Local Notation uty := (unfold_ty sig defs).
Local Notation utm := (unfold_tm sig defs).
Local Notation uctx := (unfold_ctx sig defs).
Local Notation usub := (unfold_sub sig defs).
Local Notation udata := (unfold_data sig defs).

Lemma u_len G : len (uctx G) = len G.
Proof. induction G; cbn [unfold_ctx len]; congruence. Qed.
Lemma u_sub_len s : sub_len K (usub s) = sub_len K s.
Proof. induction s; cbn [unfold_sub sub_len]; congruence. Qed.
Lemma u_lookup G i : lookup (uctx G) i = option_map uty (lookup G i).
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [unfold_ctx lookup]. rewrite u_len.
  now destruct (Nat.eqb i (len G)).
Qed.
Lemma u_sub_lookup s i : sub_lookup K (usub s) i = utm (sub_lookup K s i).
Proof.
  induction s as [|s IH t]; [reflexivity|]. cbn [unfold_sub sub_lookup]. rewrite u_sub_len.
  now destruct (Nat.eqb i (sub_len K s)).
Qed.

Lemma u_subst :
  (forall A s, uty (subst_ty A s) = subst_ty (uty A) (usub s)) /\
  (forall t s, utm (subst_tm K t s) = subst_tm K (utm t) (usub s)) /\
  (forall G : Ctx K, True) /\
  (forall r s, usub (compose K r s) = compose K (usub r) (usub s)).
Proof.
  apply syntax_ind; intros; cbn [subst_ty subst_tm compose unfold_ty unfold_tm unfold_sub];
    try exact I; try (f_equal; auto; fail).
  - symmetry. apply u_sub_lookup.
  - rewrite compose_length. destruct (defs k) as [d|] eqn:found; [|cbn [subst_tm]; now rewrite H].
    destruct (Nat.eqb (sub_len K s) (len (def_arity sig d))) eqn:size; [|cbn [subst_tm]; now rewrite H].
    apply Nat.eqb_eq in size. rewrite H. symmetry. apply subst_tm_assoc.
    rewrite u_sub_len, size. exact (bodies k d found).
Qed.
Lemma u_subst_ty A s : uty (subst_ty A s) = subst_ty (uty A) (usub s).
Proof. apply u_subst. Qed.
Lemma u_subst_tm t s : utm (subst_tm K t s) = subst_tm K (utm t) (usub s).
Proof. apply u_subst. Qed.

(* Unfolding commutes with the constructions of Brep.v *)
Lemma u_extend_sub v n m : usub (extend_sub v n m) = extend_sub (usub v) n m.
Proof. induction m; cbn [extend_sub unfold_sub unfold_tm]; congruence. Qed.
Lemma u_id_sub n : usub (id_sub_n K n) = id_sub_n K n.
Proof. induction n; cbn [id_sub_n unfold_sub unfold_tm]; congruence. Qed.
Lemma u_instantiate P q v E :
  uctx (instantiate P q v E) = instantiate (uctx P) q (usub v) (uctx E).
Proof.
  induction E as [|E IH A]; [reflexivity|]. cbn [instantiate unfold_ctx len]. rewrite u_len.
  destruct (Nat.leb (S (len E)) q); [reflexivity|]. cbn [unfold_ctx].
  now rewrite IH, u_subst_ty, u_extend_sub, u_len.
Qed.
Lemma u_model P q v E : usub (model P q v E) = model (uctx P) q (usub v) (uctx E).
Proof. unfold model. now rewrite u_extend_sub, !u_len. Qed.
Lemma u_take n G : uctx (take n G) = take n (uctx G).
Proof.
  induction G as [|G IH A]; [reflexivity|]. cbn [take unfold_ctx len]. rewrite u_len.
  now destruct (Nat.leb (S (len G)) n).
Qed.

Lemma u_disk_ty n : uty (disk_ty n) = disk_ty n.
Proof. induction n; [reflexivity|]. cbn [disk_ty unfold_ty unfold_tm]. now rewrite IHn. Qed.
Lemma u_disk n : uctx (disk n) = disk n.
Proof. induction n; [reflexivity|]. cbn [disk unfold_ctx]. now rewrite IHn, !u_disk_ty. Qed.
Lemma u_comp a b f c g : utm (comp a b f c g) = comp (utm a) (utm b) (utm f) (utm c) (utm g).
Proof.
  unfold comp, composition, composition_context. cbn [unfold_tm unfold_ty unfold_sub unfold_ctx].
  now rewrite u_disk, !u_disk_ty.
Qed.
Lemma u_whisker a b f g al c h :
  utm (whisker a b f g al c h) = whisker (utm a) (utm b) (utm f) (utm g) (utm al) (utm c) (utm h).
Proof. reflexivity. Qed.
Lemma u_brep b ix s : defs (brep b) = None -> utm (former (brep b) ix s) = former (brep b) (udata ix) (usub s).
Proof. intros free. cbn [unfold_tm]. now rewrite free. Qed.
Lemma u_forall E ms q i s : declaration eqk q i E ms = true ->
  utm (forall_at brep E ms q i s) = forall_at brep (uctx E) ms q i (usub s).
Proof.
  intros ok. apply u_brep.
  apply (separate _ (d_ctx E ms d_nil) (plain_rule q (take q E) (below q ms) star
    (has_ctx E ms :: base_premises q E ms) no_verdict false)).
  unfold brep_rule. cbn [b_kind b_q b_i]. now rewrite ok.
Qed.
Lemma u_leg E ms q i s : declaration eqk q i E ms = true ->
  utm (leg_at brep E ms q i s) = leg_at brep (uctx E) ms q i (usub s).
Proof.
  intros ok. apply u_brep.
  apply (separate _ (d_ctx E ms d_nil) (plain_rule q E ms
    (arr star (forall_at brep E ms q i (id_sub_n K q)) (var i)) [has_ctx E ms] no_verdict false)).
  unfold brep_rule. cbn [b_kind b_q b_i]. now rewrite ok.
Qed.

(* Unfolding never adds a variable *)
Lemma uses_lookup q s i : i < sub_len K s -> uses_from q (sub_lookup K s i) = true -> sub_uses q s = true.
Proof.
  induction s as [|s IH t]; cbn [sub_len sub_lookup sub_uses]; [lia|].
  intros bound used. destruct (Nat.eqb i (sub_len K s)) eqn:test; [now rewrite used, orb_true_r|].
  apply Nat.eqb_neq in test. now rewrite (IH ltac:(lia) used).
Qed.

Lemma uses_subst q s :
  (forall A : Ty K, True) /\
  (forall t, scoped_tm (sub_len K s) t -> uses_from q (subst_tm K t s) = true -> sub_uses q s = true) /\
  (forall G : Ctx K, True) /\
  (forall r, scoped_sub (sub_len K s) r -> sub_uses q (compose K r s) = true -> sub_uses q s = true).
Proof.
  apply syntax_ind; intros; try exact I; cbn [subst_tm compose uses_from sub_uses scoped_tm scoped_sub] in *.
  - now apply (uses_lookup q s i).
  - now apply H1.
  - discriminate.
  - now apply H.
  - discriminate.
  - destruct H1 as [ok_s ok_t]. apply orb_true_iff in H2 as [used|used]; [now apply H|now apply H0].
Qed.

Lemma uses_unfold q :
  (forall A : Ty K, True) /\
  (forall t, uses_from q (utm t) = true -> uses_from q t = true) /\
  (forall G : Ctx K, True) /\
  (forall s, sub_uses q (usub s) = true -> sub_uses q s = true).
Proof.
  apply syntax_ind; intros; try exact I; cbn [unfold_tm unfold_sub uses_from sub_uses] in *; try assumption.
  - now apply H1.
  - destruct (defs k) as [d|] eqn:found; [|now apply H].
    destruct (Nat.eqb (sub_len K s) (len (def_arity sig d))) eqn:size; [|now apply H].
    apply Nat.eqb_eq in size. apply H.
    apply (proj1 (proj2 (uses_subst q (usub s))) (def_body sig d)); [|exact H0].
    rewrite u_sub_len, size. exact (bodies k d found).
  - apply orb_true_iff in H1 as [used|used]; apply orb_true_iff; [left; now apply H|right; now apply H0].
Qed.
Lemma free_unfold q t : uses_from q t = false -> uses_from q (utm t) = false.
Proof.
  intros free. destruct (uses_from q (utm t)) eqn:used; [|reflexivity].
  rewrite (proj1 (proj2 (uses_unfold q)) t used) in free. discriminate.
Qed.
Lemma ty_free_unfold q A : ty_uses q A = false -> ty_uses q (uty A) = false.
Proof.
  induction A as [|A IH t u]; [reflexivity|]. cbn [ty_uses unfold_ty].
  rewrite !orb_false_iff. intros (a & b & c). now rewrite IH, !free_unfold.
Qed.

(* The tests of the rules hold after unfolding *)
Lemma u_sort_at q E i : sort_at q (uctx E) i = sort_at q E i.
Proof. unfold sort_at. rewrite u_lookup. now destruct (lookup E i) as [[|]|]. Qed.
Lemma u_sort_var q E t : sort_var q E t = true -> sort_var q (uctx E) (utm t) = true.
Proof. destruct t; try discriminate. cbn [sort_var unfold_tm]. now rewrite u_sort_at. Qed.
Lemma u_bottom A : bottom (uty A) = option_map (fun '(s, t) => (utm s, utm t)) (bottom A).
Proof.
  induction A as [|B IH t u]; [reflexivity|]. destruct B as [|B' t' u']; [reflexivity|].
  change (bottom (uty (arr (arr B' t' u') t u))) with (bottom (uty (arr B' t' u'))).
  now rewrite IH.
Qed.
Lemma u_arr_ty A t u : uty (arr A t u) = arr (uty A) (utm t) (utm u). Proof. reflexivity. Qed.
Lemma uses_var q t j : utm t = var j -> q <= j -> uses_from q t = true.
Proof.
  intros e le. apply (proj1 (proj2 (uses_unfold q)) t). rewrite e. cbn [uses_from]. now apply Nat.leb_le.
Qed.
Lemma u_source_ok q E t : source_ok q E t = true -> source_ok q (uctx E) (utm t) = true.
Proof.
  unfold source_ok. rewrite !orb_true_iff. intros [sv|free]; [left; now apply u_sort_var|].
  right. apply negb_true_iff in free. apply negb_true_iff. now apply free_unfold.
Qed.
Lemma eqb_refl_all :
  (forall A : Ty K, eqb_ty K eqk A A = true) /\ (forall t : Tm K, eqb_tm K eqk t t = true) /\
  (forall G : Ctx K, eqb_ctx K eqk G G = true) /\ (forall s : Sub K, eqb_sub K eqk s s = true) /\
  (forall d : Data K, eqb_data K eqk d d = true).
Proof.
  apply syntax_data_ind; intros; simpl;
    rewrite ?Nat.eqb_refl, ?eqk_refl, ?marks_eqb_refl;
    repeat match goal with H : _ = true |- _ => rewrite H; clear H end; reflexivity.
Qed.
Lemma eqb_ty_refl A : eqb_ty K eqk A A = true. Proof. apply eqb_refl_all. Qed.
Lemma eqb_ty_sound A B : eqb_ty K eqk A B = true -> A = B. Proof. apply (syntax_eqb_sound K eqk eqk_sound). Qed.

(* An entry of a positive eqk declaration eqk is one of its entry forms *)
Lemma entries_lookup q (E0 E : Ctx K) ms d A : entries_ok eqk q E0 ms E = true -> q <= d -> lookup E d = Some A ->
  entry_ok eqk q E0 ms d A = true.
Proof.
  induction E as [|E IH B]; [discriminate|]. cbn [entries_ok lookup len].
  intros ok bound found. destruct (Nat.eqb d (len E)) eqn:test.
  - apply Nat.eqb_eq in test. subst d. injection found as <-.
    destruct (Nat.leb (S (len E)) q) eqn:small; [apply Nat.leb_le in small; lia|].
    now apply andb_true_iff in ok as [_ ok].
  - destruct (Nat.leb (S (len E)) q) eqn:small.
    + apply Nat.leb_le in small. apply lookup_bound in found. lia.
    + apply andb_true_iff in ok as [ok _]. now apply IH.
Qed.

Lemma entries_all q (E0 E : Ctx K) ms :
  (forall d A, q <= d -> lookup E d = Some A -> entry_ok eqk q E0 ms d A = true) -> entries_ok eqk q E0 ms E = true.
Proof.
  induction E as [|E IH B]; [reflexivity|]. intros all. cbn [entries_ok len].
  destruct (Nat.leb (S (len E)) q) eqn:small; [reflexivity|]. apply andb_true_iff. split.
  - apply IH. intros d A qd fd. apply all; [exact qd|]. cbn [lookup].
    pose proof (lookup_bound _ _ _ fd) as lt. replace (Nat.eqb d (len E)) with false by (symmetry; apply Nat.eqb_neq; lia).
    exact fd.
  - apply all; [apply Nat.leb_gt in small; lia|]. cbn [lookup]. now rewrite Nat.eqb_refl.
Qed.
Lemma op_base_low (E' : Ctx K) q i : i < q -> op_base q E' i = None.
Proof. intros lt. unfold op_base. replace (Nat.leb q i) with false by (symmetry; now apply Nat.leb_gt). reflexivity. Qed.
Lemma map_flat_map_ext {A B C} (g : B -> C) (f : A -> list B) (f' : A -> list C) l :
  (forall x, In x l -> map g (f x) = f' x) -> map g (flat_map f l) = flat_map f' l.
Proof.
  induction l as [|x l IH]; [reflexivity|]. intros h. cbn [flat_map]. rewrite map_app, h by now left.
  f_equal. apply IH. intros y iny. apply h. now right.
Qed.

Section Stable.
Context (q : nat) (E : Ctx K) (ms : marks).
Hypothesis ok : entries_ok eqk q E ms E = true.

Lemma op_base_sort j : sort_at q E j = true -> op_base q E j = None.
Proof.
  unfold sort_at, op_base. intros st. apply andb_true_iff in st as [_ st].
  destruct (negb (Nat.leb q j) || is_struct q E j); [reflexivity|].
  destruct (lookup E j) as [[|]|]; try discriminate; reflexivity.
Qed.
Lemma companion_sort j : sort_at q E j = true -> companion_ok eqk q E ms j = false.
Proof. intros st. unfold companion_ok. now rewrite (op_base_sort j st). Qed.

Lemma sort_base_stable j : sort_base q (uctx E) j = sort_base q E j.
Proof.
  unfold sort_base. rewrite u_sort_at. destruct (sort_at q E j) eqn:sj; [|reflexivity].
  rewrite u_lookup. destruct (lookup E (S j)) as [A|] eqn:found; [|reflexivity]. cbn [option_map].
  destruct A as [|B t u]; [reflexivity|]. rewrite u_arr_ty.
  destruct B as [|B' t' u']; [|reflexivity]. cbn [unfold_ty].
  assert (entry : entry_ok eqk q E ms (S j) (arr star t u) = true).
  { apply (entries_lookup q E E ms (S j) _ ok); [|exact found].
    unfold sort_at in sj. apply andb_true_iff in sj as [le _]. apply Nat.leb_le in le. lia. }
  unfold entry_ok in entry. cbn [is_companion] in entry. rewrite (companion_sort j sj), orb_false_r in entry.
  unfold is_struct, sort_base in entry. rewrite sj, found in entry.
  destruct u as [b|D0 A0 r0|k0|k0 ix0 r0].
  2-4: exfalso; destruct t; simpl in entry; rewrite ?andb_false_r in entry;
       repeat match type of entry with context [if ?c then _ else _] => destruct c end; discriminate.
  change (utm (var b)) with (@var K b).
  destruct t as [j'|D1 A1 r1|k1|k1 ix1 r1]; [reflexivity|..].
  all: match goal with |- context [utm ?t0] =>
         destruct (utm t0) as [x| | |] eqn:ux; try reflexivity;
         destruct (Nat.eqb x j && Nat.ltb b q) eqn:bad; [|reflexivity]; exfalso;
         apply andb_true_iff in bad as [xj bq]; apply Nat.eqb_eq in xj; subst x;
         unfold sort_at in sj; apply andb_true_iff in sj as [le _]; apply Nat.leb_le in le;
         pose proof (uses_var q _ j ux le) as used;
         unfold source_ok in entry; rewrite used in entry; simpl in entry; discriminate
       end.
Qed.

Lemma at_base_var k : at_base q (uctx E) (var k) = at_base q E (var k).
Proof. unfold at_base. rewrite u_sort_at, sort_base_stable. reflexivity. Qed.
Lemma is_struct_stable e : is_struct q (uctx E) e = is_struct q E e.
Proof. unfold is_struct. destruct e; [reflexivity|]. now rewrite sort_base_stable. Qed.

(* A source free of the sorts unfolds to a term free of the sorts *)
Lemma free_var t j : source_ok q E t = true -> (forall i, t <> var i) -> utm t = var j -> j < q.
Proof.
  intros sok nv e. unfold source_ok in sok.
  destruct t as [i| | |]; [now destruct (nv i)|..];
    cbn [sort_var orb] in sok; apply negb_true_iff in sok; pose proof (free_unfold q _ sok) as f;
    rewrite e in f; cbn [uses_from] in f; now apply Nat.leb_gt in f.
Qed.
Lemma sort_base_low j : j < q -> sort_base q (uctx E) j = None.
Proof. intros lt. unfold sort_base, sort_at. replace (Nat.leb q j) with false by (symmetry; now apply Nat.leb_gt). reflexivity. Qed.

Lemma sort_base_var j t : sort_base q E j = Some t -> exists b, t = var b.
Proof.
  unfold sort_base. destruct (sort_at q E j); [|discriminate].
  destruct (lookup E (S j)) as [[|[|] [j'| | |] [b| | |]]|]; try discriminate.
  destruct (Nat.eqb j' j && Nat.ltb b q); [|discriminate]. intros [= <-]. eauto.
Qed.
Lemma u_before S B db : source_ok q E S = true ->
  utm (before_base q E S B db) = before_base q (uctx E) (utm S) (utm B) (utm db).
Proof.
  intros sok. destruct S as [j|D0 A0 r0|k0|k0 ix0 r0].
  1: { change (utm (var j)) with (@var K j). unfold before_base. rewrite sort_base_stable.
    destruct (sort_base q E j) as [t|] eqn:sb; [|reflexivity].
    destruct (sort_base_var j t sb) as [b ->]. apply u_comp. }
  all: unfold before_base at 1; cbv iota;
    match goal with |- context [utm ?S0] =>
      destruct (utm S0) as [j| | |] eqn:us; try reflexivity;
      cbn [before_base]; rewrite (sort_base_low j (free_var S0 j sok ltac:(discriminate) us)); reflexivity
    end.
Qed.
Lemma u_after S k B f : utm (after_base q E S (var k) B f) = after_base q (uctx E) (utm S) (var k) (utm B) (utm f).
Proof. unfold after_base. rewrite u_sort_at. destruct (sort_at q E k); [apply u_comp|reflexivity]. Qed.
Lemma u_companion_ty e S k B db : source_ok q E S = true ->
  uty (companion_ty q E e S (var k) B db) = companion_ty q (uctx E) e (utm S) (var k) (utm B) (utm db).
Proof.
  intros sok. unfold companion_ty. rewrite !u_arr_ty, u_after, u_before by exact sok. reflexivity.
Qed.
Lemma base_part_none (E' : Ctx K) j (t : Tm K) : sort_base q E' j = None -> base_part q E' (var j) t = t.
Proof. intros none. unfold base_part. destruct t as [|? ? [|? ?]| |]; try reflexivity. now rewrite none. Qed.
Lemma base_part_nonvar (E' : Ctx K) (S t : Tm K) : (forall i, S <> var i) -> base_part q E' S t = t.
Proof. intros nv. destruct S as [i| | |]; [now destruct (nv i)|..]; reflexivity. Qed.
Lemma u_base_part S B s : source_ok q E S = true -> s = before_base q E S B (base_part q E S s) ->
  utm (base_part q E S s) = base_part q (uctx E) (utm S) (utm s).
Proof.
  intros sok shape. destruct S as [j|D0 A0 r0|k0|k0 ix0 r0].
  1: { change (utm (var j)) with (@var K j).
    destruct (sort_base q E j) as [Bj|] eqn:sb.
    - unfold before_base in shape. rewrite sb in shape. unfold base_part. rewrite sort_base_stable, sb.
      unfold comp, composition in shape. rewrite shape. cbn [unfold_tm unfold_sub]. reflexivity.
    - rewrite (base_part_none E j s sb), base_part_none; [reflexivity|]. now rewrite sort_base_stable. }
  all: rewrite base_part_nonvar by discriminate.
  all: match goal with |- context [base_part _ _ (utm ?S0) _] => destruct (utm S0) as [j| | |] eqn:us end.
  all: try (rewrite base_part_nonvar by discriminate; reflexivity).
  all: rewrite base_part_none; [reflexivity|].
  all: match goal with us : utm ?S0 = var ?j |- _ =>
         exact (sort_base_low j (free_var S0 j sok ltac:(discriminate) us)) end.
Qed.

(* The operation at e with its companion *)
Lemma at_base_some T B : at_base q E T = Some (Some B) -> exists k b, T = var k /\ B = var b.
Proof.
  unfold at_base. destruct T as [k| | |]; try discriminate.
  destruct (sort_at q E k).
  - intros [= sb]. destruct (sort_base_var k B sb) as [b ->]. eauto.
  - destruct (Nat.ltb k q); [intros [= <-]; eauto|discriminate].
Qed.
Lemma companion_parts e : companion_ok eqk q E ms e = true ->
  exists Sx k B db, op_base q E e = Some (Sx, var k, B, db) /\
    lookup E e = Some (arr star Sx (var k)) /\ q <= e /\ source_ok q E Sx = true /\
    lookup E (S e) = Some (companion_ty q E e Sx (var k) B db) /\
    db = base_part q E Sx (before_base q E Sx B db) /\ at_base q E (var k) = Some (Some B) /\
    negb (uses_from q db) = true /\ marked_inv ms (S e) = true.
Proof.
  unfold companion_ok. destruct (op_base q E e) as [[[[Sx T] B] db]|] eqn:ob; [|discriminate].
  destruct (lookup E (S e)) as [C|] eqn:fc; [|discriminate].
  rewrite !andb_true_iff. intros [[free same] mk]. apply eqb_ty_sound in same. subst C.
  revert ob. unfold op_base.
  destruct (negb (Nat.leb q e) || is_struct q E e) eqn:guard; [discriminate|].
  apply orb_false_iff in guard as [qe ns]. apply negb_false_iff, Nat.leb_le in qe.
  destruct (lookup E e) as [[|[|] S0 T0]|] eqn:fe; try discriminate. rewrite fc.
  destruct (at_base q E T0) as [[B0|]|] eqn:ab; try discriminate.
  destruct (at_base_some T0 B0 ab) as (k & b & -> & ->).
  intros [= <- <- <- dbe].
  assert (entry : entry_ok eqk q E ms e (arr star S0 (var k)) = true) by exact (entries_lookup q E E ms e _ ok qe fe).
  assert (sok : source_ok q E S0 = true).
  { unfold entry_ok in entry. rewrite ns in entry.
    assert (nc : is_companion eqk q E ms e = false).
    { destruct e as [|e']; [reflexivity|]. cbn [is_companion]. unfold companion_ok, op_base. rewrite fe.
      destruct (negb (Nat.leb q e') || is_struct q E e'); [reflexivity|].
      destruct (lookup E e') as [[|[|] ? ?]|]; reflexivity. }
    rewrite nc in entry. cbn [orb] in entry. now apply andb_true_iff in entry as [x _]. }
  exists S0, k, (var b), db. repeat split; try assumption; try reflexivity.
  now rewrite dbe.
Qed.

Lemma u_op_base_companion e Sx k B db : companion_ok eqk q E ms e = true -> op_base q E e = Some (Sx, var k, B, db) ->
  op_base q (uctx E) e = Some (utm Sx, var k, B, utm db).
Proof.
  intros cok ob. destruct (companion_parts e cok) as (Sx' & k' & B' & db' & ob' & fe & qe & sok & fc & shape & ab & _ & _).
  rewrite ob in ob'. injection ob' as <- <- <- <-.
  destruct (at_base_some (var k) B ab) as (k0 & b & _ & ->).
  unfold op_base. rewrite is_struct_stable.
  assert (g : negb (Nat.leb q e) || is_struct q E e = false).
  { revert ob. unfold op_base. now destruct (negb (Nat.leb q e) || is_struct q E e). }
  rewrite g, !u_lookup, fe, fc. cbn [option_map].
  rewrite (u_companion_ty e Sx k (var b) db sok). rewrite u_arr_ty. change (utm (var k)) with (@var K k).
  cbn [unfold_ty]. unfold companion_ty. rewrite at_base_var, ab.
  change (utm (var b)) with (@var K b).
  change (@var K b) with (utm (var b)) at 2. rewrite <- (u_before Sx (var b) db sok).
  assert (sh : before_base q E Sx (var b) db = before_base q E Sx (var b) (base_part q E Sx (before_base q E Sx (var b) db)))
    by (rewrite <- shape; reflexivity).
  rewrite <- (u_base_part Sx (var b) _ sok sh), <- shape. reflexivity.
Qed.

Lemma u_companion_ok e : companion_ok eqk q E ms e = true -> companion_ok eqk q (uctx E) ms e = true.
Proof.
  intros cok. destruct (companion_parts e cok) as (Sx & k & B & db & ob & fe & qe & sok & fc & shape & ab & free & mk).
  destruct (at_base_some (var k) B ab) as (k0 & b & _ & ->).
  unfold companion_ok. rewrite (u_op_base_companion e Sx k (var b) db cok ob), u_lookup, fc. cbn [option_map].
  rewrite (u_companion_ty e Sx k (var b) db sok). change (utm (var b)) with (@var K b).
  rewrite eqb_ty_refl, mk. apply negb_true_iff in free. rewrite (free_unfold q db free). reflexivity.
Qed.
Lemma u_is_companion e : is_companion eqk q E ms e = true -> is_companion eqk q (uctx E) ms e = true.
Proof. destruct e; [discriminate|]. apply u_companion_ok. Qed.

(* Entries *)
Lemma at_base_is_var (T : Tm K) x : at_base q E T = Some x -> exists k, T = var k.
Proof. destruct T as [k| | |]; try discriminate. eauto. Qed.
Lemma is_companion_star e Sx T : lookup E e = Some (arr star Sx T) -> is_companion eqk q E ms e = false.
Proof.
  intros fe. destruct e as [|d]; [reflexivity|].
  destruct (is_companion eqk q E ms (S d)) eqn:c; [|reflexivity].
  destruct (companion_parts d c) as (? & ? & ? & ? & _ & _ & _ & _ & fc & _). rewrite fe in fc.
  unfold companion_ty in fc. discriminate.
Qed.
Lemma at_base_not_unbased src : source_ok q E src = true -> at_base q E src <> Some None ->
  at_base q (uctx E) (utm src) <> Some None.
Proof.
  intros sok nu. destruct src as [j|D0 A0 r0|k0|k0 ix0 r0].
  1: { change (utm (var j)) with (@var K j). now rewrite at_base_var. }
  all: match goal with |- at_base _ _ (utm ?S0) <> _ =>
         destruct (utm S0) as [j| | |] eqn:us; try discriminate;
         pose proof (free_var S0 j sok ltac:(discriminate) us) as lt end.
  all: unfold at_base, sort_at; replace (Nat.leb q j) with false by (symmetry; now apply Nat.leb_gt);
       cbn [andb]; replace (Nat.ltb j q) with true by (symmetry; now apply Nat.ltb_lt); discriminate.
Qed.
Lemma u_unbased t : unbased q E t = true -> unbased q (uctx E) (utm t) = true.
Proof.
  unfold unbased. destruct (at_base q E t) as [x|] eqn:ab; [|discriminate].
  destruct (at_base_is_var t x ab) as [k ->]. change (utm (var k)) with (@var K k).
  now rewrite at_base_var, ab.
Qed.
Lemma u_entry_ok e A : lookup E e = Some A -> entry_ok eqk q E ms e A = true ->
  entry_ok eqk q (uctx E) ms e (uty A) = true.
Proof.
  intros fe entry. unfold entry_ok in *. rewrite is_struct_stable.
  destruct (is_struct q E e) eqn:st; [reflexivity|].
  destruct (is_companion eqk q E ms e) eqn:c.
  { now rewrite (u_is_companion e c). }
  destruct (is_companion eqk q (uctx E) ms e); [reflexivity|]. cbn [orb] in *.
  destruct A as [|B src tgt]; [reflexivity|].
  destruct B as [|B0 t0 u0].
  - rewrite u_arr_ty. change (uty star) with (@star K). cbv beta iota.
    apply andb_true_iff in entry as [sok rest]. rewrite (u_source_ok q E src sok). cbn [andb].
    destruct (at_base q E tgt) as [[Bt|]|] eqn:abt; try discriminate.
    + destruct (at_base_is_var tgt _ abt) as [k ->]. change (utm (var k)) with (@var K k).
      rewrite at_base_var, abt.
      destruct (at_base q E src) as [[Bs|]|] eqn:abs; try discriminate;
      (destruct (at_base q (uctx E) (utm src)) as [[|]|] eqn:abu;
        [apply u_companion_ok; exact rest
        |exfalso; apply (at_base_not_unbased src sok); [rewrite abs; discriminate|exact abu]
        |apply u_companion_ok; exact rest]).
    + destruct (at_base_is_var tgt _ abt) as [k ->]. change (utm (var k)) with (@var K k).
      now rewrite at_base_var, abt.
  - change (uty (arr (arr B0 t0 u0) src tgt)) with (arr (arr (uty B0) (utm t0) (utm u0)) (utm src) (utm tgt)) at 1.
    cbv beta iota. cbv beta iota in entry. rewrite u_bottom.
    destruct (bottom (arr (arr B0 t0 u0) src tgt)) as [[s0 t1]|]; [|discriminate]. cbn [option_map].
    apply andb_true_iff in entry as [sok ub]. apply andb_true_iff. split; [now apply u_source_ok|now apply u_unbased].
Qed.
Lemma u_entries_ok : entries_ok eqk q (uctx E) ms (uctx E) = true.
Proof.
  apply entries_all. intros d A' qd fd. rewrite u_lookup in fd.
  destruct (lookup E d) as [A|] eqn:fe; [|discriminate]. injection fd as <-.
  exact (u_entry_ok d A fe (entries_lookup q E E ms d A ok qd fe)).
Qed.

(* Marks *)
Lemma mark_var i : mark_ok q E i inv = true ->
  (exists j k, lookup E i = Some (arr star (var j) (var k)) /\ sort_at q E j = true) \/
  (exists B t u src tgt, lookup E i = Some (arr (arr B t u) src tgt)).
Proof.
  unfold mark_ok. destruct (lookup E i) as [[|[|B t0 u0] src tgt]|]; try discriminate; [|right; eauto 6].
  intros h. left. destruct src as [j| | |]; cbn [sort_var] in h;
    try (destruct (negb (is_struct q E i)); discriminate).
  destruct tgt as [k| | |];
    [|destruct (at_base q E (var j)) as [[|]|]; cbn [at_base] in h;
       destruct (negb (is_struct q E i) && sort_at q E j); discriminate ..].
  apply andb_true_iff in h as [[_ sj]%andb_true_iff _]. eauto.
Qed.
Lemma u_mark_ok i m : mark_ok q E i m = true -> mark_ok q (uctx E) i m = true.
Proof.
  destruct m; try discriminate. intros mk. destruct (mark_var i mk) as [(j & k & fe & _)|(B & t & u & src & tgt & fe)].
  - revert mk. unfold mark_ok. rewrite u_lookup, fe, is_struct_stable. cbn [option_map].
    rewrite u_arr_ty. change (uty star) with (@star K). change (utm (var j)) with (@var K j).
    change (utm (var k)) with (@var K k). cbv beta iota. rewrite !at_base_var. unfold sort_var. now rewrite u_sort_at.
  - unfold mark_ok. rewrite u_lookup, fe. reflexivity.
Qed.
Lemma u_marks_ok ms' : marks_ok q E ms' = true -> marks_ok q (uctx E) ms' = true.
Proof.
  unfold marks_ok. induction ms' as [|[i m] ms' IH]; [reflexivity|]. cbn [forallb].
  rewrite !andb_true_iff. intros [here rest]. split; [|now apply IH].
  destruct (Nat.ltb i q); [reflexivity|]. now apply u_mark_ok.
Qed.

(* The base premises *)
Lemma op_base_marked i Sx T B db : mark_ok q E i inv = true -> op_base q E i = Some (Sx, T, B, db) ->
  companion_ok eqk q E ms i = true.
Proof.
  intros mk ob. destruct (mark_var i mk) as [(j & k & fe & sj)|(B0 & t & u & src & tgt & fe)].
  2: { revert ob. unfold op_base. rewrite fe. destruct (_ || _); discriminate. }
  assert (qi : q <= i).
  { destruct (Nat.leb q i) eqn:qi; [now apply Nat.leb_le|]. revert ob. unfold op_base. now rewrite qi. }
  assert (ns : is_struct q E i = false).
  { revert ob. unfold op_base. destruct (is_struct q E i); [now rewrite orb_true_r|reflexivity]. }
  assert (abk : exists Bk, at_base q E (var k) = Some (Some Bk)).
  { pose proof ob as ob0. unfold op_base in ob0. rewrite ns, orb_false_r, fe in ob0.
    destruct (negb (Nat.leb q i)); [discriminate|].
    destruct (lookup E (S i)) as [[|[|C ? ?] ? ?]|]; try discriminate. destruct C; [|discriminate].
    destruct (at_base q E (var k)) as [[Bk|]|]; [eauto|discriminate|discriminate]. }
  destruct abk as [Bk abk].
  pose proof (entries_lookup q E E ms i _ ok qi fe) as entry.
  unfold entry_ok in entry. rewrite ns, (is_companion_star i _ _ fe) in entry. cbn [orb] in entry.
  rewrite abk in entry. apply andb_true_iff in entry as [_ entry].
  revert mk entry. unfold mark_ok. rewrite fe, ns, abk. cbn [negb andb].
  destruct (at_base q E (var j)) as [[|]|]; [auto|discriminate|].
  rewrite andb_false_r; discriminate.
Qed.
Lemma op_base_none_stable i : mark_ok q E i inv = true -> op_base q E i = None -> op_base q (uctx E) i = None.
Proof.
  intros mk ob. destruct (mark_var i mk) as [(j & k & fe & _)|(B0 & t & u & src & tgt & fe)].
  2: { unfold op_base. rewrite u_lookup, fe. destruct (_ || _); reflexivity. }
  revert ob. unfold op_base. rewrite is_struct_stable. destruct (_ || _); [reflexivity|].
  rewrite !u_lookup, fe. cbn [option_map]. rewrite u_arr_ty. change (uty star) with (@star K).
  change (utm (var j)) with (@var K j). change (utm (var k)) with (@var K k).
  destruct (lookup E (S i)) as [[|[|B1 t1 u1] x y]|]; cbn [option_map]; try reflexivity.
  rewrite !u_arr_ty. destruct B1; [|reflexivity]. change (uty star) with (@star K). cbv beta iota.
  rewrite at_base_var.
  destruct (at_base q E (var k)) as [[|]|]; [discriminate|reflexivity|reflexivity].
Qed.
Lemma u_base_premises : marks_ok q E ms = true ->
  map (unfold_premise sig defs) (base_premises q E ms) = base_premises q (uctx E) ms.
Proof.
  intros mok. unfold base_premises. apply map_flat_map_ext. intros [i m] inm.
  unfold marks_ok in mok. rewrite forallb_forall in mok. specialize (mok _ inm). cbv beta iota in mok.
  destruct m; try reflexivity.
  destruct (Nat.ltb i q) eqn:iq.
  { apply Nat.ltb_lt in iq. now rewrite !op_base_low. }
  destruct (op_base q E i) as [[[[Sx T] B] db]|] eqn:ob.
  2: { now rewrite (op_base_none_stable i mok ob). }
  pose proof (op_base_marked i Sx T B db mok ob) as cok.
  destruct (companion_parts i cok) as (Sx' & k & B' & db' & ob' & _).
  rewrite ob in ob'. injection ob' as e1 e2 e3 e4. subst T Sx' B' db'.
  rewrite (u_op_base_companion i Sx k B db cok ob).
  destruct (mark_var i mok) as [(j & k' & fe & _)|(B0 & t & u & src & tgt & fe)].
  2: { revert ob. unfold op_base. rewrite fe. destruct (_ || _); discriminate. }
  assert (eSx : Sx = var j).
  { revert ob. unfold op_base. rewrite fe. destruct (_ || _); [discriminate|].
    destruct (lookup E (S i)) as [[|[|C ? ?] ? ?]|]; try discriminate. destruct C; [|discriminate].
    destruct (at_base q E (var k')) as [[|]|]; try discriminate. now intros [= <- _ _ _]. }
  subst Sx. change (utm (var j)) with (@var K j). rewrite at_base_var.
  destruct (at_base q E (var j)) as [[BS|]|] eqn:abs; try reflexivity.
  destruct (at_base_some (var j) BS abs) as (? & b & _ & ->).
  destruct (companion_parts i cok) as (x1 & x2 & x3 & x4 & ob2 & _ & _ & _ & _ & _ & abk & _).
  rewrite ob in ob2. injection ob2 as e1 e2 e3 e4. subst x1 x2 x3 x4.
  destruct (at_base_some (var k) B abk) as (? & c & _ & ->).
  cbn [map unfold_premise]. rewrite u_take, !u_arr_ty. reflexivity.
Qed.
End Stable.
Lemma u_positive q E ms : positive eqk q E ms = true -> positive eqk q (uctx E) ms = true.
Proof.
  unfold positive. rewrite !andb_true_iff, u_len. intros [[a b] d].
  repeat split; [exact a|exact (u_entries_ok q E ms b)|exact (u_marks_ok q E ms b ms d)].
Qed.
Lemma u_declaration q i E ms : declaration eqk q i E ms = true -> declaration eqk q i (uctx E) ms = true.
Proof.
  unfold declaration. rewrite !andb_true_iff, u_sort_at. intros [a b]. split; [now apply u_positive|exact b].
Qed.

Lemma entry_op_source q E ms d src n : lookup E d = Some (arr star src (var n)) -> sort_at q E n = true ->
  entry_ok eqk q E ms d (arr star src (var n)) = true -> source_ok q E src = true.
Proof.
  intros found sn. unfold entry_ok.
  assert (ns : is_struct q E d = false).
  { unfold is_struct. destruct d as [|j]; [reflexivity|]. unfold sort_base.
    destruct (sort_at q E j); [|reflexivity]. rewrite found.
    destruct src as [j'| | |]; try reflexivity.
    destruct (Nat.eqb j' j && Nat.ltb n q) eqn:bad; [|reflexivity].
    apply andb_true_iff in bad as [_ nq]. apply Nat.ltb_lt in nq.
    unfold sort_at in sn. apply andb_true_iff in sn as [le _]. apply Nat.leb_le in le. lia. }
  assert (nc : is_companion eqk q E ms d = false).
  { destruct d as [|e]; [reflexivity|]. cbn [is_companion]. unfold companion_ok, op_base.
    rewrite found. destruct (negb (Nat.leb q e) || is_struct q E e); [reflexivity|].
    destruct (lookup E e) as [[|[|] ? ?]|]; reflexivity. }
  rewrite ns, nc. cbn [orb]. now intros [src_ok _]%andb_true_iff.
Qed.

Lemma op_parts_entry P q v E ms d W c k : positive eqk q E ms = true ->
  op_parts brep P q v E ms d = Some (W, c, k) ->
  exists src n, lookup E d = Some (arr star src (var n)) /\ sort_at q E n = true /\ source_ok q E src = true /\ q <= d.
Proof.
  intros pos. unfold op_parts.
  destruct (negb (Nat.leb q d && target_sort q E d)) eqn:guard; [discriminate|].
  apply negb_false_iff, andb_true_iff in guard as [qd ts]. apply Nat.leb_le in qd.
  unfold target_sort in ts.
  destruct (lookup E d) as [[|[|] src [n| | |]]|] eqn:found; try discriminate. intros _.
  exists src, n. repeat split; try assumption.
  unfold positive in pos. rewrite !andb_true_iff in pos. destruct pos as [[_ ok] _].
  exact (entry_op_source q E ms d src n found ts (entries_lookup q E E ms d _ ok qd found)).
Qed.

Lemma u_op_parts P q v E ms d W c k : positive eqk q E ms = true ->
  op_parts brep P q v E ms d = Some (W, c, k) ->
  op_parts brep (uctx P) q (usub v) (uctx E) ms d = Some (utm W, utm c, k).
Proof.
  intros pos parts. destruct (op_parts_entry P q v E ms d W c k pos parts) as (src & n & found & sn & sok & qd).
  revert parts. unfold op_parts. rewrite u_len.
  assert (ts : target_sort q E d = true) by (unfold target_sort; now rewrite found).
  assert (ts' : target_sort q (uctx E) d = true).
  { unfold target_sort. rewrite u_lookup, found. cbn [option_map]. rewrite u_arr_ty.
    change (utm (var n)) with (@var K n). cbn [unfold_ty]. now rewrite u_sort_at. }
  apply Nat.leb_le in qd. rewrite qd, ts, ts'. cbn [andb negb].
  rewrite u_lookup, found. cbn [option_map]. rewrite u_arr_ty. change (utm (var n)) with (@var K n).
  cbn [unfold_ty].
  destruct src as [j|D0 A0 r0|k0|k0 ix0 r0].
  - change (utm (var j)) with (@var K j). cbv iota. rewrite u_sort_at.
    destruct (sort_at q E j) eqn:sj; intros [= <- <- <-].
    + assert (dj : declaration eqk q j E ms = true) by (unfold declaration; now rewrite pos, sj).
      rewrite (u_forall _ _ _ _ _ dj), u_comp, (u_forall _ _ _ _ _ dj), (u_leg _ _ _ _ _ dj), u_model.
      reflexivity.
    + cbn [subst_tm]. now rewrite u_sub_lookup.
  - intros [= <- <- <-].
    unfold source_ok in sok. cbn [sort_var orb] in sok. apply negb_true_iff in sok.
    pose proof (free_unfold q _ sok) as free'.
    pose proof (u_subst_tm (coh D0 A0 r0) v) as e. cbn [subst_tm] in e. rewrite e.
    destruct (utm (coh D0 A0 r0)) as [j'| | |] eqn:us; try reflexivity.
    cbn [uses_from] in free'. unfold sort_at. rewrite free'. reflexivity.
  - intros [= <- <- <-]. reflexivity.
  - intros [= <- <- <-].
    unfold source_ok in sok. cbn [sort_var orb] in sok. apply negb_true_iff in sok.
    pose proof (free_unfold q _ sok) as free'.
    pose proof (u_subst_tm (former k0 ix0 r0) v) as e. cbn [subst_tm] in e. rewrite e.
    destruct (utm (former k0 ix0 r0)) as [j'| | |] eqn:us; try reflexivity.
    cbn [uses_from] in free'. unfold sort_at. rewrite free'. reflexivity.
Qed.

Lemma op_parts_target P q v E ms d W c k : positive eqk q E ms = true ->
  op_parts brep P q v E ms d = Some (W, c, k) -> declaration eqk q k E ms = true.
Proof.
  intros pos parts. destruct (op_parts_entry P q v E ms d W c k pos parts) as (src & n & found & sn & sok & qd).
  revert parts. unfold op_parts.
  assert (ts : target_sort q E d = true) by (unfold target_sort; now rewrite found).
  apply Nat.leb_le in qd. rewrite qd, ts, found. cbn [andb negb].
  assert (goal : declaration eqk q n E ms = true) by (unfold declaration; now rewrite pos, sn).
  destruct src as [j| | |]; [destruct (sort_at q E j)|..]; intros [= _ _ <-]; exact goal.
Qed.

(* Higher cells *)
Lemma u_wctx n : uctx (wctx n) = wctx n.
Proof. unfold wctx. cbn [unfold_ctx unfold_ty unfold_tm]. now rewrite u_disk. Qed.
Lemma u_fold ts acc : usub (fold_left (@sub_extend K) ts acc) = fold_left (@sub_extend K) (map utm ts) (usub acc).
Proof. revert acc. induction ts as [|t ts IH]; intros acc; [reflexivity|]. cbn [fold_left map]. now rewrite IH. Qed.
Lemma u_subs ts : usub (subs ts) = subs (map utm ts).
Proof. unfold subs. now rewrite u_fold. Qed.
Lemma u_lift_sub m y : usub (lift_sub m y) = lift_sub m (utm y).
Proof. unfold lift_sub. rewrite u_subs, map_app, map_map. reflexivity. Qed.
Lemma u_coh D A s : utm (coh D A s) = coh (uctx D) (uty A) (usub s). Proof. reflexivity. Qed.
Lemma u_arr0 A t u : uty (arr A t u) = arr (uty A) (utm t) (utm u). Proof. reflexivity. Qed.
Lemma u_wty n : uty (wty n) = wty n.
Proof.
  induction n as [|[|m] IH]; [reflexivity|reflexivity|].
  change (wty (S (S m))) with (@arr K (subst_ty (wty (S m)) (lift_sub (S m) (var (S m + S m))))
               (coh (wctx (S m)) (wty (S m)) (lift_sub (S m) (@var K (S m + S m))))
               (coh (wctx (S m)) (wty (S m)) (lift_sub (S m) (var (S (S m + S m)))))).
  rewrite u_arr0, !u_coh, u_subst_ty, IH, u_wctx, !u_lift_sub. reflexivity.
Qed.
Lemma u_sub_app s t : usub (sub_app s t) = sub_app (usub s) (usub t).
Proof. induction t as [|t IH u]; [reflexivity|]. cbn [sub_app unfold_sub]. now rewrite IH. Qed.
Lemma sub_firstn_extend n (s : Sub K) t :
  sub_firstn n (sub_extend s t) = if Nat.leb (S (sub_len K s)) n then sub_extend s t else sub_firstn n s.
Proof. reflexivity. Qed.
Lemma u_sub_ext s t : usub (sub_extend s t) = sub_extend (usub s) (utm t). Proof. reflexivity. Qed.
Lemma u_sub_firstn n s : usub (sub_firstn n s) = sub_firstn n (usub s).
Proof.
  induction s as [|s IH t]; [reflexivity|]. rewrite u_sub_ext, !sub_firstn_extend, u_sub_len.
  destruct (Nat.leb (S (sub_len K s)) n); [reflexivity|exact IH].
Qed.
Lemma u_cell_ty W U bnds m : uty (cell_ty W U bnds m) = cell_ty (utm W) (utm U) (usub bnds) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [cell_ty unfold_ty]. now rewrite IH, !u_sub_lookup. Qed.
Lemma u_cell_premises P ns W U bnds m :
  map (unfold_premise sig defs) (cell_premises P ns W U bnds m) = cell_premises (uctx P) ns (utm W) (utm U) (usub bnds) m.
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [cell_premises]. rewrite map_app, IH.
  cbn [map unfold_premise]. now rewrite !u_cell_ty, !u_sub_lookup.
Qed.
Lemma u_whisk L W U bnds y X h :
  utm (whisk L W U bnds y X h) = whisk L (utm W) (utm U) (usub bnds) (utm y) (utm X) (utm h).
Proof. unfold whisk. rewrite u_coh. now rewrite u_wctx, u_wty, !u_sub_app, u_sub_firstn, !u_subs. Qed.
Lemma u_whisk_ty L W U bnds y X h :
  uty (whisk_ty L W U bnds y X h) = whisk_ty L (utm W) (utm U) (usub bnds) (utm y) (utm X) (utm h).
Proof. unfold whisk_ty. now rewrite u_subst_ty, u_wty, !u_sub_app, u_sub_firstn, !u_subs. Qed.

Lemma u_data_nil : udata d_nil = d_nil. Proof. reflexivity. Qed.
Lemma u_data_ctx G ms rest : udata (d_ctx G ms rest) = d_ctx (uctx G) ms (udata rest). Proof. reflexivity. Qed.
Lemma u_data_tm t rest : udata (d_tm t rest) = d_tm (utm t) (udata rest). Proof. reflexivity. Qed.
Lemma u_data_sub s rest : udata (d_sub s rest) = d_sub (usub s) (udata rest). Proof. reflexivity. Qed.

Lemma u_arr A t u : uty (arr A t u) = arr (uty A) (utm t) (utm u). Proof. reflexivity. Qed.
Lemma u_star : uty star = star. Proof. reflexivity. Qed.
Lemma u_var n : utm (var n) = var n. Proof. reflexivity. Qed.
Lemma u_extend G A : uctx (extend G A) = extend (uctx G) (uty A). Proof. reflexivity. Qed.

Ltac finish :=
  unfold plain_rule, unfold_rule;
  cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise];
  repeat (first [rewrite u_forall by assumption | rewrite u_leg by assumption | rewrite u_brep by assumption
                | progress rewrite ?u_arr, ?u_star, ?u_var, ?u_comp, ?u_whisker, ?u_model,
                  ?u_instantiate, ?u_take, ?u_id_sub, ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil]);
  reflexivity.

Lemma u_premises_app (hs ks : list (premise K)) :
  map (unfold_premise sig defs) (hs ++ ks) = map (unfold_premise sig defs) hs ++ map (unfold_premise sig defs) ks.
Proof. apply map_app. Qed.

Ltac shape :=
  repeat match goal with
  | |- (match ?d with d_nil => _ | d_ctx _ _ _ => _ | d_ty _ _ => _ | d_tm _ _ => _ | d_sub _ _ => _ end
        = Some _ -> _) => destruct d; try (intros no; discriminate no)
  end.

Ltac free_name ix :=
  eapply (separate _ ix); unfold brep_rule; cbn [b_kind b_p b_q b_i];
  repeat match goal with H : _ = _ |- _ => rewrite H end; reflexivity.

Theorem brep_natural b ix r : brep_rule brep eqk b ix = Some r ->
  brep_rule brep eqk b (udata ix) = Some (unfold_rule sig defs r).
Proof.
  destruct b as [kind p q i]. unfold brep_rule. cbn [b_kind b_p b_q b_i].
  destruct kind; shape; rewrite ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil.
  - destruct (declaration eqk q i c m) eqn:ok; [|discriminate]. intros [= <-].
    rewrite (u_declaration _ _ _ _ ok).
    unfold declaration, positive in ok. rewrite !andb_true_iff in ok. destruct ok as [[[_ eok] mok] _].
    unfold plain_rule, unfold_rule. cbn [parameters premises arity arity_marks result declared is_lift shape map].
    rewrite u_premises_app; cbn [map]; rewrite (u_base_premises q c m eok mok). finish.
  - destruct (declaration eqk q i c m) eqn:ok; [|discriminate]. intros [= <-].
    rewrite (u_declaration _ _ _ _ ok). finish.
  - destruct (declaration eqk q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration eqk q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    assert (lam_free : defs (brep (mk_brep b_lam p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s (d_tm t (d_tm t0 d_nil))))).
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (op_parts brep c q s c0 m0 i) as [[[W c'] k]|] eqn:parts; [|discriminate].
    destruct (positive eqk q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    pose proof (op_parts_target _ _ _ _ _ _ _ _ _ d1 parts) as dk.
    rewrite (u_op_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (op_parts brep c q s c0 m0 i) as [[[W c'] k]|] eqn:parts; [|discriminate].
    destruct (positive eqk q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    pose proof (op_parts_target _ _ _ _ _ _ _ _ _ d1 parts) as dk.
    assert (op_free : defs (brep (mk_brep b_op p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s d_nil))).
    rewrite (u_op_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration eqk q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (declaration eqk q i c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    assert (cell_free : defs (brep (mk_brep b_lam_cell p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s (d_tm t (d_tm t0 (d_tm t1 (d_tm t2 d_nil))))))).
    rewrite (u_declaration _ _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - repeat rewrite ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil. cbv beta iota zeta.
    match goal with |- (if ?c then _ else _) = Some _ -> _ => destruct c eqn:ok; [|discriminate] end.
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[[[d1 d2] d3] d4] d5].
    rewrite (u_declaration _ _ _ _ d1), !u_len, !u_sub_len, d2, d3, d4, d5. cbn [andb].
    unfold plain_rule, unfold_rule. cbn [parameters premises arity arity_marks result declared is_lift shape].
    cbn [map app]. rewrite !u_premises_app, u_cell_premises. cbn [map app unfold_premise].
    rewrite u_cell_ty, !u_arr, !u_whisk_ty, !u_whisk, !u_sub_lookup, u_instantiate, (u_forall _ _ _ _ _ d1),
      (u_leg _ _ _ _ _ d1), u_model. reflexivity.
  - repeat rewrite ?u_data_ctx, ?u_data_tm, ?u_data_sub, ?u_data_nil. cbv beta iota zeta.
    match goal with |- (if ?c then _ else _) = Some _ -> _ => destruct c eqn:ok; [|discriminate] end.
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[[[d1 d2] d3] d4] d5].
    assert (hi_free : defs (brep (mk_brep b_lam_hi p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s (d_tm t (d_sub s0 (d_tm t0 d_nil)))))).
    rewrite (u_declaration _ _ _ _ d1), !u_len, !u_sub_len, d2, d3, d4, d5. cbn [andb].
    unfold plain_rule, unfold_rule. cbn [parameters premises arity arity_marks result declared is_lift shape map app unfold_premise].
    rewrite u_cell_ty, !u_arr, !u_whisk_ty, !u_whisk, !u_sub_lookup, u_instantiate, (u_forall _ _ _ _ _ d1),
      (u_leg _ _ _ _ _ d1), u_model, (u_brep _ _ _ hi_free), u_id_sub. reflexivity.
Qed.

End Natural.
