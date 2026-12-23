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

(* An operation entry is no companion: companions are cells *)
Lemma not_companion_star q E ms e (Sx T : Tm K) : lookup E e = Some (arr star Sx T) -> is_companion eqk q E ms e = false.
Proof.
  intros fe. destruct e as [|d]; [reflexivity|]. cbn [is_companion]. apply orb_false_iff. split.
  - unfold companion_ok. destruct (op_base q E d) as [[[[? ?] ?] ?]|]; [|reflexivity]. rewrite fe.
    match goal with |- context [eqb_ty K eqk ?X ?Y] => destruct (eqb_ty K eqk X Y) eqn:h end.
    + apply eqb_ty_sound in h. unfold companion_ty in h. discriminate.
    + now rewrite andb_false_r.
  - unfold cell_companion_ok. destruct (cell_base q E d) as [[[[[[[[? ?] ?] ?] ?] ?] ?] ?]|]; [|reflexivity]. rewrite fe.
    match goal with |- context [eqb_ty K eqk ?X ?Y] => destruct (eqb_ty K eqk X Y) eqn:h end.
    + apply eqb_ty_sound in h. unfold cell_companion_ty in h. discriminate.
    + now rewrite andb_false_r.
Qed.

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
  unfold entry_ok in entry. rewrite (not_companion_star q E ms (S j) t u found), orb_false_r in entry.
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
Lemma u_lwhisker a b h c f g al :
  utm (lwhisker a b h c f g al) = lwhisker (utm a) (utm b) (utm h) (utm c) (utm f) (utm g) (utm al).
Proof. reflexivity. Qed.
Lemma u_before_cell S B ab bb be : source_ok q E S = true ->
  utm (before_cell q E S B ab bb be) = before_cell q (uctx E) (utm S) (utm B) (utm ab) (utm bb) (utm be).
Proof.
  intros sok. destruct S as [j|D0 A0 r0|k0|k0 ix0 r0].
  1: { change (utm (var j)) with (@var K j). unfold before_cell. rewrite sort_base_stable.
    destruct (sort_base q E j) as [t|] eqn:sb; [|reflexivity].
    destruct (sort_base_var j t sb) as [b ->]. apply u_lwhisker. }
  all: unfold before_cell at 1; cbv iota;
    match goal with |- context [utm ?S0] =>
      destruct (utm S0) as [j| | |] eqn:us; try reflexivity;
      cbn [before_cell]; rewrite (sort_base_low j (free_var S0 j sok ltac:(discriminate) us)); reflexivity
    end.
Qed.
Lemma u_src_base S : source_ok q E S = true -> utm (src_base q E S) = src_base q (uctx E) (utm S).
Proof.
  intros sok. destruct S as [j|D0 A0 r0|k0|k0 ix0 r0].
  1: { change (utm (var j)) with (@var K j). unfold src_base. rewrite sort_base_stable.
    destruct (sort_base q E j) as [t|] eqn:sb; [|reflexivity].
    destruct (sort_base_var j t sb) as [b ->]. reflexivity. }
  all: unfold src_base at 1; cbv iota;
    match goal with |- context [utm ?S0] =>
      destruct (utm S0) as [j| | |] eqn:us; try reflexivity;
      cbn [src_base]; rewrite (sort_base_low j (free_var S0 j sok ltac:(discriminate) us)); reflexivity
    end.
Qed.
Lemma base_before_cell (E' : Ctx K) S B ab bb be : base_cell q E' S (before_cell q E' S B ab bb be) = be.
Proof.
  destruct S as [j| | |]; try reflexivity. unfold base_cell, before_cell.
  destruct (sort_base q E' j); reflexivity.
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
Lemma not_unbased t : unbased q E t = false -> at_base q E t <> Some None.
Proof. unfold unbased. intros h e. now rewrite e in h. Qed.
Lemma u_not_unbased t : source_ok q E t = true -> unbased q E t = false -> unbased q (uctx E) (utm t) = false.
Proof.
  intros sok h. pose proof (at_base_not_unbased t sok (not_unbased t h)) as n. unfold unbased.
  destruct (at_base q (uctx E) (utm t)) as [[|]|]; [reflexivity|now destruct n|reflexivity].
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
    assert (nc : is_companion eqk q E ms e = false) by exact (not_companion_star q E ms e _ _ fe).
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
(* The 2-cell at e with its companion *)
Lemma u_comp2 a b f g al h be :
  utm (comp2 a b f g al h be) = comp2 (utm a) (utm b) (utm f) (utm g) (utm al) (utm h) (utm be).
Proof.
  unfold comp2, composition, composition_context. cbn [unfold_tm unfold_ty unfold_sub unfold_ctx].
  now rewrite u_disk, !u_disk_ty.
Qed.
Lemma u_cell_after Sx k B ia ib e :
  utm (cell_after q E Sx (var k) B ia ib e) = cell_after q (uctx E) (utm Sx) (var k) (utm B) ia ib e.
Proof. unfold cell_after. rewrite u_sort_at. destruct (sort_at q E k); [apply u_whisker|reflexivity]. Qed.
Lemma u_cell_companion_ty e Sx k B ia ib ab bb beta : source_ok q E Sx = true ->
  uty (cell_companion_ty q E e Sx (var k) B ia ib ab bb beta) =
  cell_companion_ty q (uctx E) e (utm Sx) (var k) (utm B) ia ib (utm ab) (utm bb) (utm beta).
Proof.
  intros sok. unfold cell_companion_ty.
  rewrite !u_arr_ty, !u_comp2, !u_after, u_cell_after, !u_before, u_before_cell by exact sok. reflexivity.
Qed.

Lemma cell_parts e : cell_companion_ok eqk q E ms e = true ->
  exists Sx k b ia ib ab bb beta,
    cell_base q E e = Some (Sx, var k, var b, ia, ib, ab, bb, beta) /\ q <= e /\
    lookup E e = Some (arr (arr star Sx (var k)) (var ia) (var ib)) /\ source_ok q E Sx = true /\ unbased q E Sx = false /\
    lookup E (S e) = Some (cell_companion_ty q E e Sx (var k) (var b) ia ib ab bb beta) /\
    at_base q E (var k) = Some (Some (var b)) /\ negb (uses_from q beta) = true /\ marked_inv ms (S e) = true /\
    companion_ok eqk q E ms ia = true /\ companion_ok eqk q E ms ib = true /\
    (exists S1 T1 B1, op_base q E ia = Some (S1, T1, B1, ab)) /\ (exists S2 T2 B2, op_base q E ib = Some (S2, T2, B2, bb)).
Proof.
  unfold cell_companion_ok. destruct (cell_base q E e) as [[[[[[[[Sx T] B] ia] ib] ab] bb] beta]|] eqn:cb; [|discriminate].
  destruct (lookup E (S e)) as [C|] eqn:fc; [|discriminate].
  rewrite !andb_true_iff. intros [[[[free same] mk] ca] cbb]. apply eqb_ty_sound in same. subst C.
  pose proof cb as cb0. unfold cell_base in cb0. destruct (negb (Nat.leb q e)) eqn:g; [discriminate|].
  apply negb_false_iff, Nat.leb_le in g.
  destruct (lookup E e) as [[|[|[|] Sx0 T0] u0 v0]|] eqn:fe; try discriminate.
  destruct u0 as [ia0| | |]; try discriminate. destruct v0 as [ib0| | |]; try discriminate.
  rewrite fc in cb0. unfold cell_companion_ty in cb0. cbv zeta in cb0.
  destruct (negb (source_ok q E Sx0) || unbased q E Sx0) eqn:us; [discriminate|].
  apply orb_false_iff in us as [us nu]. apply negb_false_iff in us.
  destruct (at_base q E T0) as [[B0|]|] eqn:abt; try discriminate.
  destruct (op_base q E ia0) as [[[[S1 T1] B1] ab0]|] eqn:oa; [|discriminate].
  destruct (op_base q E ib0) as [[[[S2 T2] B2] bb0]|] eqn:ob; [|discriminate].
  injection cb0 as e1 e2 e3 e4 e5 e6 e7. subst Sx T B ia ib ab bb.
  destruct (at_base_some T0 B0 abt) as (k & b & -> & ->).
  exists Sx0, k, b, ia0, ib0, ab0, bb0, beta. repeat split; eauto.
Qed.

Lemma op_comp_no_cell d : companion_ok eqk q E ms d = true -> cell_base q E (S d) = None.
Proof.
  intros cok. destruct (companion_parts d cok) as (Sx & k & B & db & _ & _ & _ & sok & fc & _ & _ & free & _).
  assert (low : forall ib, before_base q E Sx B db = var ib -> ib < q).
  { intros ib eb. unfold before_base in eb. apply negb_true_iff in free.
    destruct Sx as [j| | |]; [destruct (sort_base q E j); [discriminate|]|..]; subst db; cbn [uses_from] in free;
      now apply Nat.leb_gt in free. }
  unfold cell_base. destruct (negb (Nat.leb q (S d))); [reflexivity|]. rewrite fc. unfold companion_ty.
  destruct (after_base q E Sx (var k) B (var d)) as [ia| | |]; try reflexivity.
  destruct (before_base q E Sx B db) as [ib| | |] eqn:eb; try reflexivity.
  destruct (lookup E (S (S d))) as [[|? ? ?]|]; try reflexivity.
  destruct (negb (source_ok q E Sx) || unbased q E Sx); [reflexivity|]. rewrite (op_base_low E q ib (low ib eq_refl)).
  destruct (at_base q E B) as [[|]|]; [destruct (op_base q E ia) as [[[[? ?] ?] ?]|]|..]; reflexivity.
Qed.

Lemma u_cell_base e : cell_companion_ok eqk q E ms e = true ->
  forall Sx k b ia ib ab bb beta, cell_base q E e = Some (Sx, var k, var b, ia, ib, ab, bb, beta) ->
  cell_base q (uctx E) e = Some (utm Sx, var k, var b, ia, ib, utm ab, utm bb, utm beta).
Proof.
  intros cok Sx0 k0 b0 ia0 ib0 ab0 bb0 beta0 cb0.
  destruct (cell_parts e cok) as (Sx & k & b & ia & ib & ab & bb & beta & cb & qe & fe & sok & nu & fc & abk & _ & _ & ca & cbb & (S1 & T1 & B1 & oa) & (S2 & T2 & B2 & ob)).
  rewrite cb in cb0. injection cb0 as e1 e2 e3 e4 e5 e6 e7 e8. subst Sx0 k0 b0 ia0 ib0 ab0 bb0 beta0.
  destruct (companion_parts ia ca) as (Sa & ka & Ba & da & oa' & _).
  rewrite oa in oa'. injection oa' as -> -> -> ->.
  destruct (companion_parts ib cbb) as (Sb & kb & Bb & dbb & ob' & _).
  rewrite ob in ob'. injection ob' as -> -> -> ->.
  unfold cell_base. replace (negb (Nat.leb q e)) with false by (symmetry; now apply negb_false_iff, Nat.leb_le).
  rewrite !u_lookup, fe, fc. cbn [option_map]. rewrite (u_cell_companion_ty _ _ _ _ _ _ _ _ _ sok).
  change (uty (arr (arr star Sx (var k)) (var ia) (var ib))) with (arr (arr star (utm Sx) (@var K k)) (@var K ia) (@var K ib)).
  unfold cell_companion_ty. cbv zeta. rewrite (u_source_ok q E Sx sok), (u_not_unbased Sx sok nu), at_base_var, abk.
  rewrite (u_op_base_companion ia _ _ _ _ ca oa), (u_op_base_companion ib _ _ _ _ cbb ob).
  cbn [orb negb last_arg comp2 composition]. rewrite base_before_cell. reflexivity.
Qed.

Lemma u_cell_companion_ok e : cell_companion_ok eqk q E ms e = true -> cell_companion_ok eqk q (uctx E) ms e = true.
Proof.
  intros cok.
  destruct (cell_parts e cok) as (Sx & k & b & ia & ib & ab & bb & beta & cb & qe & fe & sok & nu & fc & abk & free & mk & ca & cbb & _ & _).
  unfold cell_companion_ok. rewrite (u_cell_base e cok _ _ _ _ _ _ _ _ cb), u_lookup, fc. cbn [option_map].
  rewrite (u_cell_companion_ty e Sx k (var b) _ _ _ _ _ sok). change (utm (var b)) with (@var K b).
  rewrite eqb_ty_refl, mk, (u_companion_ok ia ca), (u_companion_ok ib cbb).
  apply negb_true_iff in free. rewrite (free_unfold q beta free). reflexivity.
Qed.

Lemma u_is_companion e : is_companion eqk q E ms e = true -> is_companion eqk q (uctx E) ms e = true.
Proof.
  destruct e; [discriminate|]. cbn [is_companion]. rewrite !orb_true_iff.
  intros [h|h]; [left; now apply u_companion_ok|right; now apply u_cell_companion_ok].
Qed.

(* Entries *)
Lemma at_base_is_var (T : Tm K) x : at_base q E T = Some x -> exists k, T = var k.
Proof. destruct T as [k| | |]; try discriminate. eauto. Qed.
Lemma is_companion_star e Sx T : lookup E e = Some (arr star Sx T) -> is_companion eqk q E ms e = false.
Proof.
  intros fe.
  exact (not_companion_star q E ms e Sx T fe).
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
  - destruct B0 as [|B1 t1 u1].
    { change (uty (arr (arr star t0 u0) src tgt)) with (arr (arr star (utm t0) (utm u0)) (utm src) (utm tgt)).
      cbv beta iota. cbv beta iota in entry.
      destruct (at_base q E u0) as [x|] eqn:abu; [|discriminate].
      destruct (at_base_is_var u0 x abu) as [k ->]. change (utm (var k)) with (@var K k).
      rewrite at_base_var, abu. destruct x as [Bt|]; [now apply u_cell_companion_ok|now apply u_source_ok]. }
    change (uty (arr (arr (arr B1 t1 u1) t0 u0) src tgt)) with
      (arr (arr (uty (arr B1 t1 u1)) (utm t0) (utm u0)) (utm src) (utm tgt)) at 1.
    rewrite u_arr_ty. cbv beta iota. cbv beta iota in entry.
    change (arr (arr (arr (uty B1) (utm t1) (utm u1)) (utm t0) (utm u0)) (utm src) (utm tgt))
      with (uty (arr (arr (arr B1 t1 u1) t0 u0) src tgt)). rewrite u_bottom.
    destruct (bottom (arr (arr (arr B1 t1 u1) t0 u0) src tgt)) as [[s0 t2]|]; [|discriminate]. cbn [option_map].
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
Lemma struct_star i : is_struct q E i = true -> exists Sx T, lookup E i = Some (arr star Sx T).
Proof.
  unfold is_struct. destruct i as [|j]; [discriminate|]. unfold sort_base.
  destruct (sort_at q E j); [|discriminate]. destruct (lookup E (S j)) as [[|[|] ? ?]|]; try discriminate. eauto.
Qed.
Lemma cell_base_ok i x : cell_base q E i = Some x -> cell_companion_ok eqk q E ms i = true.
Proof.
  intros cb. pose proof cb as cb0. unfold cell_base in cb0.
  destruct (negb (Nat.leb q i)) eqn:g; [discriminate|]. apply negb_false_iff, Nat.leb_le in g.
  destruct (lookup E i) as [A|] eqn:fe; [|discriminate].
  pose proof (entries_lookup q E E ms i A ok g fe) as entry.
  destruct A as [|[|[|] Sx0 T0] u0 v0]; try discriminate.
  destruct u0 as [ia0| | |]; try discriminate. destruct v0 as [ib0| | |]; try discriminate.
  unfold entry_ok in entry.
  destruct (is_struct q E i) eqn:ns.
  { destruct (struct_star i ns) as (? & ? & fs). rewrite fe in fs. discriminate. }
  destruct (is_companion eqk q E ms i) eqn:c.
  { exfalso. destruct i as [|d]; [discriminate|]. cbn [is_companion] in c. apply orb_true_iff in c as [c|c].
    - rewrite (op_comp_no_cell d c) in cb. discriminate.
    - destruct (cell_parts d c) as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & fc & _).
      rewrite fe in fc. unfold cell_companion_ty in fc. discriminate. }
  cbn [orb] in entry. cbv beta iota in entry.
  destruct (at_base q E T0) as [[|]|] eqn:abt; [exact entry| |discriminate].
  exfalso. revert cb0. destruct (lookup E (S i)) as [[|? ? ?]|]; try discriminate.
  destruct (negb (source_ok q E Sx0) || unbased q E Sx0); discriminate.
Qed.
Lemma cell_base_none i : q <= i -> cell_base q E i = None -> cell_base q (uctx E) i = None.
Proof.
  intros qi cb. destruct (cell_base q (uctx E) i) as [x|] eqn:cu; [|reflexivity]. exfalso.
  revert cu. unfold cell_base. replace (negb (Nat.leb q i)) with false by (symmetry; now apply negb_false_iff, Nat.leb_le).
  rewrite u_lookup. destruct (lookup E i) as [A|] eqn:fe; [|discriminate]. cbn [option_map].
  pose proof (entries_lookup q E E ms i A ok qi fe) as entry.
  destruct A as [|[|[|] Sx0 T0] u0 v0]; try discriminate.
  change (uty (arr (arr star Sx0 T0) u0 v0)) with (arr (arr star (utm Sx0) (utm T0)) (utm u0) (utm v0)).
  destruct (utm u0) as [ia| | |] eqn:uu; try discriminate. destruct (utm v0) as [ib| | |] eqn:uv; try discriminate.
  rewrite u_lookup. destruct (lookup E (S i)) as [C|] eqn:fc; [|discriminate]. cbn [option_map].
  intros cu. unfold entry_ok in entry.
  destruct (is_struct q E i) eqn:ns.
  { destruct (struct_star i ns) as (? & ? & fs). rewrite fe in fs. discriminate. }
  destruct (is_companion eqk q E ms i) eqn:c.
  { destruct i as [|d]; [discriminate|]. cbn [is_companion] in c. apply orb_true_iff in c as [c|c].
    - destruct (companion_parts d c) as (Sd & kd & Bd & db & _ & _ & _ & sok & fd & _ & _ & free & _).
      rewrite fe in fd. unfold companion_ty in fd. injection fd as _ _ _ ev.
      assert (low : ib < q).
      { unfold before_base in ev. apply negb_true_iff in free.
        destruct Sd as [j| | |]; [destruct (sort_base q E j) eqn:sbj|..].
        1: { subst v0. unfold comp, composition in uv. discriminate. }
        all: subst v0; destruct (Nat.ltb ib q) eqn:l; [now apply Nat.ltb_lt|];
             apply Nat.ltb_ge in l; rewrite (uses_var q db ib uv l) in free; discriminate. }
      revert cu. destruct C as [|? ? ?]; [discriminate|]. destruct (negb (source_ok q (uctx E) (utm Sx0)) || unbased q (uctx E) (utm Sx0)); [discriminate|].
      rewrite (op_base_low (uctx E) q ib low).
      destruct (at_base q (uctx E) (utm T0)) as [[|]|]; [destruct (op_base q (uctx E) ia) as [[[[? ?] ?] ?]|]|..]; discriminate.
    - destruct (cell_parts d c) as (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & fd & _).
      rewrite fe in fd. unfold cell_companion_ty in fd. discriminate. }
  cbn [orb] in entry. cbv beta iota in entry.
  destruct (at_base q E T0) as [x0|] eqn:abt; [|discriminate].
  destruct (at_base_is_var T0 x0 abt) as [k ->]. change (utm (var k)) with (@var K k) in cu.
  rewrite at_base_var, abt in cu. destruct x0 as [Bt|].
  - destruct (cell_parts i entry) as (? & ? & ? & ? & ? & ? & ? & ? & cb' & _). rewrite cb in cb'. discriminate.
  - revert cu. destruct C as [|? ? ?]; [discriminate|]. destruct (negb (source_ok q (uctx E) (utm Sx0)) || unbased q (uctx E) (utm Sx0)); discriminate.
Qed.

Lemma u_cell_base_premises : map (unfold_premise sig defs) (flat_map (fun '(i, m) =>
    match m, cell_base q E i with
    | inv, Some (Sx, T, B, ia, ib, ab, bb, beta) =>
        [has_tm (take q E) (below q ms) beta (arr (arr star (src_base q E Sx) B) ab bb) [inv]]
    | _, _ => []
    end) ms) = flat_map (fun '(i, m) =>
    match m, cell_base q (uctx E) i with
    | inv, Some (Sx, T, B, ia, ib, ab, bb, beta) =>
        [has_tm (take q (uctx E)) (below q ms) beta (arr (arr star (src_base q (uctx E) Sx) B) ab bb) [inv]]
    | _, _ => []
    end) ms.
Proof.
  apply map_flat_map_ext. intros [i m] _. cbv beta iota. destruct m; try reflexivity.
  destruct (Nat.leb q i) eqn:qi.
  2: { apply Nat.leb_gt in qi. unfold cell_base. replace (Nat.leb q i) with false by (symmetry; now apply Nat.leb_gt). reflexivity. }
  apply Nat.leb_le in qi.
  destruct (cell_base q E i) as [x|] eqn:cb.
  2: { now rewrite (cell_base_none i qi cb). }
  pose proof (cell_base_ok i x cb) as cok.
  destruct (cell_parts i cok) as (Sx & k & b & ia & ib & ab & bb & beta & cb' & _ & _ & sok & _).
  rewrite cb in cb'. injection cb' as ->.
  rewrite (u_cell_base i cok _ _ _ _ _ _ _ _ cb).
  cbn [map unfold_premise]. rewrite u_take, !u_arr_ty, (u_src_base Sx sok). reflexivity.
Qed.

Lemma u_base_premises : marks_ok q E ms = true ->
  map (unfold_premise sig defs) (base_premises q E ms) = base_premises q (uctx E) ms.
Proof.
  intros mok. unfold base_premises. rewrite map_app, u_cell_base_premises. f_equal.
  apply map_flat_map_ext. intros [i m] inm.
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
  assert (nc : is_companion eqk q E ms d = false) by exact (not_companion_star q E ms d _ _ found).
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

Lemma u_fix_parts P q v E ms d W c T : positive eqk q E ms = true ->
  fix_parts brep P q v E ms d = Some (W, c, T) ->
  fix_parts brep (uctx P) q (usub v) (uctx E) ms d = Some (utm W, utm c, utm T).
Proof.
  intros pos. unfold fix_parts. rewrite u_len.
  destruct (negb (Nat.leb q d)); [discriminate|].
  rewrite u_lookup. destruct (lookup E d) as [[|[|] [j| | |] [t| | |]]|]; try discriminate.
  cbn [option_map]. rewrite u_arr_ty. change (utm (var j)) with (@var K j). change (utm (var t)) with (@var K t).
  cbn [unfold_ty]. rewrite u_sort_at.
  destruct (sort_at q E j && Nat.ltb t q) eqn:g; [|discriminate]. intros [= <- <- <-].
  apply andb_true_iff in g as [sj _].
  assert (dj : declaration eqk q j E ms = true) by (unfold declaration; now rewrite pos, sj).
  rewrite (u_forall _ _ _ _ _ dj), u_comp, (u_forall _ _ _ _ _ dj), (u_leg _ _ _ _ _ dj), u_model, !u_sub_lookup.
  reflexivity.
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
  - destruct (fix_parts brep c q s c0 m0 i) as [[[W c'] T]|] eqn:parts; [|discriminate].
    destruct (positive eqk q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    rewrite (u_fix_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
  - destruct (fix_parts brep c q s c0 m0 i) as [[[W c'] T]|] eqn:parts; [|discriminate].
    destruct (positive eqk q c0 m0 && Nat.eqb p (len c) && Nat.eqb (sub_len K s) q) eqn:ok; [|discriminate].
    intros [= <-]. rewrite !andb_true_iff in ok. destruct ok as [[d1 d2] d3].
    assert (fix_free : defs (brep (mk_brep b_op_fix p q i)) = None)
      by free_name (d_ctx c m (d_ctx c0 m0 (d_sub s d_nil))).
    rewrite (u_fix_parts _ _ _ _ _ _ _ _ _ d1 parts).
    rewrite (u_positive _ _ _ d1), u_len, u_sub_len, d2, d3. finish.
Qed.

End Natural.
