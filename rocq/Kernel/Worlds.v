From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia PArith.BinPos.
From CaTTExp Require Import TypingWith Weakening Subst DerivedWithBase GraySupport GrayMarks GrayMarksSubst
  Kernel.Rules.
Import ListNotations.

(* Mark lists are compared by what they grant: grpd_h grants every higher grade. *)
Definition mark_test (tag : mark) : mark -> bool :=
  match tag with inv => is_inv | ps_mark => is_ps | grpd h => grpd_le h | scheme n => is_scheme n
  | mix lo gap hi => is_mix lo gap hi end.
Definition granted ms i tag := has_mark (mark_test tag) ms i.
Definition marks_le (ms ns : marks) := forall i tag, In (i, tag) ms -> granted ns i tag = true.

Lemma mark_test_refl tag : mark_test tag tag = true.
Proof. destruct tag; cbn; rewrite ?Nat.leb_refl, ?Pos.eqb_refl, ?Nat.eqb_refl; reflexivity. Qed.

Lemma mark_test_trans a b c :
  mark_test a b = true -> mark_test b c = true -> mark_test a c = true.
Proof.
  destruct a, b; cbn; try discriminate; destruct c; cbn; try discriminate; try trivial.
  - rewrite !Nat.leb_le. lia.
  - rewrite !Pos.eqb_eq. intros -> ->. reflexivity.
  - rewrite !andb_true_iff, !Nat.eqb_eq. intros (-> & -> & ->) (-> & -> & ->). auto.
Qed.

Lemma has_mark_at test ms i :
  has_mark test ms i = true <-> exists tag, In (i, tag) ms /\ test tag = true.
Proof.
  unfold has_mark. rewrite existsb_exists. split.
  - intros ([j tag] & present & checked).
    apply andb_true_iff in checked as [index checked].
    apply Nat.eqb_eq in index. subst j. now exists tag.
  - intros (tag & present & checked). exists (i, tag). split; [exact present|].
    now rewrite Nat.eqb_refl.
Qed.

Lemma granted_in ms i tag : In (i, tag) ms -> granted ms i tag = true.
Proof. intros present. apply has_mark_at. exists tag. now rewrite mark_test_refl. Qed.

Lemma granted_mono ms ns i tag :
  marks_le ms ns -> granted ms i tag = true -> granted ns i tag = true.
Proof.
  intros le yes. apply has_mark_at in yes as (stronger & present & test).
  apply le, has_mark_at in present as (given & present & test').
  apply has_mark_at. exists given. split; [exact present|].
  now apply (mark_test_trans tag stronger given).
Qed.

Lemma marks_le_refl ms : marks_le ms ms.
Proof. intros i tag. apply granted_in. Qed.

Lemma marks_le_app_both a b c d : marks_le a c -> marks_le b d -> marks_le (a ++ b) (c ++ d).
Proof.
  intros left right i tag present. unfold granted, has_mark. rewrite existsb_app.
  apply orb_true_iff. apply in_app_iff in present as [yes|yes];
    [left; exact (left i tag yes)|right; exact (right i tag yes)].
Qed.

(* A premise is a closed judgment, but its marks are those of its instance at
   the occurrence that uses it. A world says which instance is meant: every
   variable has a value, which is a term with variables below [size]. [given]
   lists inv and ps marks of the variables, and [ambient] lists marks of the
   variables in the values. At the top every value is the variable itself. *)
Record world K := { given : marks; ambient : marks; size : nat; values : Sub K }.
Arguments given {K} _.
Arguments ambient {K} _.
Arguments size {K} _.
Arguments values {K} _.

(* Marks that a former gives to terms in which it occurs, such as composites
   that end in the inclusion of a full sub-object. They read the instance of a
   term at the occurrence. A cell comes with its type, an object with the marks
   of the variables. *)
Record hooks K := { cell_hook : Tm K -> Ty K -> verdict; object_hook : marks -> Tm K -> list nat }.
Arguments cell_hook {K} _ _ _.
Arguments object_hook {K} _ _ _.

(* The formers of a kernel. [evidence] gives marks that a derivation supplies
   for a term of a context, beside those that the kernel finds by itself. *)
Record formers K := {
  rule_of : K -> Data K -> option (rule K);
  hook : option (hooks K);
  evidence : world K -> Ctx K -> Tm K -> verdict
}.
Arguments rule_of {K} _ _ _.
Arguments hook {K} _.
Arguments evidence {K} _ _ _ _.

Definition no_evidence {K} (w : world K) (G : Ctx K) (t : Tm K) := no_marks.
Definition with_evidence {K} (kit : formers K) ex : formers K :=
  {| rule_of := rule_of kit; hook := hook kit; evidence := ex |}.
Definition without_evidence {K} (kit : formers K) := with_evidence kit no_evidence.

Section Hooks.
Context {K : Type}.

Definition join u v := {| jinv := jinv u || jinv v; jps := jps u || jps v |}.
Definition cell_marks (h : option (hooks K)) t A :=
  match h with Some h => cell_hook h t A | None => no_marks end.

(* The grades h for which a term is an object that is grpd_h *)
Definition declared_grades (ms : marks) (t : Tm K) : list nat :=
  match t with
  | var x => flat_map (fun '(y, tag) =>
      match tag with grpd h => if Nat.eqb x y then [h] else [] | _ => [] end) ms
  | _ => []
  end.
(* Object marks are telescopes (spec chapter 3, §3.2; ledger S90(o)): no rule
   decides them. So the grades the judgment reads are the declared ones only,
   the grpd tags on variables, which stand for each variable's datum. A hook's
   [object_hook] is not read here. It is the table of data that the formers'
   definitions build (Kernel/ObjectGrades.v), which evidence supplies. *)
Definition object_grades (h : option (hooks K)) ms t : list nat := declared_grades ms t.

(* Object grades are upper bounds, so a smaller one says more. *)
Definition grades_le (gs hs : list nat) := forall g, In g gs -> exists g', g' <= g /\ In g' hs.

Lemma grades_refl gs : grades_le gs gs.
Proof. intros g here. now exists g. Qed.
Lemma grades_trans gs hs ks : grades_le gs hs -> grades_le hs ks -> grades_le gs ks.
Proof.
  intros one two g here. apply one in here as (g' & less & here). apply two in here as (h & less' & here).
  exists h. split; [lia|exact here].
Qed.
Lemma grades_app gs hs ks js : grades_le gs ks -> grades_le hs js -> grades_le (gs ++ hs) (ks ++ js).
Proof.
  intros one two g here. apply in_app_iff in here as [here|here];
    [apply one in here as (h & less & here)|apply two in here as (h & less & here)];
    exists h; (split; [exact less|]); apply in_app_iff; auto.
Qed.

Lemma declared_at ms (t : Tm K) g :
  In g (declared_grades ms t) <-> exists x, t = var x /\ In (x, grpd g) ms.
Proof.
  split.
  - destruct t as [x| | |]; cbn [declared_grades]; try contradiction.
    rewrite in_flat_map. intros ([y m] & present & chosen).
    destruct m as [| |h| |]; try contradiction.
    destruct (Nat.eqb x y) eqn:same; [|contradiction].
    apply Nat.eqb_eq in same. subst y. destruct chosen as [<-|[]]. now exists x.
  - intros (x & -> & present). cbn [declared_grades]. rewrite in_flat_map.
    exists (x, grpd g). split; [exact present|]. rewrite Nat.eqb_refl. now left.
Qed.

(* A substitution that keeps the object marks of the variables *)
Definition keeps_objects h ms ns (r : Sub K) := forall x g, x < sub_len K r -> In (x, grpd g) ms ->
  exists g', g' <= g /\ In g' (object_grades h ns (sub_lookup K r x)).

(* A hook of a larger kernel gives at least the marks of the smaller one's. *)
Record hook_le (h h' : option (hooks K)) : Prop := {
  cells_le : forall t A, verdict_le (cell_marks h t A) (cell_marks h' t A);
  hook_grades_le : forall ms t, grades_le (object_grades h ms t) (object_grades h' ms t)
}.
Lemma hook_le_refl h : hook_le h h.
Proof. split; intros; [split; intros yes; exact yes|apply grades_refl]. Qed.

(* What a hook has to satisfy: its marks survive substitution. *)
Record hook_stable (h : option (hooks K)) : Prop := {
  cells_stable : forall r t A, scoped_tm (sub_len K r) t -> scoped_ty (sub_len K r) A ->
    verdict_le (cell_marks h t A) (cell_marks h (subst_tm K t r) (subst_ty A r));
  objects_stable : forall ms ns r t, scoped_tm (sub_len K r) t -> keeps_objects h ms ns r ->
    grades_le (object_grades h ms t) (object_grades h ns (subst_tm K t r))
}.

(* Declared grades move along any substitution that keeps them, whatever the hook. *)
Lemma objects_move (h : option (hooks K)) ms ns r t : scoped_tm (sub_len K r) t -> keeps_objects h ms ns r ->
  grades_le (object_grades h ms t) (object_grades h ns (subst_tm K t r)).
Proof.
  intros scope kept g here. unfold object_grades in here.
  apply declared_at in here as (x & -> & here). now apply (kept x).
Qed.

Lemma no_hook_stable : hook_stable None.
Proof.
  split; [split; intros [=]|]. apply objects_move.
Qed.
End Hooks.

Section Worlds.
Context (sig : Signature).
Local Notation K := (constants sig).
Context (kit : formers K).

Definition top ms n := {| given := ms; ambient := ms; size := n; values := id_sub_n K n |}.
Definition room w := sub_len K (values w).

(* The first p entries of a premise context are parameters, and have the values
   r. The other entries are new variables. *)
Fixpoint view n (r : Sub K) p m : nat * Sub K :=
  match m with
  | 0 => (n, sub_empty)
  | S m => let (n', r') := view n r p m in
           if Nat.ltb m p then (n', sub_extend r' (sub_lookup K r m))
           else (S n', sub_extend r' (var n'))
  end.

Lemma view_len n r p m : sub_len K (snd (view n r p m)) = m.
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [view]. destruct (view n r p m) as [n' r'].
  cbn [snd] in IH. destruct (Nat.ltb m p); cbn [snd sub_len]; now rewrite IH.
Qed.

Lemma view_size n r p m : fst (view n r p m) = n + (m - p).
Proof.
  induction m as [|m IH]; [cbn; lia|]. cbn [view]. destruct (view n r p m) as [n' r'].
  cbn [fst] in IH. destruct (Nat.ltb m p) eqn:test; cbn [fst];
    [apply Nat.ltb_lt in test|apply Nat.ltb_ge in test]; lia.
Qed.

Lemma view_lookup n r p m i : i < m -> sub_lookup K (snd (view n r p m)) i =
  if Nat.ltb i p then sub_lookup K r i else var (n + (i - p)).
Proof.
  induction m as [|m IH]; [lia|]. intros bound. pose proof (view_len n r p m) as length.
  pose proof (view_size n r p m) as fresh. cbn [view]. destruct (view n r p m) as [n' r'].
  cbn [fst snd] in *. destruct (Nat.eq_dec i m) as [->|other].
  - destruct (Nat.ltb m p); cbn [snd sub_lookup]; rewrite length, Nat.eqb_refl; [reflexivity|now subst n'].
  - assert (test : Nat.eqb i m = false) by now apply Nat.eqb_neq.
    destruct (Nat.ltb m p); cbn [snd sub_lookup]; rewrite length, test; apply IH; lia.
Qed.

Lemma lookups_scoped n (s : Sub K) :
  (forall i, i < sub_len K s -> scoped_tm n (sub_lookup K s i)) -> scoped_sub n s.
Proof.
  induction s as [|s IH t]; intros each; [exact I|]. cbn [scoped_sub]. split.
  - apply IH. intros i bound. specialize (each i). cbn [sub_len sub_lookup] in each.
    replace (Nat.eqb i (sub_len K s)) with false in each by (symmetry; apply Nat.eqb_neq; lia).
    apply each. lia.
  - specialize (each (sub_len K s)). cbn [sub_len sub_lookup] in each. rewrite Nat.eqb_refl in each.
    apply each. lia.
Qed.

(* Substitutions are used through their values. *)
Lemma subst_agree n (s r : Sub K) : (forall i, i < n -> sub_lookup K s i = sub_lookup K r i) ->
  (forall A, scoped_ty n A -> subst_ty A s = subst_ty A r) /\
  (forall t, scoped_tm n t -> subst_tm K t s = subst_tm K t r) /\
  (forall G : Ctx K, True) /\
  (forall x, scoped_sub n x -> compose K x s = compose K x r).
Proof.
  intros same. apply syntax_ind; cbn [scoped_ty scoped_tm scoped_sub subst_ty subst_tm compose];
    intros; try exact I; try reflexivity;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; first [now apply same|f_equal; auto].
Qed.

Lemma id_sub_scoped n m : n <= m -> scoped_sub m (id_sub_n K n).
Proof.
  intros bound. apply lookups_scoped. intros i below. rewrite id_sub_len in below.
  rewrite lookup_id_sub. cbn [scoped_tm]. lia.
Qed.

(* Marks of the new variables, which are numbered from n on *)
Definition view_marks n p (ms ns : marks) : marks :=
  filter (fun '(i, _) => Nat.ltb i n) ms ++
  map (fun '(i, tag) => (n + (i - p), tag)) (filter (fun '(i, _) => Nat.leb p i) ns).

(* The instance that w' describes, after s, is a further instance of w's. *)
Record carried_by (w : world K) (s : Sub K) (w' : world K) (r : Sub K) : Prop := {
  move_len : sub_len K r = size w;
  move_scoped : scoped_sub (size w') r;
  move_objects : keeps_objects (hook kit) (ambient w) (ambient w') r;
  values_scoped : scoped_sub (size w) (values w);
  source_len : room w <= sub_len K s;
  source_scoped : scoped_sub (room w') s;
  same_values : forall i, i < room w ->
    subst_tm K (sub_lookup K (values w) i) r = subst_tm K (sub_lookup K s i) (values w')
}.
Definition carries w s w' := exists r, carried_by w s w' r.

Lemma carried_terms w s w' r : carried_by w s w' r ->
  (forall A, scoped_ty (room w) A -> subst_ty (subst_ty A (values w)) r = subst_ty (subst_ty A s) (values w')) /\
  (forall t, scoped_tm (room w) t -> subst_tm K (subst_tm K t (values w)) r = subst_tm K (subst_tm K t s) (values w')).
Proof.
  intros [lens scoped_move objects scoped more source same].
  assert (agree : forall i, i < room w ->
    sub_lookup K (compose K (values w) r) i = sub_lookup K (compose K s (values w')) i).
  { intros i bound. rewrite !lookup_compose by (unfold room in *; lia). now apply same. }
  destruct (subst_agree _ _ _ agree) as [tys [tms _]].
  destruct (scoped_mono (K:=K) (room w) (sub_len K s)) as [mono_ty [mono_tm _]].
  split; intros x here.
  - rewrite !subst_ty_assoc; [now apply tys|now apply mono_ty|exact here].
  - rewrite !subst_tm_assoc; [now apply tms|now apply mono_tm|exact here].
Qed.

Lemma carries_top ms n (s : Sub K) w' :
  n <= sub_len K s -> scoped_sub (room w') s -> scoped_sub (size w') (values w') ->
  (forall i g, i < n -> In (i, grpd g) ms -> exists g', g' <= g /\
    In g' (object_grades (hook kit) (ambient w') (subst_tm K (sub_lookup K s i) (values w')))) ->
  carries (top ms n) s w'.
Proof.
  intros long scoped good kept.
  assert (at_i : forall i, i < n ->
    sub_lookup K (snd (view 0 (compose K s (values w')) n n)) i = subst_tm K (sub_lookup K s i) (values w')).
  { intros i bound. rewrite view_lookup by exact bound.
    replace (Nat.ltb i n) with true by (symmetry; now apply Nat.ltb_lt). apply lookup_compose. lia. }
  exists (snd (view 0 (compose K s (values w')) n n)). split; cbn [top size values given ambient].
  - apply view_len.
  - apply lookups_scoped. rewrite view_len. intros i bound. rewrite at_i by exact bound.
    apply (subst_scoped (size w') (values w') good). apply scoped_lookup; [lia|exact scoped].
  - intros i g bound here. rewrite view_len in bound. rewrite at_i by exact bound. now apply kept.
  - now apply id_sub_scoped.
  - unfold room. cbn [top values]. now rewrite id_sub_len.
  - exact scoped.
  - intros i bound. unfold room in bound. cbn [top values] in bound. rewrite id_sub_len in bound.
    rewrite lookup_id_sub. cbn [subst_tm]. now apply at_i.
Qed.

Definition stays w w' := carries w (id_sub_n K (room w)) w'.

Lemma keeps_same ms n : keeps_objects (hook kit) ms ms (id_sub_n K n).
Proof.
  intros x g _ here. rewrite lookup_id_sub. exists g. split; [lia|]. unfold object_grades.
  apply declared_at. now exists x.
Qed.

(* Moving to another instance does not read the marks in [given]. *)
Lemma stays_marked ms w : scoped_sub (size w) (values w) ->
  stays {| given := ms; ambient := ambient w; size := size w; values := values w |} w.
Proof.
  intros scoped. exists (id_sub_n K (size w)). split; auto.
  - apply id_sub_len.
  - now apply id_sub_scoped.
  - apply keeps_same.
  - now rewrite id_sub_len.
  - now apply id_sub_scoped.
  - intros i _. rewrite lookup_id_sub. cbn [subst_tm]. apply (subst_identity (size w)).
Qed.

Lemma stays_refl w : scoped_sub (size w) (values w) -> stays w w.
Proof. intros scoped. pose proof (stays_marked (given w) w scoped) as result. now destruct w. Qed.

Lemma stays_top ms n w : n <= room w -> scoped_sub (size w) (values w) ->
  (forall i g, i < n -> In (i, grpd g) ms -> exists g', g' <= g /\
    In g' (object_grades (hook kit) (ambient w) (sub_lookup K (values w) i))) ->
  stays (top ms n) w.
Proof.
  intros bound good kept. unfold stays, room at 1. cbn [top values]. rewrite id_sub_len.
  apply carries_top; [now rewrite id_sub_len|now apply id_sub_scoped|exact good|].
  intros i g below here. rewrite lookup_id_sub. cbn [subst_tm]. now apply kept.
Qed.

(* Extending an instance by new variables *)
Definition extend_move (r : Sub K) n' k := snd (view n' r (sub_len K r) (sub_len K r + k)).
Definition viewed ms w p m ns := let v := view (size w) (values w) p m in
  {| given := ms; ambient := view_marks (size w) p (ambient w) ns; size := fst v; values := snd v |}.

Context (stable : hook_stable (hook kit)).

(* Marks of variables that do not occur make no difference. *)
Lemma ambient_view n p ms ns t : scoped_tm n t ->
  grades_le (object_grades (hook kit) ms t) (object_grades (hook kit) (view_marks n p ms ns) t).
Proof.
  intros scope. pose proof (objects_stable _ stable ms (view_marks n p ms ns) (id_sub_n K n) t) as le.
  rewrite id_sub_len, (proj1 (proj2 (subst_identity n))) in le. apply le; [exact scope|].
  intros x g below here. rewrite id_sub_len in below. rewrite lookup_id_sub.
  exists g. split; [lia|]. unfold object_grades. apply declared_at. exists x. split; [reflexivity|].
  apply in_app_iff. left. apply filter_In. split; [exact here|now apply Nat.ltb_lt].
Qed.

Lemma carries_view w w' ms ms' ns p m : stays w w' -> p <= room w ->
  stays (viewed ms w p m ns) (viewed ms' w' p m ns).
Proof.
  intros (r & [lens scoped_move objects scoped more source same]) enough. rewrite id_sub_len in more.
  assert (wide : room w <= room w').
  { destruct (Nat.eq_dec (room w) 0) as [->|some]; [lia|].
    assert (last : scoped_tm (room w') (sub_lookup K (id_sub_n K (room w)) (room w - 1))).
    { apply scoped_lookup; [rewrite id_sub_len; lia|exact source]. }
    rewrite lookup_id_sub in last. cbn [scoped_tm] in last. lia. }
  assert (old : forall k j, j < sub_len K r -> sub_lookup K (extend_move r (size w') k) j = sub_lookup K r j).
  { intros k j below. unfold extend_move. rewrite view_lookup by lia.
    now replace (Nat.ltb j (sub_len K r)) with true by (symmetry; now apply Nat.ltb_lt). }
  assert (new : forall k j, sub_len K r <= j -> j < sub_len K r + k ->
    sub_lookup K (extend_move r (size w') k) j = var (size w' + (j - sub_len K r))).
  { intros k j above below. unfold extend_move. rewrite view_lookup by lia.
    now replace (Nat.ltb j (sub_len K r)) with false by (symmetry; now apply Nat.ltb_ge). }
  exists (extend_move r (size w') (m - p)). unfold stays, carries, room, viewed. cbn [values size].
  rewrite ?view_len, ?view_size.
  split; unfold room; cbn [values size ambient]; rewrite ?view_len, ?view_size, ?id_sub_len.
  - unfold extend_move. rewrite view_len, lens. lia.
  - apply lookups_scoped. intros j below. unfold extend_move in below. rewrite view_len in below.
    destruct (Nat.lt_ge_cases j (sub_len K r)) as [here|here].
    + rewrite old by exact here. apply (scoped_mono (size w')); [now apply scoped_lookup|lia].
    + rewrite new by (exact here || exact below). cbn [scoped_tm]. lia.
  - intros x g below here. unfold extend_move in below. rewrite view_len in below.
    unfold view_marks in here. apply in_app_iff in here as [here|here].
    + apply filter_In in here as [here test]. apply Nat.ltb_lt in test. rewrite old by lia.
      apply (objects x g) in here as (g' & less & here); [|lia].
      apply (ambient_view (size w') p _ ns) in here as (h & less' & here);
        [exists h; split; [lia|exact here]|apply scoped_lookup; [lia|exact scoped_move]].
    + apply in_map_iff in here as ([i tag] & [= <- ->] & here). rewrite new by (rewrite ?lens; lia).
      exists g. split; [lia|]. unfold object_grades. apply declared_at.
      eexists. split; [reflexivity|]. apply in_app_iff. right. apply in_map_iff.
      exists (i, grpd g). split; [|exact here]. f_equal. lia.
  - apply lookups_scoped. rewrite view_len. intros i bound. rewrite view_lookup by exact bound.
    destruct (Nat.ltb i p) eqn:test; [|cbn [scoped_tm]; apply Nat.ltb_ge in test; lia].
    apply Nat.ltb_lt in test.
    apply (scoped_mono (size w)); [apply scoped_lookup; [unfold room in *; lia|exact scoped]|lia].
  - lia.
  - now apply id_sub_scoped.
  - intros i bound. rewrite lookup_id_sub. cbn [subst_tm]. rewrite !view_lookup by exact bound.
    destruct (Nat.ltb i p) eqn:test; [apply Nat.ltb_lt in test|apply Nat.ltb_ge in test].
    + specialize (same i ltac:(unfold room in *; lia)). rewrite lookup_id_sub in same. cbn [subst_tm] in same.
      rewrite <- same.
      apply (proj1 (proj2 (subst_agree (size w) _ r (fun j below => old _ j ltac:(lia))))).
      apply scoped_lookup; [unfold room in *; lia|exact scoped].
    + cbn [subst_tm]. rewrite new by lia. f_equal. lia.
Qed.

Lemma viewed_scoped ms w p m ns : scoped_sub (size w) (values w) -> p <= room w ->
  scoped_sub (size (viewed ms w p m ns)) (values (viewed ms w p m ns)).
Proof.
  intros scoped enough. unfold viewed. cbn [size values]. rewrite view_size.
  apply lookups_scoped. rewrite view_len. intros i bound. rewrite view_lookup by exact bound.
  destruct (Nat.ltb i p) eqn:test; [|cbn [scoped_tm]; apply Nat.ltb_ge in test; lia].
  apply Nat.ltb_lt in test.
  apply (scoped_mono (size w)); [apply scoped_lookup; [unfold room in *; lia|exact scoped]|lia].
Qed.

(* A premise context whose marks the parameters have is a stronger world than
   the same context at the top. *)
Lemma stays_viewed ms w p m ns : scoped_sub (size w) (values w) -> p <= room w ->
  (forall i g, i < p -> In (i, grpd g) ns -> exists g', g' <= g /\
    In g' (object_grades (hook kit) (ambient w) (sub_lookup K (values w) i))) ->
  stays (top ns m) (viewed ms w p m ns).
Proof.
  intros scoped enough kept. apply stays_top.
  - unfold room, viewed. cbn [values]. now rewrite view_len.
  - now apply viewed_scoped.
  - intros i g below here. unfold viewed. cbn [ambient values]. rewrite view_lookup by exact below.
    destruct (Nat.ltb i p) eqn:test; [apply Nat.ltb_lt in test|apply Nat.ltb_ge in test].
    + apply (kept i g test) in here as (g' & le & here).
      apply (ambient_view (size w) p _ ns) in here as (h & le' & here);
        [exists h; split; [lia|exact here]|apply scoped_lookup; [unfold room in *; lia|exact scoped]].
    + exists g. split; [lia|]. unfold object_grades. apply declared_at. eexists. split; [reflexivity|].
      apply in_app_iff. right. apply in_map_iff. exists (i, grpd g). split; [reflexivity|].
      apply filter_In. split; [exact here|now apply Nat.leb_le].
Qed.

Fixpoint tabulate (f : nat -> Tm K) m : Sub K :=
  match m with 0 => sub_empty | S m => sub_extend (tabulate f m) (f m) end.
Lemma tabulate_len f m : sub_len K (tabulate f m) = m.
Proof. induction m; cbn [tabulate sub_len]; congruence. Qed.
Lemma tabulate_lookup f m i : i < m -> sub_lookup K (tabulate f m) i = f i.
Proof.
  induction m as [|m IH]; [lia|]. intros bound. cbn [tabulate sub_lookup]. rewrite tabulate_len.
  destruct (Nat.eqb i m) eqn:test; [apply Nat.eqb_eq in test; now subst|].
  apply Nat.eqb_neq in test. apply IH. lia.
Qed.

(* The world of an application, seen from the arity: the parameters are
   already the arguments, and the substitution gives the other entries. *)
Lemma carries_viewed ms ms' w (s : Sub K) p ns : scoped_sub (size w) (values w) ->
  scoped_sub (room w) s -> p <= sub_len K s ->
  (forall i g, i < sub_len K s -> In (i, grpd g) ns -> exists g', g' <= g /\
    In g' (object_grades (hook kit) (ambient w) (subst_tm K (sub_lookup K s i) (values w)))) ->
  carries (viewed ms {| given := ms'; ambient := ambient w; size := size w; values := compose K s (values w) |}
    p (sub_len K s) ns) s w.
Proof.
  intros scoped scope enough kept. set (n := size w). set (m := sub_len K s).
  set (r := tabulate (fun i => if Nat.ltb i n then var i
    else subst_tm K (sub_lookup K s (p + (i - n))) (values w)) (n + (m - p))).
  assert (good : scoped_sub n (compose K s (values w))) by now apply (subst_scoped n (values w)).
  assert (old : forall i, i < n -> sub_lookup K r i = var i).
  { intros i below. unfold r. rewrite tabulate_lookup by lia.
    now replace (Nat.ltb i n) with true by (symmetry; now apply Nat.ltb_lt). }
  assert (new : forall i, p <= i -> i < m ->
    sub_lookup K r (n + (i - p)) = subst_tm K (sub_lookup K s i) (values w)).
  { intros i above below. unfold r. rewrite tabulate_lookup by lia.
    replace (Nat.ltb (n + (i - p)) n) with false by (symmetry; apply Nat.ltb_ge; lia).
    now replace (p + (n + (i - p) - n)) with i by lia. }
  assert (each : forall i, i < m -> scoped_tm n (subst_tm K (sub_lookup K s i) (values w))).
  { intros i below. apply (subst_scoped n (values w) scoped). now apply scoped_lookup. }
  exists r. unfold viewed. cbn [size values ambient]. split; unfold room; cbn [size values ambient];
    rewrite ?view_len, ?view_size.
  - apply tabulate_len.
  - apply lookups_scoped. unfold r at 1. rewrite tabulate_len. intros i below.
    destruct (Nat.lt_ge_cases i n) as [here|here]; [now rewrite old|].
    replace i with (n + ((p + (i - n)) - p)) by lia. rewrite new by lia. apply each. lia.
  - intros x g fits here. unfold r in fits. rewrite tabulate_len in fits.
    unfold view_marks in here. apply in_app_iff in here as [here|here].
    + apply filter_In in here as [here test]. apply Nat.ltb_lt in test. rewrite old by exact test.
      exists g. split; [lia|]. unfold object_grades. apply declared_at. now exists x.
    + apply in_map_iff in here as ([i tag] & [= <- ->] & here). apply filter_In in here as [here test].
      apply Nat.leb_le in test. fold n in fits |- *. rewrite new by lia. apply kept; [fold m; lia|exact here].
  - set (env := {| given := ms'; ambient := ambient w; size := n; values := compose K s (values w) |}).
    assert (wide : p <= room env) by (unfold room; cbn [env values]; now rewrite compose_length).
    pose proof (viewed_scoped ms env p m ns good wide) as result. unfold viewed in result.
    cbn [env size values] in result. now rewrite view_size in result.
  - lia.
  - exact scope.
  - intros i below. rewrite view_lookup by exact below.
    destruct (Nat.ltb i p) eqn:test; [apply Nat.ltb_lt in test|apply Nat.ltb_ge in test].
    + rewrite lookup_compose by exact below.
      rewrite (proj1 (proj2 (subst_agree n r (id_sub_n K n)
        (fun j here => eq_trans (old j here) (eq_sym (lookup_id_sub n j))))) _ (each i below)).
      apply (subst_identity n).
    + cbn [subst_tm]. now apply new.
Qed.
End Worlds.
