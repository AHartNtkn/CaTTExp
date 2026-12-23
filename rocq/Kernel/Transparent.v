From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import TypingWith CheckWith Subst DerivedWithBase GrayMarks GrayMarksSubst Kernel.Rules Kernel.Worlds
  Kernel.Marks Kernel.Typing Kernel.Substitution Kernel.Definitions Kernel.Registry Kernel.Names Kernel.Library.
Import ListNotations.

(* A checker that identifies a definition with its body.

   In Kernel/Library.v a definition is opaque: a type that mentions its name
   differs from one that mentions its body. Here two terms count as equal when
   they agree after unfolding ([conv]), so a definition is an abbreviation. This
   adds no equality to the theory. [upto_sound] says that an accepted term, with
   every definition unfolded, is typed in the kernel without definitions, where
   types are compared as syntax. The unfolded term is never computed.

   Formers with premises are not covered: a table of this kind uses (DES) and
   earlier definitions. A coherence's own data still mentions no definition. *)
Local Notation K := kernel_name.
Local Notation plain_kernel := (kernel_formers no_definitions).

(* Every name is new, and is defined before it is used. *)
Fixpoint covered_library (es : list entry) : bool :=
  match es with
  | [] => true
  | (key, q) :: rest => covered_library rest && (negb (is_some (find_entry rest key)) &&
      (covered_ctx kernel_names reserved_name (interfaces rest) (asked_arity _ q) &&
      (covered_ty kernel_names reserved_name (interfaces rest) (asked_result _ q) &&
       covered_tm kernel_names reserved_name (interfaces rest) (asked_body _ q))))
  end.

Definition unfolded_entry (es : list entry) (q : request kernel_names) : definition kernel_names :=
  {| def_arity := asked_arity _ q; def_marks := asked_marks _ q; def_result := asked_result _ q;
     def_declared := asked_declared _ q; def_body := unfold_tm kernel_names (library es) (asked_body _ q) |}.

Lemma library_proper es : proper kernel_names reserved_name (library es).
Proof.
  induction es as [|[key q] rest IH]; [discriminate|]. intros k d. cbn [library]. unfold added.
  destruct (eqb_const _ k (opaque key)) eqn:same; [|apply IH].
  apply eqb_const_sound in same. now subst k.
Qed.

Lemma library_grows key q rest : find_entry rest key = None ->
  grows kernel_names (library rest) (library ((key, q) :: rest)).
Proof.
  intros fresh k d found. cbn [library]. unfold added.
  destruct (eqb_const _ k (opaque key)) eqn:same; [|exact found].
  apply eqb_const_sound in same. subst k. pose proof (interfaces_same rest (opaque key)) as eq.
  rewrite found in eq. cbn [interfaces] in eq. now rewrite fresh in eq.
Qed.

Lemma covered_library_cons key q rest : covered_library ((key, q) :: rest) = true ->
  covered_library rest = true /\ find_entry rest key = None /\
  covered_ctx kernel_names reserved_name (library rest) (asked_arity _ q) = true /\
  covered_ty kernel_names reserved_name (library rest) (asked_result _ q) = true /\
  covered_tm kernel_names reserved_name (library rest) (asked_body _ q) = true.
Proof.
  cbn [covered_library]. destruct (same_covered _ _ (interfaces_same rest)) as [tys [tms [ctxs _]]].
  rewrite ctxs, tys, tms, !andb_true_iff. intros [below [fresh [one [two three]]]].
  destruct (find_entry rest key); [discriminate|]. auto.
Qed.

(* What each entry becomes, and that later entries change nothing *)
Lemma entry_stays key q rest : covered_library ((key, q) :: rest) = true ->
  forall r, covered_ctx kernel_names reserved_name (library rest) (asked_arity _ r) = true ->
  covered_ty kernel_names reserved_name (library rest) (asked_result _ r) = true ->
  covered_tm kernel_names reserved_name (library rest) (asked_body _ r) = true ->
  let next := library ((key, q) :: rest) in
  unfold_ctx kernel_names next (asked_arity _ r) = unfold_ctx kernel_names (library rest) (asked_arity _ r) /\
  unfold_ty kernel_names next (asked_result _ r) = unfold_ty kernel_names (library rest) (asked_result _ r) /\
  unfold_tm kernel_names next (asked_body _ r) = unfold_tm kernel_names (library rest) (asked_body _ r).
Proof.
  intros covered r one two three. destruct (covered_library_cons _ _ _ covered) as [_ [fresh _]].
  destruct (covered_same kernel_names reserved_name _ _ (library_grows key q rest fresh) (library_proper _))
    as [tys [tms [ctxs _]]].
  exact (conj (proj2 (ctxs _ one)) (conj (proj2 (tys _ two)) (proj2 (tms _ three)))).
Qed.

Lemma found_covered es key q : covered_library es = true -> find_entry es key = Some q ->
  covered_ctx kernel_names reserved_name (library es) (asked_arity _ q) = true /\
  covered_ty kernel_names reserved_name (library es) (asked_result _ q) = true /\
  covered_tm kernel_names reserved_name (library es) (asked_body _ q) = true.
Proof.
  induction es as [|[other r] rest IH]; [discriminate|]. intros covered found.
  destruct (covered_library_cons _ _ _ covered) as [below [fresh parts]].
  destruct (covered_same kernel_names reserved_name _ _ (library_grows other r rest fresh) (library_proper _))
    as [tys [tms [ctxs _]]].
  assert (here : covered_ctx kernel_names reserved_name (library rest) (asked_arity _ q) = true /\
    covered_ty kernel_names reserved_name (library rest) (asked_result _ q) = true /\
    covered_tm kernel_names reserved_name (library rest) (asked_body _ q) = true).
  { cbn [find_entry] in found. destruct (Pos.eqb key other); [now injection found as <-|now apply IH]. }
  destruct here as [one [two three]].
  exact (conj (proj1 (ctxs _ one)) (conj (proj1 (tys _ two)) (proj1 (tms _ three)))).
Qed.

Lemma library_entry es : covered_library es = true -> forall key,
  library es (opaque key) = option_map (unfolded_entry es) (find_entry es key).
Proof.
  induction es as [|[other q] rest IH]; [reflexivity|]. intros covered key.
  destruct (covered_library_cons _ _ _ covered) as [below [fresh [one [two three]]]].
  cbn [find_entry]. cbn [library]. unfold added at 1. cbn [eqb_const kernel_names kernel_name_eqb].
  destruct (Pos.eqb key other).
  - cbn [option_map]. f_equal. unfold unfolded_entry. f_equal. symmetry.
    apply (entry_stays _ _ _ covered q one two three).
  - rewrite (IH below). destruct (find_entry rest key) as [r|] eqn:found; [|reflexivity].
    cbn [option_map]. f_equal. unfold unfolded_entry. f_equal. symmetry.
    destruct (found_covered rest key r below found) as [a [b c]]. apply (entry_stays _ _ _ covered r a b c).
Qed.

(* A table whose unfolded bodies are typed in the kernel without definitions *)
Record unfolds_well (es : list entry) (q : request kernel_names) : Type := {
  unfolded_body : kernel_typed no_definitions (asked_marks _ q) (unfold_ctx kernel_names (library es) (asked_arity _ q))
    (unfold_tm kernel_names (library es) (asked_body _ q)) (unfold_ty kernel_names (library es) (asked_result _ q));
  unfolded_marks : verdict_le (asked_declared _ q) (judge_term no_definitions (asked_marks _ q)
    (unfold_ctx kernel_names (library es) (asked_arity _ q)) (unfold_tm kernel_names (library es) (asked_body _ q)))
}.
Record sound_library (es : list entry) : Type := {
  all_covered : covered_library es = true;
  all_unfold : forall key q, find_entry es key = Some q -> unfolds_well es q
}.

Lemma sound_entries es : sound_library es -> forall k d, library es k = Some d ->
  entry_ok kernel_names primitive_kit (library es) d.
Proof.
  intros [covered typed] k d found. pose proof (library_proper es k d found) as name.
  destruct k as [ | | | | | | |key]; try discriminate name. clear name. rewrite (library_entry es covered) in found. destruct (find_entry es key) as [q|] eqn:at_key; [|discriminate].
  injection found as <-. destruct (typed key q at_key) as [body marked].
  unfold kernel_typed, judge_term, kernel_world in *.
  assert (size : len (K:=K) (unfold_ctx kernel_names (library es) (asked_arity _ q)) = len (asked_arity _ q))
    by exact (unfold_len kernel_names (library es) _).
  rewrite size in body, marked.
  constructor; [exact body|exact marked].
Qed.

(* Equality after unfolding *)
Section Conversion.
Context (bodies : K -> option (nat * Tm K)).

(* A definition at its arguments, with its body in place of its name *)
Definition open_once (t : Tm K) : option (Tm K) :=
  match t with
  | former k d_nil s =>
      match bodies k with
      | Some (size, body) => if Nat.eqb (sub_len K s) size then Some (subst_tm K body s) else None
      | None => None
      end
  | _ => None
  end.

Fixpoint conv (fuel : nat) (a b : Tm K) {struct fuel} : bool :=
  match fuel with
  | 0 => false
  | S fuel =>
      let conv_sub := fix conv_sub (s r : Sub K) {struct s} : bool :=
        match s, r with
        | sub_empty, sub_empty => true
        | sub_extend s t, sub_extend r u => conv fuel t u && conv_sub s r
        | _, _ => false
        end in
      let same := match a, b with
        | var i, var j => Nat.eqb i j
        | coh D A s, coh E B r => eqb_ctx K kernel_name_eqb D E && (eqb_ty K kernel_name_eqb A B && conv_sub s r)
        | former k ix s, former l iy r => kernel_name_eqb k l && (eqb_data K kernel_name_eqb ix iy && conv_sub s r)
        | _, _ => false
        end in
      if same then true else
      match open_once a, open_once b with
      | Some a, Some b => conv fuel a b
      | Some a, None => conv fuel a b
      | None, Some b => conv fuel a b
      | None, None => false
      end
  end.
Fixpoint conv_ty (fuel : nat) (A B : Ty K) : bool :=
  match A, B with
  | star, star => true
  | arr A t u, arr B v w => conv_ty fuel A B && (conv fuel t v && conv fuel u w)
  | _, _ => false
  end.

Context (defs : kernel_definitions).
Local Notation utm := (unfold_tm kernel_names defs).
Hypothesis opens : forall k size body s, bodies k = Some (size, body) -> sub_len K s = size ->
  utm (subst_tm K body s) = utm (former k d_nil s).

Lemma open_sound t u : open_once t = Some u -> utm u = utm t.
Proof.
  destruct t as [| | |k [] s]; try discriminate. cbn [open_once].
  destruct (bodies k) as [[size body]|] eqn:found; [|discriminate].
  destruct (Nat.eqb (sub_len K s) size) eqn:wide; [|discriminate]. apply Nat.eqb_eq in wide.
  intros [= <-]. exact (opens k size body s found wide).
Qed.

Lemma conv_sound fuel : forall a b, conv fuel a b = true -> utm a = utm b.
Proof.
  induction fuel as [|fuel IH]; [discriminate|]. intros a b. cbn [conv].
  set (conv_sub := fix conv_sub (s r : Sub K) {struct s} : bool := match s, r with
    | sub_empty, sub_empty => true
    | sub_extend s t, sub_extend r u => conv fuel t u && conv_sub s r
    | _, _ => false end).
  assert (subs : forall s r, conv_sub s r = true -> unfold_sub kernel_names defs s = unfold_sub kernel_names defs r).
  { induction s as [|s IHs t]; intros [|r u]; try discriminate; [reflexivity|]. intros both.
    apply andb_true_iff in both as [one two]. cbn [unfold_sub]. f_equal; [exact (IHs _ two)|exact (IH _ _ one)]. }
  destruct (syntax_data_eqb_sound K kernel_name_eqb kernel_name_eqb_sound) as [tys [_ [ctxs [_ datas]]]].
  match goal with |- (if ?same then _ else _) = true -> _ => destruct same eqn:here end.
  - intros _. destruct a, b; try discriminate here.
    + now apply Nat.eqb_eq in here as ->.
    + rewrite !andb_true_iff in here. destruct here as [one [two three]].
      apply ctxs in one as ->. apply tys in two as ->. cbn [unfold_tm]. f_equal. exact (subs _ _ three).
    + rewrite !andb_true_iff in here. destruct here as [one [two three]].
      apply kernel_name_eqb_sound in one as ->. apply datas in two as ->. apply subs in three.
      assert (wide : sub_len (constants kernel_names) s = sub_len (constants kernel_names) s0).
      { transitivity (sub_len K (unfold_sub kernel_names defs s)); [symmetry; exact (unfold_sub_len kernel_names defs s)|].
        transitivity (sub_len K (unfold_sub kernel_names defs s0)); [now f_equal|exact (unfold_sub_len kernel_names defs s0)]. }
      cbn [unfold_tm]. rewrite wide. destruct (defs k0) as [d|]; [destruct (Nat.eqb _ _)|]; f_equal; exact three.
  - clear here. destruct (open_once a) as [a'|] eqn:one, (open_once b) as [b'|] eqn:two; intros yes; try discriminate yes;
      apply IH in yes; rewrite ?(open_sound _ _ one), ?(open_sound _ _ two) in yes; exact yes.
Qed.
Lemma conv_ty_sound fuel A : forall B, conv_ty fuel A B = true -> unfold_ty kernel_names defs A = unfold_ty kernel_names defs B.
Proof.
  induction A as [|A IH t u]; intros [|B v w]; try discriminate; [reflexivity|]. cbn [conv_ty].
  rewrite !andb_true_iff. intros [one [two three]]. cbn [unfold_ty].
  f_equal; [exact (IH _ one)|exact (conv_sound _ _ _ two)|exact (conv_sound _ _ _ three)].
Qed.
End Conversion.

Definition folded_bodies (es : list entry) (k : K) : option (nat * Tm K) :=
  match k with
  | opaque key => option_map (fun q => (len (asked_arity _ q), asked_body _ q)) (find_entry es key)
  | _ => None
  end.
Lemma folded_opens es : sound_library es -> forall k size body s, folded_bodies es k = Some (size, body) ->
  sub_len K s = size ->
  unfold_tm kernel_names (library es) (subst_tm K body s) = unfold_tm kernel_names (library es) (former k d_nil s).
Proof.
  intros sound k size body s found wide. destruct k as [ | | | | | | |key]; try discriminate. cbn [folded_bodies] in found.
  destruct (find_entry es key) as [q|] eqn:at_key; [|discriminate]. injection found as <- <-.
  cbn [unfold_tm]. rewrite (library_entry es (all_covered es sound)), at_key.
  cbn [option_map unfolded_entry def_arity def_body].
  change (sub_len (constants kernel_names) s = len (asked_arity _ q)) in wide. rewrite wide, Nat.eqb_refl.
  apply (unfold_subst kernel_names primitive_kit (library es) (sound_entries es sound)).
Qed.

Section FormerMarks.
Context (sig : Signature) (kit kit' : formers (constants sig)).
Lemma former_marks_le w w' G G' k k' ix ix' s s' r r' :
  head (rule_of kit) k ix = Some r -> head (rule_of kit') k' ix' = Some r' -> declared r = declared r' ->
  (forall env env', bool_implies (lifts_inv sig kit w env ix s r) (lifts_inv sig kit' w' env' ix' s' r')) ->
  verdict_le (own_marks sig kit w G (former k ix s)) (own_marks sig kit' w' G' (former k' ix' s')).
Proof.
  intros one two same lifts. cbn [own_marks]. rewrite one, two, same.
  split; cbn [jinv jps]; [apply or_le; [apply le_same|apply lifts]|apply le_same].
Qed.
Lemma lifts_without_premises w w' ix ix' s s' (r r' : rule (constants sig)) :
  premises r = [] -> premises r' = [] -> is_lift r = is_lift r' -> parameters r = parameters r' ->
  sub_len (constants sig) s' = sub_len (constants sig) s ->
  (sub_scoped (room sig w) s = true -> sub_scoped (room sig w') s' = true) ->
  forall env env', bool_implies (lifts_inv sig kit w env ix s r) (lifts_inv sig kit' w' env' ix' s' r').
Proof.
  intros one two lift bound size scope env env'. unfold lifts_inv, bool_implies.
  rewrite one, two, lift, bound, size, !andb_true_iff. intros [[a [b c]] _]. auto.
Qed.
End FormerMarks.

Section Checking.
Context (es : list entry).
Local Notation fast := (kernel_formers (interfaces es)).
Local Notation slow := (kernel_formers (library es)).

Definition conversion_fuel := 1000.
Definition coherence_ok (D : Ctx K) (A : Ty K) : bool :=
  is_some (infer_term 1 (interfaces es) [] D (coh D A (id_sub_n K (len D)))).
Definition without_premises (r : rule K) : bool := match premises r with [] => true | _ => false end.
Lemma without_premises_nil r : without_premises r = true -> premises r = [].
Proof. unfold without_premises. destruct (premises r); [reflexivity|discriminate]. Qed.

(* As [infer_term], but an argument's type has to agree only after unfolding *)
Fixpoint upto_tm (ms : marks) (n : nat) (G : Ctx K) (t : Tm K) {struct t} : option (Ty K) :=
  match t with
  | var i => lookup G i
  | cst _ => None
  | coh D A s => if coherence_ok D A && upto_sub ms n G s D then Some (subst_ty A s) else None
  | former k ix s =>
      match head (rule_of fast) k ix with
      | Some r => if without_premises r && (upto_sub ms n G s (arity r) &&
            satisfies_marks kernel_names fast (top kernel_names ms n) G s (arity_marks r))
          then Some (subst_ty (result r) s) else None
      | None => None
      end
  end
with upto_sub ms n (G : Ctx K) (s : Sub K) (D : Ctx K) {struct s} : bool :=
  match s, D with
  | sub_empty, empty => true
  | sub_extend s t, extend D A => upto_sub ms n G s D &&
      match upto_tm ms n G t with
      | Some B => conv_ty (folded_bodies es) conversion_fuel B (subst_ty A s)
      | None => false
      end
  | _, _ => false
  end.
Definition has_type (found : option (Ty K)) (A : Ty K) : bool :=
  match found with Some B => conv_ty (folded_bodies es) conversion_fuel B A | None => false end.
Fixpoint upto_ty ms n (G : Ctx K) (A : Ty K) : bool :=
  match A with
  | star => true
  | arr A t u => upto_ty ms n G A && (has_type (upto_tm ms n G t) A && has_type (upto_tm ms n G u) A)
  end.
Fixpoint upto_ctx ms n (G : Ctx K) : bool :=
  match G with
  | empty => true
  | extend G A => upto_ctx ms n G && upto_ty ms n G A
  end.

(* Soundness *)
Context (sound : sound_library es).
Local Notation uty := (unfold_ty kernel_names (library es)).
Local Notation utm := (unfold_tm kernel_names (library es)).
Local Notation uctx := (unfold_ctx kernel_names (library es)).
Local Notation usub := (unfold_sub kernel_names (library es)).
Local Notation entries := (sound_entries es sound).
Local Notation separate := (proper_plain kernel_names primitive_kit reserved_name primitive_unreserved _ (library_proper es)).

Lemma fitting_wide ms n (G : Ctx K) : len G <= n -> fitting kernel_names (top kernel_names ms n) G.
Proof.
  intros small. split; [|now apply id_sub_scoped]. exact (eq_ind_r (fun m => len G <= m) small (id_sub_len n)).
Qed.

Lemma fast_slow ms n (G : Ctx K) s ns : len G <= n -> satisfies_marks kernel_names fast (top kernel_names ms n) G s ns = true ->
  satisfies_marks kernel_names slow (top kernel_names ms n) G s ns = true.
Proof.
  intros small. destruct (fitting_wide ms n G small) as [wide good].
  apply (satisfies_mono kernel_names _ _ (same_kernel _ _ (interfaces_same es)) primitive_stable).
  now apply world_le_refl.
Qed.
Lemma fast_head k ix r : head (rule_of fast) k ix = Some r -> head (rule_of slow) k ix = Some r.
Proof.
  unfold head. destruct (rule_of fast k ix) as [r'|] eqn:found; [|discriminate].
  now rewrite (same_rules _ _ (interfaces_same es) _ _ _ found).
Qed.

Lemma no_marks_supplied : forall w G t A, fitting kernel_names w G -> ok_tm kernel_names slow w G t A ->
  verdict_le (no_evidence w G t) (kernel_judge kernel_names primitive_kit (unfold_world kernel_names (library es) w) (uctx G) (utm t)).
Proof. intros. apply verdict_no_marks. Qed.

Local Notation goal_tm ms n G t A :=
  (ok_tm kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm t) (uty A) *
   verdict_le (kernel_judge kernel_names slow (top kernel_names ms n) G t) (kernel_judge kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm t)))%type.
Local Notation goal_sub ms n G s D := (forall ns,
  satisfies_marks kernel_names slow (top kernel_names ms n) G s ns = true ->
  ok_sub kernel_names plain_kernel (top kernel_names ms n) (uctx G) (usub s) (uctx D) ns *
  Forall2 verdict_le (kernel_judges kernel_names slow (top kernel_names ms n) G s)
    (kernel_judges kernel_names plain_kernel (top kernel_names ms n) (uctx G) (usub s)))%type.

(* From the marks that a term's own rule gives to its whole verdict *)
Lemma whole ms n G t A : candidate kernel_names slow G t = Some A ->
  ok_tm kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm t) (uty A) ->
  verdict_le (own_marks kernel_names slow (top kernel_names ms n) G t) (kernel_judge kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm t)) ->
  goal_tm ms n G t A.
Proof.
  intros here typed own. split; [exact typed|]. pose proof (ok_candidate _ _ _ _ _ _ typed) as there.
  pose proof (unfold_whole kernel_names primitive_kit primitive_stable primitive_hooks_natural (library es) separate entries
    no_evidence (top kernel_names ms n) G t A here there) as all.
  rewrite unfold_top in all. exact (all own (verdict_no_marks _)).
Qed.

Lemma coherence_parts D A : coherence_ok D A = true -> { B & { t & { u & (A = arr B t u) *
  pasting D * ok_ctx kernel_names slow (kernel_world [] D) D * ok_ty kernel_names slow (kernel_world [] D) D A *
  (kernel_side (rule_of slow) D B t u = true) } } }%type.
Proof.
  unfold coherence_ok. destruct (infer_term _ _ _ _ _) as [C|] eqn:found; [|discriminate]. intros _.
  apply infer_term_sound, library_typed in found. inversion found; subst. eauto 12.
Qed.

Fixpoint upto_tm_sound ms n G t A (small : len G <= n) (ambient : ok_ctx kernel_names plain_kernel (top kernel_names ms n) (uctx G))
  (checked : upto_tm ms n G t = Some A) {struct t} : goal_tm ms n G t A
with upto_sub_sound ms n G s D (small : len G <= n) (ambient : ok_ctx kernel_names plain_kernel (top kernel_names ms n) (uctx G))
  (checked : upto_sub ms n G s D = true) {struct s} : goal_sub ms n G s D.
Proof.
  - destruct t as [i|D C s|k|k ix s]; cbn [upto_tm] in checked.
    + assert (typed : ok_tm kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm (var i)) (uty A)).
      { apply ok_var; [exact ambient|]. exact (eq_trans (unfold_lookup kernel_names (library es) G i) (f_equal (option_map uty) checked)). }
      apply whole; [exact checked|exact typed|]. exact (absorb_own kernel_names plain_kernel (top kernel_names ms n) (uctx G) _ _ (ok_candidate _ _ _ _ _ _ typed)).
    + destruct (coherence_ok D C) eqn:head_ok; [|discriminate].
      destruct (upto_sub ms n G s D) eqn:args_ok; [|discriminate]. injection checked as <-.
      destruct (upto_sub_sound ms n G s D small ambient args_ok [] eq_refl) as [args related].
      destruct (coherence_parts D C head_ok) as (B & t & u & [[[[-> p] wf] a] allowed]).
      pose proof (unfold_ok_ctx kernel_names primitive_kit primitive_natural primitive_stable primitive_hooks_natural
        (good_grows _ _ (plain_good kernel_names primitive_kit eq_refl)) (library es) separate entries no_evidence no_marks_supplied
        _ _ wf (fitting_top kernel_names [] D)) as wf'.
      pose proof (unfold_ok_ty kernel_names primitive_kit primitive_natural primitive_stable primitive_hooks_natural
        (good_grows _ _ (plain_good kernel_names primitive_kit eq_refl)) (library es) separate entries no_evidence no_marks_supplied
        _ _ _ a (fitting_top kernel_names [] D)) as a'.
      assert (cases : bool_implies (coherence_case (rule_of slow) D B t u)
          (coherence_case (rule_of plain_kernel) (uctx D) (uty B) (utm t) (utm u)) /\
        bool_implies (operation_case (rule_of slow) D B t u)
          (operation_case (rule_of plain_kernel) (uctx D) (uty B) (utm t) (utm u)))
        by (split; intros yes; exact (unfold_side kernel_names primitive_kit primitive_natural (library es) separate entries _ _ _ _ _ yes)).
      destruct cases as [coh_le op_le].
      assert (allowed' : kernel_side (rule_of plain_kernel) (uctx D) (uty B) (utm t) (utm u) = true)
        by exact (or_le _ _ _ _ coh_le op_le allowed).
      unfold kernel_world in wf', a'. rewrite unfold_top in wf', a'.
      pose proof (unfold_len kernel_names (library es) D) as length.
      apply (eq_rect_r (fun m => ok_ctx kernel_names primitive_kit (top kernel_names [] m) (uctx D))) with (2 := length) in wf'.
      apply (eq_rect_r (fun m => ok_ty kernel_names primitive_kit (top kernel_names [] m) (uctx D) _)) with (2 := length) in a'.
      assert (same : uctx D = D) by exact (unfold_pasting kernel_names (library es) D p).
      assert (typed : ok_tm kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm (coh D (arr B t u) s)) (uty (subst_ty (arr B t u) s))).
      { rewrite (proj1 (unfold_subst kernel_names primitive_kit (library es) entries)).
        change (utm (coh D (arr B t u) s)) with (coh (uctx D) (uty (arr B t u)) (usub s)).
        exact (ok_coh kernel_names plain_kernel _ _ (uctx D) _ _ _ _ (eq_rect_r pasting p same) wf' a' allowed' args). }
      apply whole; [reflexivity|exact typed|]. pose proof (ok_candidate _ _ _ _ _ _ typed) as there.
      eapply verdict_trans; [|exact (absorb_own kernel_names plain_kernel (top kernel_names ms n) (uctx G) _ _ there)].
      change (utm (coh D (arr B t u) s)) with (coh (uctx D) (uty (arr B t u)) (usub s)).
      cbn [unfold_ty own_marks kernel_coherence]. rewrite same in *.
      apply (coherence_marks_le kernel_names slow plain_kernel (top kernel_names ms n) (top kernel_names ms n) utm); try assumption.
      * exact (f_equal S (eq_sym (unfold_dim kernel_names (library es) B))) || (symmetry; exact (unfold_dim kernel_names (library es) B)).
      * exact (unfold_sub_terms kernel_names (library es) s).
      * pose proof (unfold_objects kernel_names primitive_kit primitive_hooks_natural (library es) separate entries
          no_evidence (top kernel_names ms n)) as objects. rewrite unfold_top in objects. exact objects.
    + discriminate.
    + destruct (head (rule_of fast) k ix) as [r|] eqn:at_name; [|discriminate]. apply fast_head in at_name.
      destruct (without_premises r) eqn:none; [|discriminate]. destruct (upto_sub ms n G s (arity r)) eqn:args_ok; [|discriminate].
      destruct (satisfies_marks _ _ _ G s (arity_marks r)) eqn:marked; [|discriminate]. injection checked as <-.
      cbn [andb] in *. apply (fast_slow ms n G s _ small) in marked.
      assert (no_premises : premises r = []) by exact (without_premises_nil r none). clear none.
      destruct (upto_sub_sound ms n G s (arity r) small ambient args_ok (arity_marks r) marked) as [args related].
      assert (here : candidate kernel_names slow G (former k ix s) = Some (subst_ty (result r) s))
        by (cbn [candidate]; now rewrite at_name).
      destruct (library es k) as [d|] eqn:defined.
      * pose proof (head_rule _ _ _ _ at_name) as same. cbn [kernel_formers with_definitions rule_of] in same.
        unfold rule_with in same. rewrite defined in same.
        destruct ix; try discriminate. injection same as <-. cbn [def_rule arity arity_marks result] in args, marked, related, here |- *.
        assert (size : sub_len (constants kernel_names) s = len (def_arity kernel_names d)).
        { pose proof (proj2 (ok_sub_scope kernel_names plain_kernel _ _ _ _ _ args)) as wide.
          transitivity (sub_len (constants kernel_names) (usub s)); [symmetry; exact (unfold_sub_len kernel_names (library es) s)|].
          rewrite wide. exact (unfold_len kernel_names (library es) _). }
        destruct (sound_entries es sound k d defined) as [body body_marks]. unfold body_world in *.
        rewrite <- (unfold_len kernel_names (library es) (def_arity _ d)) in body, body_marks.
        assert (fits : fitting kernel_names (top kernel_names ms n) (uctx G))
          by (apply fitting_wide; exact (eq_ind_r (fun m => m <= n) small (unfold_len kernel_names (library es) G))).
        pose proof (good_grows _ _ (plain_good kernel_names primitive_kit eq_refl)) as grows.
        pose proof (ok_tm_subst kernel_names (without_evidence primitive_kit) primitive_kit grows primitive_stable _ _ _ _
          body (top kernel_names ms n) (uctx G) (usub s) fits (plain_moves kernel_names (without_evidence primitive_kit) eq_refl _ _ _ _ _ _) args) as typed.
        rewrite <- (proj1 (unfold_subst kernel_names primitive_kit (library es) entries)) in typed.
        assert (unfolds : utm (former k d_nil s) = subst_tm K (def_body _ d) (usub s))
          by (cbn [unfold_tm]; rewrite defined, size, Nat.eqb_refl; reflexivity).
        apply whole; [exact here|exact (eq_rect_r (fun x => ok_tm kernel_names plain_kernel (top kernel_names ms n) (uctx G) x _) typed unfolds)|].
        refine (eq_rect_r (fun x => verdict_le _ (kernel_judge kernel_names plain_kernel (top kernel_names ms n) (uctx G) x)) _ unfolds).
        cbn [own_marks]. rewrite at_name.
        eapply verdict_trans; [|exact (judge_subst kernel_names (without_evidence primitive_kit) primitive_kit grows primitive_stable _ _ _ _ _
          (substitution_carries kernel_names primitive_kit _ _ _ _ _ fits args) args
          (plain_moves kernel_names (without_evidence primitive_kit) eq_refl _ _ _ _ _ _) _ _ body)].
        unfold lifts_inv. cbn [def_rule is_lift andb declared]. rewrite orb_false_r.
        now destruct (def_declared _ d).
      * pose proof (unfold_head kernel_names primitive_kit primitive_natural (library es) separate entries k ix r defined at_name) as there.
        assert (typed : ok_tm kernel_names plain_kernel (top kernel_names ms n) (uctx G) (utm (former k ix s)) (uty (subst_ty (result r) s))).
        { cbn [unfold_tm]. rewrite defined. rewrite (proj1 (unfold_subst kernel_names primitive_kit (library es) entries)).
          apply (ok_former kernel_names plain_kernel _ _ k _ (unfold_rule kernel_names (library es) r) _ there args).
          cbn [unfold_rule premises]. rewrite no_premises. constructor. }
        apply whole; [exact here|exact typed|]. pose proof (ok_candidate _ _ _ _ _ _ typed) as cand.
        eapply verdict_trans; [|exact (absorb_own kernel_names plain_kernel (top kernel_names ms n) (uctx G) _ _ cand)].
        assert (kept : utm (former k ix s) = former k (unfold_data kernel_names (library es) ix) (usub s))
          by (cbn [unfold_tm]; now rewrite defined).
        refine (eq_rect_r (fun x => verdict_le _ (own_marks kernel_names plain_kernel (top kernel_names ms n) (uctx G) x)) _ kept).
        apply (former_marks_le kernel_names slow plain_kernel _ _ _ _ _ _ _ _ _ _ r (unfold_rule kernel_names (library es) r) at_name there);
          [reflexivity|]. apply lifts_without_premises;
          [exact no_premises|cbn [unfold_rule premises]; rewrite no_premises; reflexivity|reflexivity|reflexivity| |].
        -- exact (unfold_sub_len kernel_names (library es) s).
        -- rewrite <- (unfold_top kernel_names (library es)). rewrite unfold_room. intros scope. apply (scope_test (room kernel_names (top kernel_names ms n))) in scope.
           apply (scope_test (room kernel_names (top kernel_names ms n))). now apply (unfold_scope kernel_names primitive_kit (library es) entries _).
  - destruct s as [|s t], D as [|D B]; cbn [upto_sub] in checked; try discriminate; intros ns marked.
    + split; [|constructor]. apply ok_nil; [exact ambient|].
      pose proof (unfold_satisfies kernel_names primitive_kit primitive_hooks_natural (library es) separate entries no_evidence
        (top kernel_names ms n) G sub_empty ns (Forall2_nil _) marked) as all. now rewrite unfold_top in all.
    + apply andb_true_iff in checked as [before here].
      destruct (upto_tm ms n G t) as [C|] eqn:found; [|discriminate].
      destruct (upto_sub_sound ms n G s D small ambient before [] eq_refl) as [args related].
      destruct (upto_tm_sound ms n G t C small ambient found) as [term verdicts].
      apply (conv_ty_sound _ (library es) (folded_opens es sound)) in here.
      assert (all : Forall2 verdict_le (kernel_judges kernel_names slow (top kernel_names ms n) G (sub_extend s t))
        (kernel_judges kernel_names plain_kernel (top kernel_names ms n) (uctx G) (usub (sub_extend s t)))).
      { cbn [kernel_judges unfold_sub]. apply Forall2_app; [exact related|]. constructor; [exact verdicts|constructor]. }
      split; [|exact all]. rewrite here in term.
      rewrite (proj1 (unfold_subst kernel_names primitive_kit (library es) entries)) in term.
      apply (ok_snoc kernel_names plain_kernel _ _ _ _ _ _ ns args term).
      pose proof (unfold_satisfies kernel_names primitive_kit primitive_hooks_natural (library es) separate entries no_evidence
        (top kernel_names ms n) G (sub_extend s t) ns) as pass. rewrite unfold_top in pass. exact (pass all marked).
Qed.

Lemma has_type_sound ms n G t A : len G <= n -> ok_ctx kernel_names plain_kernel (top kernel_names ms n) (uctx G) ->
  has_type (upto_tm ms n G t) A = true -> goal_tm ms n G t A.
Proof.
  intros small ambient. unfold has_type. destruct (upto_tm ms n G t) as [B|] eqn:found; [|discriminate]. intros same.
  apply (conv_ty_sound _ (library es) (folded_opens es sound)) in same.
  destruct (upto_tm_sound ms n G t B small ambient found) as [typed marked]. rewrite same in typed. now split.
Qed.
Lemma upto_ty_sound ms n G A : len G <= n -> ok_ctx kernel_names plain_kernel (top kernel_names ms n) (uctx G) ->
  upto_ty ms n G A = true -> ok_ty kernel_names plain_kernel (top kernel_names ms n) (uctx G) (uty A).
Proof.
  intros small ambient. induction A as [|A IH t u]; cbn [upto_ty unfold_ty]; [constructor; exact ambient|].
  intros all. apply andb_true_iff in all as [_ all]. apply andb_true_iff in all as [one two].
  exact (ok_arr kernel_names plain_kernel _ _ _ _ _ (fst (has_type_sound ms n G t A small ambient one))
    (fst (has_type_sound ms n G u A small ambient two))).
Qed.
Lemma upto_ctx_sound ms n G : len G <= n -> upto_ctx ms n G = true ->
  ok_ctx kernel_names plain_kernel (top kernel_names ms n) (uctx G).
Proof.
  induction G as [|G IH A]; intros small; cbn [upto_ctx unfold_ctx]; [constructor|].
  intros all. apply andb_true_iff in all as [below here]. cbn [len] in small.
  pose proof (IH (Nat.lt_le_incl _ _ small) below) as ambient.
  exact (ok_extend kernel_names plain_kernel _ _ _ ambient
    (upto_ty_sound ms n G A (Nat.lt_le_incl _ _ small) ambient here)).
Qed.

(* A judgment up to unfolding, and what it says in the kernel without definitions *)
Definition check_upto (ms : marks) (G : Ctx K) (t : Tm K) (A : Ty K) (declared : verdict) : bool :=
  upto_ctx ms (len G) G && (has_type (upto_tm ms (len G) G t) A &&
  includes_verdict (judge_term (interfaces es) ms G t) declared).
Theorem check_upto_sound ms G t A declared : check_upto ms G t A declared = true ->
  kernel_typed no_definitions ms (uctx G) (utm t) (uty A) *
  verdict_le declared (judge_term no_definitions ms (uctx G) (utm t)).
Proof.
  unfold check_upto. intros all. apply andb_true_iff in all as [ambient all]. apply andb_true_iff in all as [typed marked].
  apply (upto_ctx_sound ms (len G) G (le_n _)) in ambient.
  destruct (has_type_sound ms (len G) G t A (le_n _) ambient typed) as [body verdicts].
  apply includes_verdict_sound in marked.
  pose proof (eq_sym (unfold_len kernel_names (library es) G)) as size.
  unfold kernel_typed, judge_term at 1, kernel_world.
  refine (eq_rect _ (fun m => (ok_tm kernel_names plain_kernel (top kernel_names ms m) (uctx G) (utm t) (uty A) *
    verdict_le declared (kernel_judge kernel_names plain_kernel (top kernel_names ms m) (uctx G) (utm t)))%type) _ _ size).
  split; [exact body|]. eapply verdict_trans; [exact marked|]. eapply verdict_trans; [|exact verdicts].
  exact (same_judge _ _ (interfaces_same es) ms G t).
Qed.
End Checking.

(* Tables of definitions checked in this way *)
Definition check_upto_entry (es : list entry) (q : request kernel_names) : bool :=
  check_upto es (asked_marks _ q) (asked_arity _ q) (asked_body _ q) (asked_result _ q) (asked_declared _ q).

Lemma nothing_sound : sound_library [].
Proof. split; [reflexivity|discriminate]. Qed.

Theorem entry_sound es key q : sound_library es -> covered_library ((key, q) :: es) = true ->
  check_upto_entry es q = true -> sound_library ((key, q) :: es).
Proof.
  intros sound covered here. split; [exact covered|]. intros other r found.
  destruct (covered_library_cons _ _ _ covered) as [below [fresh [one [two three]]]].
  assert (parts : covered_ctx kernel_names reserved_name (library es) (asked_arity _ r) = true /\
    covered_ty kernel_names reserved_name (library es) (asked_result _ r) = true /\
    covered_tm kernel_names reserved_name (library es) (asked_body _ r) = true).
  { cbn [find_entry] in found. destruct (Pos.eqb other key); [now injection found as <-|exact (found_covered es other r below found)]. }
  assert (old : unfolds_well es r).
  { cbn [find_entry] in found. destruct (Pos.eqb other key); [injection found as <-|exact (all_unfold es sound other r found)].
    destruct (check_upto_sound es sound _ _ _ _ _ here) as [typed marked]. now split. }
  destruct parts as [a [b c]]. destruct (entry_stays key q es covered r a b c) as [arity' [result' body']].
  destruct old as [typed marked]. split; rewrite arity', body'; [rewrite result'|]; assumption.
Qed.

(* A table checked with opaque definitions is one. *)
Theorem opaque_sound es : check_library es = true -> covered_library es = true -> sound_library es.
Proof.
  intros checked covered. split; [exact covered|]. intros key q found.
  pose proof (registered_good kernel_names primitive_kit reserved_name primitive_natural primitive_stable primitive_hooks_natural
    primitive_results_typed primitive_unreserved _ (library_registered es checked) (opaque key) (unfolded_entry es q)) as good.
  rewrite (library_entry es covered), found in good. specialize (good eq_refl).
  destruct (good_entry _ _ _ _ _ _ good) as [body marked]. unfold body_world in *.
  pose proof (eq_sym (unfold_len kernel_names (library es) (asked_arity _ q))) as size.
  split; unfold kernel_typed, judge_term, kernel_world.
  - exact (eq_rect _ (fun m => ok_tm kernel_names plain_kernel (top kernel_names _ m) _ _ _) body _ size).
  - exact (eq_rect _ (fun m => verdict_le _ (kernel_judge kernel_names plain_kernel (top kernel_names _ m) _ _)) marked _ size).
Qed.
