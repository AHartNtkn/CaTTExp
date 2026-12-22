From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith CheckWith Subst GrayMarks GrayMarksSubst DesArity DesHeads
  Kernel.Rules Kernel.Worlds Kernel.Definitions Kernel.BrepNatural.
Import ListNotations.

(* "Ends in ι", read off the syntax, for the mark clauses of FULL and SUB
   (spec 06 §6.8–6.9). A term ends in ι when it is a composite u ; v whose
   last factor v is an ι or itself ends in one, any bracketing, where an
   identity last factor 1 is skipped (u ; 1 ends where u does). Which
   formers are ι is a parameter ([view], [iota_of]), and only formers that
   have a rule at their index ([known]) count, so that no definition is an ι.
   The ι found is stable under substitution and unfolding: it keeps its
   name and index, and its arguments are substituted or unfolded.

   [candidates] are the subterms searched by a clause. They enter the
   arguments of a former only when it has a rule at its index: unfolding an
   opaque definition may drop its arguments, so a subterm found there could
   vanish. Every candidate of t has its substituted (unfolded) form among
   the candidates of t substituted (unfolded). *)

Section Ends.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context {N : Type} (view : K -> option N) (iota_of : N -> bool).
(* A former that has a rule at this index *)
Context (known : K -> Data K -> bool).
Hypothesis eqb_refl : forall k, eqb_const sig k k = true.
Local Abbreviation eqtm := (eqb_tm K (eqb_const sig)).
Local Abbreviation eqty := (eqb_ty K (eqb_const sig)).
Local Abbreviation eqctx := (eqb_ctx K (eqb_const sig)).

Definition is_comp (D : Ctx K) (A : Ty K) :=
  eqctx D (composition_context 0) && eqty A (arr star (var 0) (var 3)).
Definition is_id (v : Tm K) :=
  match v with
  | coh D A (sub_extend sub_empty _) => eqctx D (disk 0) && eqty A (arr star (var 0) (var 0))
  | _ => false
  end.
Definition iota_head (u : Tm K) : option (N * Data K * Sub K) :=
  match u with
  | former k ix s => match view k with
      | Some n => if iota_of n && known k ix then Some (n, ix, s) else None
      | None => None
      end
  | _ => None
  end.
Definition or_else {X} (a b : option X) := match a with Some x => Some x | None => b end.

(* The ι that t ends in, with its index and arguments *)
Fixpoint ends (t : Tm K) : option (N * Data K * Sub K) :=
  match t with
  | coh D A s =>
      if is_comp D A then
        match s with
        | sub_extend (sub_extend r _) v => if is_id v then last_factor r else or_else (iota_head v) (ends v)
        | _ => None
        end
      else None
  | _ => None
  end
with last_factor (s : Sub K) : option (N * Data K * Sub K) :=
  match s with
  | sub_extend _ u => or_else (iota_head u) (ends u)
  | sub_empty => None
  end.

(* The domain of a composite *)
Definition domain (t : Tm K) : option (Tm K) :=
  match t with
  | coh _ _ (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend sub_empty a) _) _) _) _) => Some a
  | _ => None
  end.

(* The subterms searched for a point *)
Fixpoint candidates (t : Tm K) : list (Tm K) :=
  t :: match t with
       | coh _ _ s => sub_candidates s
       | former k ix s => if known k ix then sub_candidates s else []
       | _ => []
       end
with sub_candidates (s : Sub K) : list (Tm K) :=
  match s with sub_empty => [] | sub_extend r u => sub_candidates r ++ candidates u end.

(* Facts about the parts *)
Lemma is_comp_shape D A : is_comp D A = true -> D = composition_context 0 /\ A = arr star (var 0) (var 3).
Proof.
  unfold is_comp. intros e. apply andb_true_iff in e as [d a].
  split; [exact (proj1 (proj2 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig)))) _ _ d)
         |exact (proj1 (syntax_eqb_sound K _ (eqb_const_sound sig)) _ _ a)].
Qed.
Lemma comp_not_id D A s : is_comp D A = true -> is_id (coh D A s) = false.
Proof.
  intros c. apply is_comp_shape in c as [-> ->]. destruct s as [|[|] ]; reflexivity.
Qed.
Lemma ends_coh t x : ends t = Some x -> exists D A s, t = coh D A s /\ is_comp D A = true.
Proof.
  destruct t as [|D A s| |]; cbn [ends]; try discriminate.
  destruct (is_comp D A) eqn:c; [|discriminate]. intros _. now exists D, A, s.
Qed.
Lemma ends_no_head t x : ends t = Some x -> iota_head t = None.
Proof. intros e. apply ends_coh in e as (D & A & s & -> & _). reflexivity. Qed.

(* Substitution *)
Section Subst.
Context (r : Sub K).

Lemma id_subst v : is_id v = true -> is_id (subst_tm K v r) = true.
Proof. destruct v as [|D A [|[|] ]| |]; cbn [is_id subst_tm compose]; try discriminate; auto. Qed.
Lemma head_subst u n ix s0 : iota_head u = Some (n, ix, s0) -> iota_head (subst_tm K u r) = Some (n, ix, compose K s0 r).
Proof.
  destruct u as [| | |k ix' s]; cbn [iota_head subst_tm]; try discriminate.
  destruct (view k) as [m|]; [|discriminate].
  destruct (iota_of m && known k ix'); [|discriminate]. now intros [= -> -> ->].
Qed.
Lemma head_or_ends u x : or_else (iota_head u) (ends u) = Some x -> is_id u = false.
Proof.
  destruct u as [i| D A s|k|k ix s]; try reflexivity. cbn [iota_head or_else].
  intros e. apply ends_coh in e as (D' & A' & s' & [= -> -> ->] & c). now apply comp_not_id.
Qed.

Fixpoint ends_subst t n ix s0 {struct t} :
  ends t = Some (n, ix, s0) -> ends (subst_tm K t r) = Some (n, ix, compose K s0 r)
with last_subst s n ix s0 {struct s} :
  last_factor s = Some (n, ix, s0) -> last_factor (compose K s r) = Some (n, ix, compose K s0 r).
Proof.
  - destruct t as [i|D A s|k|k ix' s]; cbn [ends subst_tm]; try discriminate.
    destruct (is_comp D A) eqn:c; [|discriminate].
    destruct s as [|[|q z] v]; try discriminate. cbn [compose].
    destruct (is_id v) eqn:idv.
    + rewrite (id_subst v idv). apply last_subst.
    + intros e. assert (next : or_else (iota_head (subst_tm K v r)) (ends (subst_tm K v r)) = Some (n, ix, compose K s0 r)).
      { unfold or_else in *. destruct (iota_head v) as [[[n' ix''] s']|] eqn:hv.
        - injection e as -> -> ->. now rewrite (head_subst v _ _ _ hv).
        - rewrite (ends_subst v n ix s0 e). now rewrite (ends_no_head _ _ (ends_subst v n ix s0 e)). }
      now rewrite (head_or_ends _ _ next).
  - destruct s as [|q u]; cbn [last_factor compose]; [discriminate|].
    unfold or_else. destruct (iota_head u) as [[[n' ix''] s']|] eqn:hu.
    + intros [= -> -> ->]. now rewrite (head_subst u _ _ _ hu).
    + intros e. rewrite (ends_subst u n ix s0 e). now rewrite (ends_no_head _ _ (ends_subst u n ix s0 e)).
Qed.

Lemma domain_subst p a : domain p = Some a -> domain (subst_tm K p r) = Some (subst_tm K a r).
Proof.
  destruct p as [|D A s| |]; cbn [domain]; try discriminate.
  do 5 (destruct s as [|s ?]; try discriminate). destruct s; [|discriminate].
  now intros [= ->].
Qed.

Lemma scoped_bool n (t : Tm K) : tm_scoped n t = true -> scoped_tm n t.
Proof. apply (proj1 (proj2 (scope_test n))). Qed.
Lemma candidate_self t : In t (candidates t).
Proof. destruct t; now left. Qed.

Fixpoint candidates_subst t p {struct t} : In p (candidates t) -> In (subst_tm K p r) (candidates (subst_tm K t r))
with sub_candidates_subst s p {struct s} : In p (sub_candidates s) -> In (subst_tm K p r) (sub_candidates (compose K s r)).
Proof.
  - destruct t as [i|D A s|k|k ix s]; cbn [subst_tm]; intros here; apply in_inv in here.
    + destruct here as [<-|[]]. apply candidate_self.
    + destruct here as [<-|here]; [apply candidate_self|right]. now apply sub_candidates_subst.
    + destruct here as [<-|[]]. apply candidate_self.
    + destruct here as [<-|here]; [apply candidate_self|right]. cbn [candidates] in here |- *.
      destruct (known k ix); [now apply sub_candidates_subst|destruct here].
  - destruct s as [|q u]; cbn [sub_candidates compose]; [intros []|].
    rewrite !in_app_iff. intros [here|here]; [left; now apply sub_candidates_subst|right; now apply candidates_subst].
Qed.

End Subst.

(* Unfolding *)
Section Unfold.
Context (defs : definitions sig) (bodies : scoped_bodies sig defs).
Hypothesis known_free : forall k ix, known k ix = true -> defs k = None.
Hypothesis known_unfold : forall k ix, known k ix = true -> known k (unfold_data sig defs ix) = true.
Local Abbreviation uty := (unfold_ty sig defs).
Local Abbreviation utm := (unfold_tm sig defs).
Local Abbreviation uctx := (unfold_ctx sig defs).
Local Abbreviation usub := (unfold_sub sig defs).
Local Abbreviation udata := (unfold_data sig defs).

Lemma eqb_same_ctx (G : Ctx K) : eqctx G G = true.
Proof. exact (proj1 (proj2 (proj2 (syntax_eqb_refl sig eqb_refl))) G). Qed.
Lemma eqb_same_ty (A : Ty K) : eqty A A = true.
Proof. exact (proj1 (syntax_eqb_refl sig eqb_refl) A). Qed.

Lemma u_former k ix s : defs k = None -> utm (former k ix s) = former k (udata ix) (usub s).
Proof. intros free. cbn [unfold_tm]. now rewrite free. Qed.
Lemma u_coh D A s : utm (coh D A s) = coh (uctx D) (uty A) (usub s).
Proof. reflexivity. Qed.
Lemma u_sext s t : usub (sub_extend s t) = sub_extend (usub s) (utm t).
Proof. reflexivity. Qed.
Lemma comp_unfold D A : is_comp D A = true -> is_comp (uctx D) (uty A) = true.
Proof. intros c. apply is_comp_shape in c as [-> ->]. reflexivity. Qed.
Lemma id_unfold v : is_id v = true -> is_id (utm v) = true.
Proof.
  destruct v as [|D A [|[|] f]| |]; cbn [is_id]; try discriminate.
  intros e. apply andb_true_iff in e as [d a].
  apply (proj1 (proj2 (proj2 (syntax_eqb_sound K _ (eqb_const_sound sig))))) in d.
  apply (proj1 (syntax_eqb_sound K _ (eqb_const_sound sig))) in a. subst D A. reflexivity.
Qed.
Lemma head_unfold u n ix s0 : iota_head u = Some (n, ix, s0) -> iota_head (utm u) = Some (n, udata ix, usub s0).
Proof.
  destruct u as [| | |k ix' s]; cbn [iota_head]; try discriminate.
  destruct (view k) as [m|] eqn:named; [|discriminate].
  destruct (iota_of m) eqn:i; [|discriminate]. destruct (known k ix') eqn:kn; [|discriminate].
  intros [= <- <- <-]. rewrite (u_former _ _ _ (known_free _ _ kn)). cbn [iota_head].
  now rewrite named, i, (known_unfold _ _ kn).
Qed.
Lemma head_or_ends_unfold u x : or_else (iota_head u) (ends u) = Some x -> is_id (utm u) = false.
Proof.
  destruct u as [i| D A s|k|k ix s]; cbn [iota_head or_else]; try discriminate.
  - intros e. apply ends_coh in e as (D' & A' & s' & [= -> -> ->] & c). cbn [unfold_tm].
    now apply comp_not_id, comp_unfold.
  - destruct (view k); [|discriminate]. destruct (iota_of _ && known k ix) eqn:kn; [|discriminate].
    apply andb_true_iff in kn as [_ kn]. intros _. now rewrite (u_former _ _ _ (known_free k ix kn)).
Qed.

Fixpoint ends_unfold t n ix s0 {struct t} :
  ends t = Some (n, ix, s0) -> ends (utm t) = Some (n, udata ix, usub s0)
with last_unfold s n ix s0 {struct s} :
  last_factor s = Some (n, ix, s0) -> last_factor (usub s) = Some (n, udata ix, usub s0).
Proof.
  - destruct t as [i|D A s|k|k ix' s]; cbn [ends]; try discriminate.
    destruct (is_comp D A) eqn:c; [|discriminate]. rewrite u_coh. cbn [ends]. rewrite (comp_unfold D A c).
    destruct s as [|[|q z] v]; try discriminate. rewrite !u_sext.
    destruct (is_id v) eqn:idv.
    + rewrite (id_unfold v idv). apply last_unfold.
    + intros e. assert (next : or_else (iota_head (utm v)) (ends (utm v)) = Some (n, udata ix, usub s0)).
      { unfold or_else in *. destruct (iota_head v) as [[[n' ix''] s']|] eqn:hv.
        - injection e as -> -> ->. now rewrite (head_unfold v _ _ _ hv).
        - rewrite (ends_unfold v n ix s0 e). now rewrite (ends_no_head _ _ (ends_unfold v n ix s0 e)). }
      unfold or_else in e. now rewrite (head_or_ends_unfold v _ e).
  - destruct s as [|q u]; [discriminate|]. rewrite u_sext. cbn [last_factor].
    unfold or_else. destruct (iota_head u) as [[[n' ix''] s']|] eqn:hu.
    + intros [= -> -> ->]. now rewrite (head_unfold u _ _ _ hu).
    + intros e. rewrite (ends_unfold u n ix s0 e). now rewrite (ends_no_head _ _ (ends_unfold u n ix s0 e)).
Qed.

Lemma domain_unfold p a : domain p = Some a -> domain (utm p) = Some (utm a).
Proof.
  destruct p as [|D A s| |]; cbn [domain]; try discriminate.
  do 5 (destruct s as [|s ?]; try discriminate). destruct s; [|discriminate].
  now intros [= ->].
Qed.

Lemma unfold_scoped n :
  (forall A : Ty K, True) /\
  (forall t, scoped_tm n t -> scoped_tm n (utm t)) /\
  (forall G : Ctx K, True) /\
  (forall s, scoped_sub n s -> scoped_sub n (usub s)).
Proof.
  apply syntax_ind; cbn [scoped_tm scoped_sub unfold_tm unfold_sub]; intros; try tauto.
  destruct (defs k) as [d|] eqn:found; [|cbn [scoped_tm]; tauto].
  destruct (Nat.eqb (sub_len K s) (len (def_arity sig d))) eqn:size; [|cbn [scoped_tm]; tauto].
  apply Nat.eqb_eq in size. apply (subst_scoped n (usub s)); [tauto|].
  rewrite u_sub_len, size. exact (bodies k d found).
Qed.
Lemma scoped_unfold n t : tm_scoped n t = true -> tm_scoped n (utm t) = true.
Proof. rewrite !(proj1 (proj2 (scope_test n))). apply (proj1 (proj2 (unfold_scoped n))). Qed.

Fixpoint candidates_unfold t p {struct t} : In p (candidates t) -> In (utm p) (candidates (utm t))
with sub_candidates_unfold s p {struct s} : In p (sub_candidates s) -> In (utm p) (sub_candidates (usub s)).
Proof.
  - destruct t as [i|D A s|k|k ix s]; intros here; apply in_inv in here.
    + destruct here as [<-|[]]. apply candidate_self.
    + destruct here as [<-|here]; [apply candidate_self|right]. now apply sub_candidates_unfold.
    + destruct here as [<-|[]]. apply candidate_self.
    + destruct here as [<-|here]; [apply candidate_self|]. cbn [candidates] in here.
      destruct (known k ix) eqn:kn; [|destruct here]. rewrite (u_former _ _ _ (known_free k ix kn)).
      right. cbn [candidates]. rewrite (known_unfold k ix kn). now apply sub_candidates_unfold.
  - destruct s as [|q u]; cbn [sub_candidates unfold_sub]; [intros []|].
    rewrite !in_app_iff. intros [here|here]; [left; now apply sub_candidates_unfold|right; now apply candidates_unfold].
Qed.

End Unfold.
End Ends.
