(* The duality D on the coherence rule for ≡ (Core/Contract.v). D reverses every
   cell of dimension 2 and above: t → u and t ≡ u between cells of dimension
   ≥ 1 become D u → D t and D u ≡ D t. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Syntax TypingWith Pasting PastingCheck GraySupport Duality PasteDual GrayDual GrayDualRaw DualShapes Pure.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Pure Core.Side Core.Maps Core.CellsNatural Core.DualCoh Core.Contract Core.Variables Core.ContractRun Core.ContractSteps Core.ContractInduction Core.ContractInverse Core.ContractNatural.
Import ListNotations.
Module Old := CaTTExp.Syntax.
Notation pcd := PasteDual.pcd.
Notation pcq := PasteDual.pcq.

Section Dual.
Context {K : Type} (cell : coh_name -> K) (T : table K).
Hypothesis name_refl : forall k, same_name K T k k = true.
(* Which names are those of the coherence rule *)
Context (name_of : K -> option coh_name) (name_of_cell : forall c, name_of (cell c) = Some c) (name_of_sound : forall k c, name_of k = Some c -> k = cell c).
(* The images of the other formers *)
Context (terms : K -> Data K -> Data K -> option (nat * Tm K)).
Local Notation same := (same_name K T).
Local Notation refl_ := (refl_ cell).
Local Notation arrow_of := (arrow_of cell).
Local Notation ok_ctx := (ok_ctx K T). Local Notation ok_ty := (ok_ty K T). Local Notation ok_tm := (ok_tm K T). Local Notation ok_sub := (ok_sub K T).

Definition back (n : nat) : bool := negb (Nat.eqb n 0).
(* From the dual pasting context to the context with the dual types in the old order *)
Definition turned (G : Ctx K) : Sub K := reorder (pcq (pcd (plain_ctx G))) (ids (len G)).
Definition dual_ctx (G : Ctx K) : Ctx K := up_ctx (pcd (plain_ctx G)).

(* The image of a coherence, given its index and the mapped index. refl_u goes to
   refl at D u, and |c| to |D c|. In any other coherence only what is left after
   the contraction is reordered. *)
Definition refl_shape (ix : Data K) : bool := match ix with
  | d_ctx (extend P H) _ _ => eqb_tm K same (refl_ H (var (len P))) (former (cell plain_name) ix (ids (S (len P)))) | _ => false end.
Definition arrow_shape (ix : Data K) : bool := match ix with
  | d_ctx (extend (extend (extend P H) _) _) _ _ => eqb_tm K same (arrow_of H (var (len P)) (var (S (len P))) (var (S (S (len P))))) (former (cell plain_name) ix (ids (S (S (S (len P)))))) | _ => false end.
Definition turned_arrow (H : Ty K) (a b c : Tm K) : Tm K := if back (dim H) then arrow_of H b a c else arrow_of H a b c.
Definition general_dual (ix0 ix : Data K) : Data K := match ix0, ix with
  | d_ctx D _ (d_ty _ (d_ctx G0 _ (d_ty _ (d_sub keep _)))), d_ctx D' _ (d_ty A' (d_ctx _ _ (d_ty A0' _))) =>
      index D' A' (dual_ctx G0) (subst_ty A0' (turned G0)) (reorder (pcq (plain_ctx G0)) keep)
  | _, _ => ix end.
Definition arity_of (ix : Data K) : Ctx K := match ix with d_ctx D _ _ => D | _ => empty end.
Definition result_of (ix : Data K) : Ty K := match ix with d_ctx _ _ (d_ty A _) => A | _ => star end.
Definition plain_dual (ix0 ix : Data K) : Tm K :=
  if refl_shape ix0 then match ix with d_ctx (extend P H) _ _ => refl_ H (var (len P)) | _ => junk end
  else if arrow_shape ix0 then match ix with d_ctx (extend (extend (extend P H) _) _) _ _ => turned_arrow H (var (len P)) (var (S (len P))) (var (S (S (len P)))) | _ => junk end
  else former (cell plain_name) (general_dual ix0 ix) (ids (len (arity_of ix))).

(* c : a ≡ b gives b ≡ a, by induction over the generic cell a *)
Definition turn_cell (A : Ty K) (a b c : Tm K) : Tm K := let n := len (poles A) in
  ind cell (disk A) (generic A) (var n) (eqv (generic A) (var (S n)) (var n)) false (sub_extend (sub_extend (sub_extend (sub_extend (boundary A) a) b) c) (refl_ A a)).

(* The second form: the pattern is replaced by the dual pattern. *)
Definition via_dual (co : bool) (ix0 ix : Data K) : Tm K := match ix0, ix with
  | d_ctx D ls _, d_ctx D' _ (d_ty A' (d_ctx G0' _ (d_ctx _ _ (d_ty _ (d_tm (former _ ixb s) (d_sub r _)))))) =>
      let P := arity_of ixb in let B := result_of ixb in let r' := compose s r in
      let b := former (cell plain_name) ixb (ids (len P)) in let iv := via_ix D' ls A' G0' P B b r' in
      if co then match contraction cell (marked ls) D' with
        | Some (_, k, _) => turn_cell (subst_ty A' k) (former (cell (via_name false)) iv k) (subst_tm b r') (former (cell (via_name true)) iv (ids (len G0')))
        | None => junk end
      else former (cell (via_name false)) iv (ids (len D'))
  | _, _ => junk end.

(* (eqv): inverse data of t is inverse data of D t, with the two inverses exchanged. *)
Definition eqv_dual (co : bool) (G0 G : Ty K) : Tm K :=
  let n := len (poles G) in let v i := var (n + i) in let flip_ := back (dim G0) in
  let x := if flip_ then v 1 else v 0 in let y := if flip_ then v 0 else v 1 in
  let unit_type z := arr G z z in
  let l := turn_cell (unit_type (v 1)) (unit_ G (v 1)) (if flip_ then then_ G (v 1) (v 0) (v 1) (v 2) (v 3) else then_ G (v 1) (v 0) (v 1) (v 3) (v 2)) (v 5) in
  let r := turn_cell (unit_type (v 0)) (unit_ G (v 0)) (if flip_ then then_ G (v 0) (v 1) (v 0) (v 4) (v 2) else then_ G (v 0) (v 1) (v 0) (v 2) (v 4)) (v 6) in
  let args := if flip_ then data_sub G x y (v 2) (v 4) (v 3) r l else data_sub G x y (v 2) (v 3) (v 4) l r in
  if co then turn_cell (arr G x y) (arrow_of G x y (eqv_of cell G args)) (v 2) (eqv_arrow cell G args)
  else eqv_of cell G args.

(* (con): D turns c round, and the rule has both directions of c, so the image of con is
   con at the image of its index. The image of (con-β) is it turned round. *)
Definition con_dual (co : bool) (ix : Data K) : Tm K := match ix with
  | d_ctx D' [] (d_ty C' d_nil) => match contractible same D' with
      | Some (G', B', u') => let n := len G' in let C0 := subst_ty C' (start cell G' B' u') in
          if co then turn_at cell (extend G' C0) C0 (con cell false D' C' (sub_extend (start cell G' B' u') (var n))) (var n) (con cell true D' C' (ids (S n)))
          else con cell false D' C' (ids (S (len D')))
      | None => junk end
  | _ => junk end.
Definition dual_image (k : K) (ix0 ix : Data K) : option (nat * Tm K) := match name_of k with
  | None => terms k ix0 ix
  | Some plain_name => Some (len (arity_of ix), plain_dual ix0 ix)
  | Some (via_name false) => Some (len (arity_of ix), via_dual false ix0 ix)
  | Some (via_name true) => match ix with d_ctx _ _ (d_ty _ (d_ctx G _ _)) => Some (len G, via_dual true ix0 ix) | _ => None end
  | Some (eqv_name co) => match ix0, ix with d_ty G0 _, d_ty G _ => Some (len (poles G) + 7, eqv_dual co G0 G) | _, _ => None end
  | Some (con_name co) => Some (if co then len (arity_of ix) - 1 else S (len (arity_of ix)), con_dual co ix) end.
Definition dual : @table_map K K := dual_map dual_image.
Local Notation D_ty := (map_ty dual). Local Notation D_tm := (map_tm dual). Local Notation D_ctx := (map_ctx dual).
Local Notation D_sub := (map_sub dual). Local Notation D_data := (map_data dual).

(* One step of D *)
Lemma step_arr A t u : D_ty (arr A t u) = if back (dim A) then arr (D_ty A) (D_tm u) (D_tm t) else arr (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Lemma step_gap A t u g : D_ty (arrg A t u (S g)) = if back (dim A) then arrg (D_ty A) (D_tm u) (D_tm t) (S g) else arrg (D_ty A) (D_tm t) (D_tm u) (S g). Proof. reflexivity. Qed.
Lemma step_eqv A t u : D_ty (eqv A t u) = if back (dim A) then eqv (D_ty A) (D_tm u) (D_tm t) else eqv (D_ty A) (D_tm t) (D_tm u). Proof. reflexivity. Qed.
Lemma dual_last A : last_gaps (D_ty A) = last_gaps A.
Proof. induction A as [|B IH t u [|g]|B IH t u]; [reflexivity|rewrite step_arr|rewrite step_gap|rewrite step_eqv]; destruct (back (dim B)); cbn [last_gaps]; now rewrite IH. Qed.
Lemma step_former k ix s : D_tm (former k ix s) = put_tm (dual_image k ix (D_data ix)) (D_sub s). Proof. reflexivity. Qed.
Lemma step_snoc s t : D_sub (sub_extend s t) = sub_extend (D_sub s) (D_tm t). Proof. reflexivity. Qed.
Lemma step_ctx G A : D_ctx (extend G A) = extend (D_ctx G) (D_ty A). Proof. reflexivity. Qed.
Lemma dual_dim_ A : dim (D_ty A) = dim A.
Proof.
  induction A as [|B IH t u [|g]|B IH t u]; [reflexivity|..].
  1: rewrite step_arr. 2: rewrite step_gap. 3: rewrite step_eqv. 1,2,3: destruct (back (dim B)); cbn [dim]; f_equal; exact IH.
Qed.

Lemma D_var i : D_tm (var i) = var i. Proof. reflexivity. Qed.

(* The generic cell of the dual type. Its poles are those of A in another
   order, so what is said is that its boundary is D of A's boundary. *)
Record dual_sphere_at (A : Ty K) (H := D_ty (generic A)) : Prop := {
  same_poles : poles (D_ty A) = poles H; same_generic : generic (D_ty A) = generic H; same_len : len (poles H) = len (poles A);
  same_boundary : compose (boundary H) (D_sub (boundary A)) = boundary (D_ty A);
  dual_scope : sub_in (len (poles A)) (boundary H) = true /\ ty_in (len (poles A)) H = true }.
(* Over types with every gap the first or the last; a map's list of inputs under a
   cell in a middle gap is not read by this duality (notes/open-issues.md, S127) *)
Lemma dual_sphere A : low_gaps A = true -> dual_sphere_at A.
Proof.
  assert (below : forall (r : Sub K) t u n, sub_len r = n -> sub_lookup (sub_extend (sub_extend r t) u) n = t /\ sub_lookup (sub_extend (sub_extend r t) u) (S n) = u).
  { intros r t u n <-. cbn [sub_lookup sub_len]. rewrite !Nat.eqb_refl. split; [|reflexivity]. destruct (Nat.eqb_spec (sub_len r) (S (sub_len r))); [lia|reflexivity]. }
  assert (weak : forall (A B : Ty K) t u, dual_sphere_at A -> let P := len (poles A) in let H := D_ty (generic A) in
     compose (boundary H) (sub_extend (sub_extend (D_sub (boundary A)) t) u) = boundary (D_ty A) /\ sub_in (S (S P)) (boundary H) = true /\ ty_in (S (S P)) H = true).
  { intros A' _ t u [_ _ _ b [s1 s2]]. cbn zeta. assert (L : sub_len (D_sub (boundary A')) = len (poles A')) by (rewrite map_sub_len; apply boundary_len). split; [|split].
    - rewrite !(proj2 (proj2 unused)); [exact b|rewrite L; exact s1|cbn [sub_len]; rewrite L; refine (proj2 (proj2 (in_more _ _ _)) _ s1); lia].
    - refine (proj2 (proj2 (in_more _ _ _)) _ s1); lia.
    - refine (proj1 (in_more _ _ _) _ s2); lia. }
  induction A as [|B IH t u [|[|gg]]|B IH t u]; intros low; cbn [low_gaps] in low; try (apply andb_true_iff in low as [low0 low]; try discriminate low0); try specialize (IH low).
  - constructor; try reflexivity. split; reflexivity.
  - destruct (sphere_arr B t u) as [p [g b]]. destruct (weak B B (D_tm t) (D_tm u) IH) as [w1 [w2 w3]]. destruct IH as [i1 i2 i3 i4 i5].
    assert (L : sub_len (D_sub (boundary B)) = len (poles B)) by (rewrite map_sub_len; apply boundary_len). destruct (below _ (D_tm t) (D_tm u) _ L) as [at1 at2].
    assert (v1 : Nat.ltb (len (poles B)) (S (S (len (poles B)))) = true) by (apply Nat.ltb_lt; lia). assert (v2 : Nat.ltb (S (len (poles B))) (S (S (len (poles B)))) = true) by (apply Nat.ltb_lt; lia).
    constructor; rewrite ?p, ?b, ?g, !step_arr, ?generic_dim, ?step_snoc; destruct (back (dim B));
      match goal with |- context [arr (D_ty (generic B)) ?x ?y] => destruct (sphere_arr (D_ty (generic B)) x y) as [q1 [q2 q3]]; rewrite ?q1, ?q2, ?q3 | _ => idtac end;
      try match goal with |- context [arr (D_ty B) ?x ?y] => destruct (sphere_arr (D_ty B) x y) as [r1 [r2 r3]]; rewrite ?r1, ?r2, ?r3 end;
      rewrite ?i1, ?i2, ?D_var; cbn [len compose subst_tm sub_in ty_in tm_in]; rewrite ?i3, ?at1, ?at2, ?w1, ?w2, ?w3, ?v1, ?v2; try reflexivity; now split.
  - destruct (sphere_arrg B t u 1 eq_refl) as [p [g b]]. destruct (weak B B (D_tm t) (D_tm u) IH) as [w1 [w2 w3]]. destruct IH as [i1 i2 i3 i4 i5].
    assert (L : sub_len (D_sub (boundary B)) = len (poles B)) by (rewrite map_sub_len; apply boundary_len). destruct (below _ (D_tm t) (D_tm u) _ L) as [at1 at2].
    assert (v1 : Nat.ltb (len (poles B)) (S (S (len (poles B)))) = true) by (apply Nat.ltb_lt; lia). assert (v2 : Nat.ltb (S (len (poles B))) (S (S (len (poles B)))) = true) by (apply Nat.ltb_lt; lia).
    constructor; rewrite ?p, ?b, ?g, !step_gap, ?generic_dim, ?step_snoc; destruct (back (dim B));
      match goal with |- context [arrg (D_ty (generic B)) ?x ?y _] => destruct (sphere_arrg (D_ty (generic B)) x y 1 eq_refl) as [q1 [q2 q3]]; rewrite ?q1, ?q2, ?q3 | _ => idtac end;
      try match goal with |- context [arrg (D_ty B) ?x ?y _] => destruct (sphere_arrg (D_ty B) x y 1 eq_refl) as [r1 [r2 r3]]; rewrite ?r1, ?r2, ?r3 end;
      rewrite ?i1, ?i2, ?D_var; cbn [len compose subst_tm sub_in ty_in tm_in]; rewrite ?i3, ?at1, ?at2, ?w1, ?w2, ?w3, ?v1, ?v2; try reflexivity; now split.
  - destruct (sphere_eqv B t u) as [p [g b]]. destruct (weak B B (D_tm t) (D_tm u) IH) as [w1 [w2 w3]]. destruct IH as [i1 i2 i3 i4 i5].
    assert (L : sub_len (D_sub (boundary B)) = len (poles B)) by (rewrite map_sub_len; apply boundary_len). destruct (below _ (D_tm t) (D_tm u) _ L) as [at1 at2].
    assert (v1 : Nat.ltb (len (poles B)) (S (S (len (poles B)))) = true) by (apply Nat.ltb_lt; lia). assert (v2 : Nat.ltb (S (len (poles B))) (S (S (len (poles B)))) = true) by (apply Nat.ltb_lt; lia).
    constructor; rewrite ?p, ?b, ?g, !step_eqv, ?generic_dim, ?step_snoc; destruct (back (dim B));
      match goal with |- context [eqv (D_ty (generic B)) ?x ?y] => destruct (sphere_eqv (D_ty (generic B)) x y) as [q1 [q2 q3]]; rewrite ?q1, ?q2, ?q3 | _ => idtac end;
      try match goal with |- context [eqv (D_ty B) ?x ?y] => destruct (sphere_eqv (D_ty B) x y) as [r1 [r2 r3]]; rewrite ?r1, ?r2, ?r3 end;
      rewrite ?i1, ?i2, ?D_var; cbn [len compose subst_tm sub_in ty_in tm_in]; rewrite ?i3, ?at1, ?at2, ?w1, ?w2, ?w3, ?v1, ?v2; try reflexivity; now split.
Qed.

(* refl and |c| depend on the type only by its sphere. *)
Lemma refl_poles A B u w : poles A = poles B -> generic A = generic B -> dim A = dim B -> boundary A = boundary B -> u = w -> refl_ A u = refl_ B w.
Proof. intros p g d b <-. unfold Contract.refl_. rewrite d. cbn [refl_at]. now rewrite p, g, b. Qed.
Lemma coherence_scope r D A s n : sub_in n s = true -> tm_in n (coherence cell r D A s) = true.
Proof. intros h. destruct (coherence_form cell r D A s) as [[G [k [l [_ ->]]]]| ->]; exact h. Qed.
Definition fine (t : Tm K) : Prop := match t with coh empty _ _ => False | _ => True end.
Lemma fine_before t s : fine (subst_tm t s) -> fine t. Proof. now destruct t. Qed.
Lemma eq_true t : eqb_tm K same t t = true. Proof. apply (eqb_refl K same name_refl). Qed.
Lemma put_scoped n (t : Tm K) (s : Sub K) : sub_len s = n -> tm_in n t = true -> put_tm (Some (n, t)) s = subst_tm t s.
Proof. intros <- inside. cbn [put_tm]. now rewrite Nat.eqb_refl, inside. Qed.
Lemma dual_len A : sub_len (D_sub (boundary A)) = len (@poles K A). Proof. rewrite map_sub_len. apply boundary_len. Qed.
Theorem dual_refl A u : low_gaps A = true -> fine (refl_ A u) -> D_tm (refl_ A u) = refl_ (D_ty A) (D_tm u).
Proof.
  intros low. destruct (dual_sphere A low) as [p g l b [s1 s2]]. set (H := D_ty (generic A)) in *.
  assert (d : dim H = dim (D_ty A)) by (unfold H; now rewrite !dual_dim_, generic_dim).
  unfold Contract.refl_ at 1 2. cbn [refl_at]. set (D := extend (poles A) (generic A)). set (v := var (len (poles A))).
  destruct (coherence_form cell (refl_at cell (dim A)) D (eqv (generic A) v v) (sub_extend (boundary A) u)) as [[G0 [k [l0 [c ->]]]]| ->]; [|intros []]. intros _.
  set (ix := index D _ _ _ _). rewrite step_former. unfold dual_image. rewrite name_of_cell.
  assert (shape : refl_shape ix = true).
  { unfold ix, index, refl_shape, D. fold D. fold v. replace (refl_ (generic A) v) with (former (cell plain_name) ix (ids (S (len (poles A))))); [apply eq_true|].
    unfold Contract.refl_. cbn [refl_at]. destruct (generic_shape A) as [-> [-> ->]]. rewrite generic_dim. fold D. fold v. unfold coherence. rewrite c. reflexivity. }
  change (D_data ix) with (d_ctx (extend (D_ctx (poles A)) H) [] (D_data (d_ty (eqv (generic A) v v) (d_ctx G0 [] (d_ty (subst_ty (eqv (generic A) v v) k) (d_sub l0 d_nil)))))).
  unfold plain_dual. rewrite shape. cbn [arity_of len]. rewrite map_len, step_snoc. rewrite put_scoped.
  - unfold Contract.refl_. cbn [refl_at]. rewrite coherence_subst, d. cbn [refl_at]. rewrite <- p, <- g. f_equal. cbn [compose subst_tm]. f_equal; [|apply sub_last, dual_len].
    rewrite (proj2 (proj2 unused)); [exact b|]. now rewrite dual_len.
  - cbn [sub_len]. now rewrite dual_len.
  - unfold Contract.refl_. cbn [refl_at]. apply coherence_scope. cbn [sub_in tm_in]. rewrite (proj2 (proj2 (in_more _ _ (Nat.le_succ_diag_r _))) _ s1). apply Nat.ltb_lt. lia.
Qed.
Lemma dual_arrow A a b c : low_gaps A = true -> fine (arrow_of A a b c) -> D_tm (arrow_of A a b c) = if back (dim A) then arrow_of (D_ty A) (D_tm b) (D_tm a) (D_tm c) else arrow_of (D_ty A) (D_tm a) (D_tm b) (D_tm c).
Proof.
  intros low. destruct (dual_sphere A low) as [p g l bd [s1 s2]]. set (H := D_ty (generic A)) in *.
  assert (d : dim H = dim A) by (unfold H; now rewrite !dual_dim_, generic_dim).
  unfold Contract.arrow_of at 1 2, coh_. set (n := len (poles A)). set (D := extend (extend (extend (poles A) (generic A)) (generic A)) (eqv (generic A) (var n) (var (S n)))).
  destruct (coherence_form cell refl_ D (arr (generic A) (var n) (var (S n))) (sub_extend (sub_extend (sub_extend (boundary A) a) b) c)) as [[G0 [k [l0 [e ->]]]]| ->]; [|intros []]. intros _.
  set (ix := index D _ _ _ _). rewrite step_former. unfold dual_image. rewrite name_of_cell.
  assert (shape : arrow_shape ix = true).
  { unfold ix, index, arrow_shape, D. fold D. fold n. replace (arrow_of (generic A) (var n) (var (S n)) (var (S (S n)))) with (former (cell plain_name) ix (ids (S (S (S n))))); [apply eq_true|].
    unfold Contract.arrow_of, coh_. destruct (generic_shape A) as [-> [-> ->]]. fold n. fold D. unfold coherence. rewrite e. reflexivity. }
  assert (other_shape : refl_shape ix = false).
  { apply not_true_is_false. intros yes. unfold ix, index, refl_shape, D in yes. apply (eqb_sound K same (same_name_sound K T)) in yes. revert yes. unfold Contract.refl_. cbn [refl_at]. fold D.
    match goal with |- coherence cell ?r ?D' ?A' ?s' = _ -> _ => destruct (coherence_form cell r D' A' s') as [(G1 & k1 & l1 & _ & ->)| ->] end; intros yes; [|discriminate]. unfold index in yes. discriminate. }
  change (D_data ix) with (d_ctx (extend (extend (extend (D_ctx (poles A)) H) H) (D_ty (eqv (generic A) (var n) (var (S n))))) [] (D_data (d_ty (arr (generic A) (var n) (var (S n))) (d_ctx G0 [] (d_ty (subst_ty (arr (generic A) (var n) (var (S n))) k) (d_sub l0 d_nil)))))).
  unfold plain_dual. rewrite shape, other_shape. cbn [arity_of len]. rewrite map_len, !step_snoc.
  set (s := sub_extend (sub_extend (sub_extend (D_sub (boundary A)) (D_tm a)) (D_tm b)) (D_tm c)).
  assert (L : sub_len (D_sub (boundary A)) = n) by apply dual_len.
  assert (at_ : sub_lookup s n = D_tm a /\ sub_lookup s (S n) = D_tm b /\ sub_lookup s (S (S n)) = D_tm c) by (unfold s; cbn [sub_lookup sub_len]; rewrite L; decide_eqs; auto).
  assert (whole : compose (boundary H) s = boundary (D_ty A)).
  { unfold s. rewrite !(proj2 (proj2 unused)); [exact bd|..]; cbn [sub_len]; rewrite L; refine (proj2 (proj2 (in_more _ _ _)) _ s1); lia. }
  destruct at_ as [a1 [a2 a3]]. fold n. rewrite put_scoped.
  - unfold turned_arrow. rewrite d. destruct (back (dim A)); unfold Contract.arrow_of, coh_; rewrite coherence_subst, <- p, <- g; f_equal; cbn [compose subst_tm]; now rewrite whole, a1, a2, a3.
  - unfold s. cbn [sub_len]. now rewrite L.
  - unfold turned_arrow. destruct (back (dim H)); unfold Contract.arrow_of, coh_; apply coherence_scope; cbn [sub_in tm_in]; rewrite (proj2 (proj2 (in_more n (S (S (S n))) ltac:(lia))) _ s1), !(proj2 (Nat.ltb_lt _ _)) by lia; reflexivity.
Qed.

(* What the two tests say *)
Lemma refl_shape_spec ix : refl_shape ix = true -> exists H ls rest, ix = d_ctx (extend (poles H) H) ls (d_ty (eqv H (var (len (poles H))) (var (len (poles H)))) rest) /\ generic H = H /\
  refl_ H (var (len (poles H))) = former (cell plain_name) ix (ids (S (len (poles H)))).
Proof.
  unfold refl_shape. destruct ix as [|[|P H] ls rest| | |]; try discriminate. intros e. apply (eqb_sound K same (same_name_sound K T)) in e. pose proof e as e'.
  unfold Contract.refl_ in e'. cbn [refl_at] in e'. match type of e' with coherence cell ?r ?D ?A ?s = _ => destruct (coherence_form cell r D A s) as [[G [k [l [_ f]]]]|f] end; rewrite f in e'; [|discriminate].
  unfold index in e'. injection e' as e1 e2 <- <- _. rewrite <- e1 in *. rewrite e2 in *. exists H. eexists. eexists. split; [reflexivity|]. split; [exact e2|exact e].
Qed.
Lemma arrow_shape_spec ix : arrow_shape ix = true -> exists H ls rest, let n := len (poles H) in ix = d_ctx (extend (extend (extend (poles H) H) H) (eqv H (var n) (var (S n)))) ls (d_ty (arr H (var n) (var (S n))) rest) /\ generic H = H /\
  arrow_of H (var n) (var (S n)) (var (S (S n))) = former (cell plain_name) ix (ids (S (S (S n)))).
Proof.
  unfold arrow_shape. destruct ix as [|[|[|[|P H] H1] C] ls rest| | |]; try discriminate. intros e. apply (eqb_sound K same (same_name_sound K T)) in e. pose proof e as e'.
  unfold Contract.arrow_of, coh_ in e'. match type of e' with coherence cell ?r ?D ?A ?s = _ => destruct (coherence_form cell r D A s) as [[G [k [l [_ f]]]]|f] end; rewrite f in e'; [|discriminate].
  unfold index in e'. injection e' as e1 e2 e3 e4 <- <- _. rewrite <- e1 in *. rewrite e2 in *. subst C H1. exists H. eexists. eexists. split; [reflexivity|]. split; [exact e2|exact e].
Qed.
(* The image of a coherence with the right number of arguments *)
Lemma refl_image H ls rest q : let ix := d_ctx (extend (poles H) H) ls rest in low_gaps H = true -> refl_shape ix = true -> generic H = H -> sub_len q = S (len (poles H)) ->
  D_tm (former (cell plain_name) ix q) = subst_tm (refl_ (D_ty H) (var (len (poles H)))) (D_sub q).
Proof.
  intros ix low shape g L. rewrite step_former. unfold dual_image. rewrite name_of_cell. change (D_data ix) with (d_ctx (extend (D_ctx (poles H)) (D_ty H)) ls (D_data rest)). unfold plain_dual. rewrite shape.
  cbn [arity_of len]. rewrite map_len. apply put_scoped; [now rewrite map_sub_len|]. destruct (dual_sphere H low) as [_ _ _ _ [s1 _]]. rewrite g in s1.
  unfold Contract.refl_. cbn [refl_at]. apply coherence_scope. cbn [sub_in tm_in]. rewrite (proj2 (proj2 (in_more _ _ (Nat.le_succ_diag_r _))) _ s1). apply Nat.ltb_lt. lia.
Qed.
Lemma arrow_image H C ls rest q : let n := len (poles H) in let ix := d_ctx (extend (extend (extend (poles H) H) H) C) ls rest in low_gaps H = true -> refl_shape ix = false -> arrow_shape ix = true -> generic H = H -> sub_len q = S (S (S n)) ->
  D_tm (former (cell plain_name) ix q) = subst_tm (turned_arrow (D_ty H) (var n) (var (S n)) (var (S (S n)))) (D_sub q).
Proof.
  intros n ix low other_ shape g L. rewrite step_former. unfold dual_image. rewrite name_of_cell. change (D_data ix) with (d_ctx (extend (extend (extend (D_ctx (poles H)) (D_ty H)) (D_ty H)) (D_ty C)) ls (D_data rest)). unfold plain_dual. rewrite shape, other_.
  cbn [arity_of len]. rewrite map_len. apply put_scoped; [now rewrite map_sub_len|]. destruct (dual_sphere H low) as [_ _ _ _ [s1 _]]. rewrite g in s1. fold n in s1 |- *.
  unfold turned_arrow. destruct (back _); unfold Contract.arrow_of, coh_; apply coherence_scope; cbn [sub_in tm_in]; rewrite (proj2 (proj2 (in_more n (S (S (S n))) ltac:(lia))) _ s1), !(proj2 (Nat.ltb_lt _ _)) by lia; reflexivity.
Qed.
Lemma general_image D A G0 A0 keep q : let ix := index D A G0 A0 keep in refl_shape ix = false -> arrow_shape ix = false -> sub_len q = len D ->
  D_tm (former (cell plain_name) ix q) = former (cell plain_name) (index (D_ctx D) (D_ty A) (dual_ctx G0) (subst_ty (D_ty A0) (turned G0)) (reorder (pcq (plain_ctx G0)) keep)) (D_sub q).
Proof.
  intros ix o1 o2 L. rewrite step_former. unfold dual_image. rewrite name_of_cell. unfold plain_dual. rewrite o1, o2.
  assert (ar : arity_of (D_data ix) = D_ctx D) by reflexivity. rewrite ar, map_len, put_scoped; [|now rewrite map_sub_len|cbn [tm_in]; apply ids_in; lia].
  cbn [subst_tm]. f_equal. rewrite <- L, <- (map_sub_len dual). apply compose_ids.
Qed.
(* D sends no other term to a variable. *)
Hypothesis solid_terms : forall k ix0 ix n t, terms k ix0 ix = Some (n, t) -> is_var t = false.
Lemma coherence_no_var r D A s : is_var (coherence cell r D A s) = false.
Proof. destruct (coherence_form cell r D A s) as [[G [k [l [_ ->]]]]| ->]; reflexivity. Qed.
Lemma via_no_var co D ls A P B r s : is_var (via cell co D ls A P B r s) = false.
Proof. unfold via. now destruct (contraction cell (marked ls) D) as [[[G k] l]|]. Qed.
Lemma dual_solid t : is_var (D_tm t) = is_var t.
Proof.
  destruct t as [i|G A s|k ix s]; [reflexivity|reflexivity|]. rewrite step_former. unfold put_tm. destruct (dual_image k ix (D_data ix)) as [[n t]|] eqn:e; [|reflexivity]. destruct (_ && _); [|reflexivity]. apply still_no_var. revert e.
  unfold dual_image. destruct (name_of k) as [[|[|]|co|co]|]; [| | | | |apply solid_terms].
  - intros [= _ <-]. unfold plain_dual. destruct (refl_shape ix); [destruct (D_data ix) as [|[|]| | |]; try reflexivity; apply coherence_no_var|].
    destruct (arrow_shape ix); [|reflexivity]. destruct (D_data ix) as [|[|[|[|]]]| | |]; try reflexivity. unfold turned_arrow. destruct (back _); apply coherence_no_var.
  - destruct (D_data ix) as [|? ? [| |? [|? ? ?| | |]| |]| | |]; try discriminate. intros [= _ <-]. unfold via_dual.
    repeat match goal with |- is_var (match ?x with _ => _ end) = false => destruct x; try reflexivity end; apply via_no_var.
  - intros [= _ <-]. unfold via_dual. repeat match goal with |- is_var (match ?x with _ => _ end) = false => destruct x; try reflexivity end.
  - destruct ix as [| |G0 ?| |]; try discriminate. destruct (D_data _) as [| |G ?| |]; try discriminate. intros [= _ <-]. unfold eqv_dual. destruct co; reflexivity.
  - intros [= _ <-]. unfold con_dual. repeat match goal with |- is_var (match ?x with _ => _ end) = false => destruct x; try reflexivity end.
Qed.
End Dual.
