(* The terms that the rules name, (con), (eqv), (arrow), the residuals and the operation symbols *)
From CaTTExp.Tests Require Export Common.
From CaTTExp.Facts Require Import SharedOperationSymbols.
(* identities, composites, whiskerings and cells at the free arrow, for cells of the dimensions 0 to 3 between maps with three inputs. The side
   condition of each coherence is decided *)
Definition side_of (t : tm) : test := match t with coh D A _ => J (j_side (s_coherent D A)) | _ => J (j_tm [] (v 0) star) end.
Definition H (n : nat) := Hom (Some ([v 0; v 1; v 2], v 3)) 1 (map (fun i => (To, v (2 * i + 4), v (2 * i + 5))) (seq 0 n)).
Definition cell_of n := Cel (H n) (v 9).
Definition after n m := Cel (with_face (upto m (H n)) To (tgt (H n) m) (v 20)) (v 21).
Definition before n m := Cel (with_face (upto m (H n)) To (v 20) (src (H n) m)) (v 21).
Definition plug : plugs := [Some ([v 30; v 31], v 32); None; Some ([], v 33)].
Definition named (_ : unit) : list test := map side_of
  ([refl (H 2) (v 9); idt (H 2) (v 9); idt (H 0) (v 9); id_ob (v 3); arrow_of (H 1) (v 6) (v 6) (v 7); arrow_of (Hom None 0 []) (v 0) (v 1) (v 3);
    mv 1 (H 0) (v 9) (v 9) (v 9) (v 9) (v 9) (v 9) (v 9)]
   ++ map term ([cmp 0 (cell_of 1) (after 1 0); cmp 0 (cell_of 2) (after 2 0); pcmp 0 (before 3 0) (cell_of 3); cmp 1 (cell_of 3) (after 3 1); cmp 2 (cell_of 3) (after 3 2)]
   ++ map (fun n => whisk plug None (cell_of n)) [0; 1; 2; 3]
   ++ map (fun n => whisk plug (Some (Post [v 1] [v 2; v 3] (v 7) (v 8))) (cell_of n)) [0; 1; 2]
   ++ flat_map (fun n => map (fun k => at_arrow (the_I k) (Cel (set_gap k (H n)) (v 9))) [0; 1; 2]) [0; 1; 2] ++ [at_arrow (the_I 1) (cell_of 3)])).

(* (arrow) at j = 0 and j = 1, with (con) and (con-β) along its telescope *)
Definition G0 := G [star; star; star; star; star; maps [v 0; v 1; v 2] (v 3); maps [v 0; v 1; v 2] (v 3); cell To 1 (maps [v 0; v 1; v 2] (v 3)) (v 5) (v 6)].
Definition a0 := arr [v 7] [v 6; v 5] (v 4) [] (v 2) (v 1) (v 0).
Definition H1 := arr_hom [v 0] [v 1] (v 2) [(v 3, v 4)].
Definition G1 := G [star; star; star; maps [v 0; I_; v 1] (v 2); maps [v 0; I_; v 1] (v 2); ty_of (arr_end 1 H1 false); ty_of (arr_end 1 H1 true); ty_of (tens (the_I 1) H1 (v 5) (v 6))].
Definition a1 := arr [v 7] [v 6] (v 5) [(v 4, v 3)] (v 2) (v 1) (v 0).
Definition arrows (_ : unit) : list test := map (T G0) (map a0 [0; 1; 2; 3]) ++ map (T G1) (map a1 [0; 1; 2; 3] ++
  let E := eArr [v 7] [v 6] (v 5) [(v 4, v 3)] (v 2) (v 1) (v 0) in let H := arr_hom [v 7] [v 6] (v 5) [(v 4, v 3)] in
  let C := cell Eq 1 (wk_ty 4 (ty_of H)) (wk 4 (a1 0)) (v 3) in let p := refl H (a1 0) in [con E C p [a1 3; a1 2; a1 1; a1 0]; conb E C p]).

(* The last join of the target of a two-dimensional cylinder is a literal equality. *)
Example arrow_tensor_two_dimensional_target_join :
  let H := arr_hom [] [] (v 5) [(v 4, v 3); (v 2, v 1)] in
  let I := the_I 0 in
  let left := pcmp 0 (at_arrow I (face false 0 H)) (Cel (arr_end 0 H true) (v 0)) in
  let right := at_arrow I (face true 1 H) in
  tgt (hom_of left) 1 = src (hom_of right) 1.
Proof. vm_compute; reflexivity. Qed.

(* The lift and its three comparisons in each slot of a three-input multimap. *)
Local Definition arrow_in_slot (j slot : nat) : list test :=
  let Xs := firstn slot [v 0; v 1] in let Ys := skipn slot [v 0; v 1] in let Z := v 2 in
  let bs := map (fun i => (v (3 + 2 * i), v (4 + 2 * i))) (seq 0 j) in
  let H := arr_hom Xs Ys Z bs in
  let boundaries := flat_map (fun i => let A := ty_of (upto i H) in [A; A]) (seq 0 j) in
  let Γ := G ([star; star; star] ++ boundaries ++
    [ty_of (arr_end slot H false); ty_of (arr_end slot H true);
     ty_of (tens (the_I slot) H (v (3 + 2 * j)) (v (4 + 2 * j)))]) in
  let index := lower (length Γ) in
  let lift := arr (map index Xs) (map index Ys) (index Z)
    (map (fun '(s, t) => (index s, index t)) bs) (v 2) (v 1) (v 0) in
  map (T Γ) (map lift [0; 1; 2; 3]).

Definition arrows_by_dimension (_ : unit) : list test :=
  flat_map (fun j => flat_map (arrow_in_slot j) [0; 1; 2]) [0; 1; 2].

Definition Gr := G [star; star; star; star; maps [v 0; v 1; v 2] (v 3)].
Definition residuals (_ : unit) : list test := map (T Gr) (map (res true (v 4) (v 1) [v 3; v 2] (v 0)) [0; 1] ++ map (res false (v 2) (v 1) [v 4; v 3] (v 0)) [0; 1] ++
  let E := eRes true (v 4) (v 1) [v 3; v 2] (v 0) in let A := maps [v 3; v 2] (resid true (v 4) (v 1)) in let r := res true (v 4) (v 1) [v 3; v 2] (v 0) in
  let C := eqT (wk_ty 2 A) (wk 2 (r 0)) (v 1) in let p := reflT A (r 0) in [con E C p [r 1; r 0]; conb E C p]).
(* (eqv) between objects and between multimaps *)
Definition Ge := G [star; star; maps [v 0] (v 1); maps [v 1] (v 0); maps [v 1] (v 0); eqT (maps [v 1] (v 1)) (thenm (v 1) (v 0) (v 1) (v 3) (v 2)) (id_ob (v 1));
  eqT (maps [v 0] (v 0)) (thenm (v 0) (v 1) (v 0) (v 2) (v 4)) (id_ob (v 0))].
Definition mm := maps [v 0; v 1] (v 2).
Definition Hm := Hom (Some ([v 0; v 1], v 2)) 1 [].
Definition cc a b t := Cel (with_face Hm To a b) t.
Definition Gc := G [star; star; star; mm; mm; cell To 1 mm (v 3) (v 4); cell To 1 mm (v 4) (v 3); cell To 1 mm (v 4) (v 3);
  eq_ (with_face Hm To (v 4) (v 4)) (term (seqc (cc (v 4) (v 3) (v 6)) (cc (v 3) (v 4) (v 5)))) (idt Hm (v 4));
  eq_ (with_face Hm To (v 3) (v 3)) (term (seqc (cc (v 3) (v 4) (v 5)) (cc (v 4) (v 3) (v 7)))) (idt Hm (v 3))].
Definition inverse_examples (object_gap multimap_gap : nat) : list test :=
  map (fun b => T Ge (inv b object_gap star (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))) [false; true] ++
  map (fun b => T Gc (inv b multimap_gap (maps [v 9; v 8] (v 7)) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))) [false; true].
Definition inverses (_ : unit) : list test := inverse_examples 0 1.
Definition wrong_inverse_gaps (_ : unit) : list test := inverse_examples 1 0.
(* the identity morphism at El, and the objects of (prod), (img) and (fill). The type of the symbol h is formed over its arity *)
Definition symbols hs : list test :=
  map (fun h _ => let '(Γ, A) := shared_kernel_symbol h in Check_judgment (j_ty Γ A)) hs.
Definition objects (_ : unit) : list test :=
  (let Γ := G [star; star; maps [v 0] (v 1)] in [T Γ (fst (self_pull (v 2) (v 1) (v 0))); T Γ (snd (self_pull (v 2) (v 1) (v 0)))]) ++
  map (T (G [star; star])) [proj1 (v 1) (v 0); proj2 (v 1) (v 0); can (v 1) (v 0)] ++ gens_ok (G [star]) (core_sg (v 0)) ++ gens_ok [] S_sg ++ gens_ok [] Q_sg ++ symbols [0; 1; 2; 3].
Definition image_and_fill_symbols (_ : unit) : list test := symbols [4; 5; 6; 7].

Definition symbol_applications (_ : unit) : list test :=
  let Γ := G [star; star; maps [v 0] (v 1)] in
  (fun _ => Infer_term Γ (Img (v 2) (v 1) (v 0))) ::
  map (fun h _ => let D := fst (shared_kernel_symbol h) in Infer_term D (op h (ids (length D))))
    (seq 0 symbol_count).

Lemma symbols_exact hs :
  symbols hs = map (fun h => let '(Γ, A) := kernel_symbol h in J (j_ty Γ A)) hs.
Proof.
  unfold symbols. apply map_ext. intro h.
  rewrite shared_kernel_symbol_exact. now destruct (kernel_symbol h).
Qed.

Lemma symbol_applications_exact :
  symbol_applications tt =
  (let Γ := G [star; star; maps [v 0] (v 1)] in
   T Γ (Img (v 2) (v 1) (v 0)) ::
   map (fun h => let D := fst (kernel_symbol h) in T D (op h (ids (length D))))
     (seq 0 symbol_count)).
Proof.
  unfold symbol_applications. apply (f_equal (cons _)). apply map_ext. intro h.
  now rewrite shared_kernel_symbol_exact.
Qed.

Example operation_symbols_at_registry_boundary :
  let Σ := [Opaque [] star point] in
  symbol Σ 7 = Some (kernel_symbol 7) /\
  symbol Σ 8 = Some ([], star) /\
  symbol [] 8 = None /\
  symbol Σ 9 = None.
Proof. repeat split; reflexivity. Qed.

Example term_rules_reject_indices_at_the_bound :
  let P := Sg First [carrier] in
  Forall (fun t => rule_tm [] [] t = None /\ forall A ps, ~ rule [] (j_tm [] t A) ps)
    [gen P (sg_size P); lft P [point] (sg_mor P); a0 4; res true (v 4) (v 1) [v 3; v 2] (v 0) 2].
Proof.
  assert (reject : forall t, rule_tm [] [] t = None ->
    rule_tm [] [] t = None /\ forall A ps, ~ rule [] (j_tm [] t A) ps).
  { intros t missing. split; [exact missing|].
    intros A ps found. apply term_rule_iff in found. now rewrite missing in found. }
  repeat (apply Forall_cons; [apply reject; reflexivity|]).
  constructor.
Qed.
