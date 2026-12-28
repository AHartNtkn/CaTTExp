(* Core/Contract.v on the examples of notes/invertible-cells-by-coherence.md §3,
   with the Gray side condition in place of CaTT's condition on variables. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.CellsTyped Core.Side Core.Contract Core.ContractRun Core.ContractInduction Core.ContractInverse.
Import ListNotations.

(* The coherence rule and heads about which nothing is known but their arity and type *)
Inductive name := rule_ (c : coh_name) | head_ (n : nat).
Definition name_eqb a b := match a, b with rule_ a, rule_ b => coh_name_eqb a b | head_ n, head_ m => Nat.eqb n m | _, _ => false end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; intros e; f_equal; [now apply coh_name_eqb_sound|now apply Nat.eqb_eq]. Qed.
Definition table_with (heads : list (Ctx name * Ty name)) : table name := {|
  term_rows := fun k ix => match k, ix with
    | rule_ c, _ => coh_rows rule_ name_eqb c ix
    | head_ n, d_nil => option_map (fun h => {| premises := []; arity := fst h; result := snd h |}) (nth_error heads n) | _, _ => None end;
  same_name := name_eqb; same_name_sound := name_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := one_input |}.
Definition T := table_with [].
Notation c_ := (coh_ rule_).
Definition ctx (As : list (Ty name)) := context As.
Definition args (ts : list (Tm name)) := arguments ts.
Definition o x y : Ty name := arr star x y.
Definition e x y : Ty name := eqv star x y.
Definition v := @var name.
(* The coherence at A over D is accepted: the checker types it at the variables of D *)
Definition accepted D A := checks name T 40 D (c_ D A (ids (len D))) A.
(* D and A are typed, so a refusal is the rule's *)
Definition typed D A := check_ctx name T (check_premises name T 40) D && check_ty name T (check_premises name T 40) D A.
Definition refused D A := typed D A && negb (accepted D A).

Definition comp x y z f g := then_ (K := name) star x y z f g.
Definition one x := unit_ (K := name) star x.
Definition rf B u := refl_ rule_ B u.

(* x, y, c : x ≡ y, z, d : y ≡ z *)
Definition C1 := ctx [star; star; e (v 0) (v 1)].
Definition C2 := ctx [star; star; e (v 0) (v 1); star; e (v 1) (v 3)].
Definition arrow x y c := c_ C1 (o (v 0) (v 1)) (args [x; y; c]).
Definition inverse x y c := c_ C1 (e (v 1) (v 0)) (args [x; y; c]).
Definition trans x y c z d := c_ C2 (e (v 0) (v 3)) (args [x; y; c; z; d]).
Example arrow_accepted : accepted C1 (o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example inverse_accepted : accepted C1 (e (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example trans_accepted : accepted C2 (e (v 0) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
Example same_cell : accepted C1 (eqv (e (v 0) (v 1)) (v 2) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example cancel : accepted C1 (eqv (e (v 0) (v 0)) (trans (v 0) (v 1) (v 2) (v 0) (inverse (v 0) (v 1) (v 2))) (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example involution : accepted C1 (eqv (e (v 0) (v 1)) (inverse (v 1) (v 0) (inverse (v 0) (v 1) (v 2))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example inverse_of_composite : accepted C2 (eqv (e (v 3) (v 0)) (inverse (v 0) (v 3) (trans (v 0) (v 1) (v 2) (v 3) (v 4)))
  (trans (v 3) (v 1) (inverse (v 1) (v 3) (v 4)) (v 0) (inverse (v 0) (v 1) (v 2)))) = true. Proof. vm_compute. reflexivity. Qed.
Example arrow_of_composite : accepted C2 (eqv (o (v 0) (v 3)) (arrow (v 0) (v 3) (trans (v 0) (v 1) (v 2) (v 3) (v 4)))
  (comp (v 0) (v 1) (v 3) (arrow (v 0) (v 1) (v 2)) (arrow (v 1) (v 3) (v 4)))) = true. Proof. vm_compute. reflexivity. Qed.
Example arrow_of_refl : accepted (ctx [star]) (eqv (o (v 0) (v 0)) (arrow (v 0) (v 0) (rf star (v 0))) (one (v 0))) = true. Proof. vm_compute. reflexivity. Qed.

(* Mixed contexts. x, z, f : x → z, y, c : x ≡ y: f is moved along c. *)
Definition Mv := ctx [star; star; o (v 0) (v 1); star; e (v 0) (v 3)].
Definition move x z f y c := c_ Mv (o (v 3) (v 1)) (args [x; z; f; y; c]).
Example move_accepted : accepted Mv (o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example move_at_refl : accepted (ctx [star; star; o (v 0) (v 1)]) (eqv (o (v 0) (v 1)) (move (v 0) (v 1) (v 2) (v 0) (rf star (v 0))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
Example move_is_composite : accepted Mv (eqv (o (v 3) (v 1)) (move (v 0) (v 1) (v 2) (v 3) (v 4))
  (comp (v 3) (v 0) (v 1) (arrow (v 3) (v 0) (inverse (v 0) (v 3) (v 4))) (v 2))) = true. Proof. vm_compute. reflexivity. Qed.
(* x, y, f f' : x → y, c : f ≡ f', z, g : y → z *)
Definition Wh := ctx [star; star; o (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 2) (v 3); star; o (v 1) (v 5)].
Example whisker_accepted : accepted Wh (eqv (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 1) (v 5) (v 3) (v 6))) = true. Proof. vm_compute. reflexivity. Qed.
(* CaTT's coherences *)
Definition A3 := ctx [star; star; o (v 0) (v 1); star; o (v 1) (v 3); star; o (v 3) (v 5)].
Definition assoc_l := comp (v 0) (v 3) (v 5) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (v 6).
Definition assoc_r := comp (v 0) (v 1) (v 5) (v 2) (comp (v 1) (v 3) (v 5) (v 4) (v 6)).
Example associator : accepted A3 (eqv (o (v 0) (v 5)) assoc_l assoc_r) = true. Proof. vm_compute. reflexivity. Qed.
Example associator_arrow : accepted A3 (arr (o (v 0) (v 5)) assoc_l assoc_r) = true. Proof. vm_compute. reflexivity. Qed.
(* "t is invertible" is x, y, c : x ≡ y, t, d : |c| ≡ t; then t', q : t ≡ t' *)
Definition Hy := ctx [star; star; e (v 0) (v 1); o (v 0) (v 1); eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (v 2)) (v 3); o (v 0) (v 1); eqv (o (v 0) (v 1)) (v 3) (v 5)].
Example along_cell : accepted Hy (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example along_arrow : accepted Hy (eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (v 2)) (v 5)) = true. Proof. vm_compute. reflexivity. Qed.
(* (eqv): x, y, t : x → y, s s' : y → x, l : s ; t ≡ 1, r : t ; s' ≡ 1 *)
Definition Bi (L R : Ty name -> Tm name -> Tm name -> Ty name) := ctx [star; star; o (v 0) (v 1); o (v 1) (v 0); o (v 1) (v 0);
  L (o (v 1) (v 1)) (comp (v 1) (v 0) (v 1) (v 3) (v 2)) (one (v 1)); R (o (v 0) (v 0)) (comp (v 0) (v 1) (v 0) (v 2) (v 4)) (one (v 0))].
Definition Inv := Bi eqv eqv.
Definition in_ G t A := checks name T 40 G t A.
Example data_gives_cell : in_ Inv (eqv_of rule_ star (ids 7)) (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example its_arrow : in_ Inv (eqv_arrow rule_ star (ids 7)) (eqv (o (v 0) (v 1)) (arrow (v 0) (v 1) (eqv_of rule_ star (ids 7))) (v 2)) = true. Proof. vm_compute. reflexivity. Qed.
(* One dimension up: a b : ⋆, f g : a → b, t : f → g *)
Definition H := o (v 0) (v 1).
Definition Inv2 := ctx [star; star; H; H; arr H (v 2) (v 3); arr H (v 3) (v 2); arr H (v 3) (v 2);
  eqv (arr H (v 3) (v 3)) (then_ H (v 3) (v 2) (v 3) (v 5) (v 4)) (unit_ H (v 3)); eqv (arr H (v 2) (v 2)) (then_ H (v 2) (v 3) (v 2) (v 4) (v 6)) (unit_ H (v 2))].
Example data_gives_cell_2 : in_ Inv2 (eqv_of rule_ H (ids 9)) (eqv H (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
(* Not from an adjunction, whose l and r are arrows *)
Example adjunction_gives_no_cell : (check_ctx name T (check_premises name T 40) (Bi arr_last arr_last), in_ (Bi arr_last arr_last) (eqv_of rule_ star (ids 7)) (e (v 0) (v 1))) = (true, false). Proof. vm_compute. reflexivity. Qed.

(* Interchange with one invertible factor. Whiskers of directed cells: *)
Definition Wl := ctx [star; star; H; H; arr H (v 2) (v 3); star; o (v 1) (v 5)].
Definition Wr := ctx [star; star; H; star; o (v 1) (v 3); o (v 1) (v 3); arr (o (v 1) (v 3)) (v 4) (v 5)].
Definition left_of x y f f' a z g := coh Wl (arr (o (v 0) (v 5)) (comp (v 0) (v 1) (v 5) (v 2) (v 6)) (comp (v 0) (v 1) (v 5) (v 3) (v 6))) (args [x; y; f; f'; a; z; g]).
Definition right_of x y f z g g' b := coh Wr (arr (o (v 0) (v 3)) (comp (v 0) (v 1) (v 3) (v 2) (v 4)) (comp (v 0) (v 1) (v 3) (v 2) (v 5))) (args [x; y; f; z; g; g'; b]).
Definition arrow_2 := c_ (ctx [star; star; H; H; eqv H (v 2) (v 3)]) (arr H (v 2) (v 3)) (args [v 0; v 1; v 2; v 3; v 4]).
Definition Ich (R : Ty name -> Tm name -> Tm name -> Ty name) := ctx [star; star; H; H; R H (v 2) (v 3); star; o (v 1) (v 5); o (v 1) (v 5); arr (o (v 1) (v 5)) (v 6) (v 7)].
Definition fg i j := comp (v 0) (v 1) (v 5) (v i) (v j).
Definition way_1 a := then_ (o (v 0) (v 5)) (fg 2 6) (fg 3 6) (fg 3 7) (left_of (v 0) (v 1) (v 2) (v 3) a (v 5) (v 6)) (right_of (v 0) (v 1) (v 3) (v 5) (v 6) (v 7) (v 8)).
Definition way_2 a := then_ (o (v 0) (v 5)) (fg 2 6) (fg 2 7) (fg 3 7) (right_of (v 0) (v 1) (v 2) (v 5) (v 6) (v 7) (v 8)) (left_of (v 0) (v 1) (v 2) (v 3) a (v 5) (v 7)).
Definition ich (R : Ty name -> Tm name -> Tm name -> Ty name) a b : Ty name := R (arr (o (v 0) (v 5)) (fg 2 6) (fg 3 7)) a b.
Example interchange : accepted (Ich eqv) (ich eqv (way_1 arrow_2) (way_2 arrow_2)) = true. Proof. vm_compute. reflexivity. Qed.
(* With two directed cells: no ≡, and an arrow in one direction only *)
Example interchange_directed : map (fun A => (accepted (Ich arr_last) A, refused (Ich arr_last) A))
  [ich eqv (way_1 (v 4)) (way_2 (v 4)); ich arr_last (way_1 (v 4)) (way_2 (v 4)); ich arr_last (way_2 (v 4)) (way_1 (v 4))] = [(false, true); (false, true); (true, false)].
Proof. vm_compute. reflexivity. Qed.

(* Refused, over typed contexts and at typed types *)
Definition F1 := ctx [star; star; H].
Example no_inverse_of_an_arrow : refused F1 (o (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example no_cell_from_an_arrow : refused F1 (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example a_loop_is_not_refl : refused (ctx [star; e (v 0) (v 0)]) (eqv (e (v 0) (v 0)) (v 1) (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example two_cells_not_joined : refused (ctx [star; star; e (v 0) (v 1); e (v 0) (v 1)]) (eqv (e (v 0) (v 1)) (v 2) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.
(* Inverse data in the context is not contracted. Only (eqv) uses it. *)
(* c, c' : a ≡ b and d : c ≡ c', all to be contracted: d can go first, and then c
   ends the contraction. After c, no step at c' is left to make (ContractChosen.v). *)
Example order_matters : let D := ctx [star; star; e (v 0) (v 1); e (v 0) (v 1); eqv (e (v 0) (v 1)) (v 2) (v 3)] in
  let next_ c s := match s with Some s => take (refl_ rule_) all D s c | None => None end in
  let start := Some (ids 5) in
  (match next_ 2 (next_ 4 start) with Some s => next all D s | None => Some 0 end,
   match next_ 2 start with Some _ => true | None => false end, match next_ 3 (next_ 2 start) with Some _ => true | None => false end) = (None, true, false).
Proof. vm_compute. reflexivity. Qed.
Example inverse_data_stays : refused Inv (e (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example no_move_backwards : refused Mv (o (v 1) (v 3)) = true. Proof. vm_compute. reflexivity. Qed.

(* (con): contraction of y and c at the end of a context, for c in either direction. The
   inverse of c : x ≡ y from refl_x : x ≡ x, and |c|⁻¹ for c : y ≡ x from 1_x. *)
Definition C1' := ctx [star; star; e (v 1) (v 0)].
Definition inv_ co s := con rule_ co C1 (e (v 1) (v 0)) s.
Definition arrow_' co s := con rule_ co C1' (o (v 0) (v 1)) s.
Example con_inverse : in_ C1 (inv_ false (args [v 0; v 1; v 2; rf star (v 0)])) (e (v 1) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example con_reversed : in_ C1' (arrow_' false (args [v 0; v 1; v 2; one (v 0)])) (o (v 0) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
(* (con-β): at y := x and c := refl_x the value is p *)
Example con_value : in_ (ctx [star; e (v 0) (v 0)]) (inv_ true (ids 2)) (eqv (e (v 0) (v 0)) (inv_ false (args [v 0; v 0; rf star (v 0); v 1])) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example con_value_reversed : in_ (ctx [star; o (v 0) (v 0)]) (arrow_' true (ids 2)) (eqv (o (v 0) (v 0)) (arrow_' false (args [v 0; v 0; rf star (v 0); v 1])) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
(* The row is there when the last two entries are y and a cell between y and a term without y,
   and the type is not ⋆ *)
Definition con_row D C := match coh_rows rule_ name_eqb (con_name false) (con_ix D C) with Some _ => true | None => false end.
Example con_reads : [con_row C1 (e (v 1) (v 0)); con_row C1 star; con_row C2 (e (v 0) (v 3)); con_row (ctx [star; star; e (v 0) (v 1); star]) (o (v 0) (v 1));
  con_row (ctx [star; e (v 0) (v 0)]) (o (v 0) (v 0)); con_row (ctx [star; star; o (v 0) (v 1)]) (o (v 0) (v 1))] = [true; false; true; false; false; false].
Proof. vm_compute. reflexivity. Qed.
(* f : x → z moved along c : x ≡ y *)
Definition Mv_f p := con rule_ false Mv (o (v 3) (v 1)) (args [v 0; v 1; v 2; v 3; v 4; p]).
Example con_moves : in_ Mv (Mv_f (v 2)) (o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
(* Refused: 1_x and 1_z, whose types are not x → z *)
Example wrong_instance : map (fun i => in_ Mv (Mv_f (one (v i))) (o (v 3) (v 1))) [0; 1] = [false; false]. Proof. vm_compute. reflexivity. Qed.
(* What is left is listed in the order in which it is a pasting context, if there is one, whatever
   its order in Δ. x, z, h : x → z, y, f, g, c : f ; g ≡ h leaves x, z, y, f, g, a pasting context in
   the order x, y, f, z, g. [listed_as order] is the coherence with what is left in a given order:
   only the one that is computed is accepted (contraction_unique). *)
Definition listed_as order D A := match contraction rule_ all D with
  | Some (_, k, l) => let keep := args (map v order) in former (rule_ plain_name) (index D A (laid_out D k l keep order) (subst_ty A (compose k (reordering l keep))) keep) (ids (len D))
  | None => v 0 end.
Definition in_order order D A := checks name T 40 D (listed_as order D A) A.
Definition Late := ctx [star; star; H; star; o (v 0) (v 3); o (v 3) (v 1); eqv H (comp (v 0) (v 3) (v 1) (v 4) (v 5)) (v 2)].
Example late : (accepted Late H, map (fun order => in_order order Late H) [[0; 1; 3; 4; 5]; [0; 3; 4; 1; 5]]) = (true, [false; true]). Proof. vm_compute. reflexivity. Qed.
(* Refused: an entry left out, listed twice, or one that was contracted *)
Example late_wrong : map (fun order => in_order order Late H) [[0; 3; 4; 1]; [0; 3; 4; 1; 1]; [0; 2; 4; 1; 5]; [0; 3; 4; 1; 5; 5]] = [false; false; false; false]. Proof. vm_compute. reflexivity. Qed.
(* A cell between two variables removes the later one (the examples of the two ends,
   notes/contraction-without-display.md). In Ends1, x, z, f : x → z, y, c : y ≡ x,
   that is y, and what is left is a pasting context. In Ends2, x, z, y, f : x → y, w,
   g : y → w, c : z ≡ w, it is w, and what is left is listed as x, y, f, z, g. *)
Definition Ends1 := ctx [star; star; H; star; e (v 3) (v 0)].
Definition Ends2 := ctx [star; star; star; o (v 0) (v 2); star; o (v 2) (v 4); e (v 1) (v 4)].
Example ends_typed : typed Ends1 (o (v 3) (v 1)) && typed Ends2 H = true. Proof. vm_compute. reflexivity. Qed.
Example ends_1 : accepted Ends1 (o (v 3) (v 1)) && in_order [0; 1; 2] Ends1 (o (v 3) (v 1)) = true. Proof. vm_compute. reflexivity. Qed.
Example ends_2 : (accepted Ends2 H, map (fun order => in_order order Ends2 H) [[0; 1; 2; 3; 5]; [0; 2; 3; 1; 5]]) = (true, [false; true]). Proof. vm_compute. reflexivity. Qed.
(* The dual of a composite of two 2-cells: x, y, f, g, a : g → f, h, b : h → g *)
Definition Down := ctx [star; star; H; H; arr H (v 3) (v 2); H; arr H (v 5) (v 3)].
Definition down := then_ H (v 5) (v 3) (v 2) (v 6) (v 4).
Example dual_composite : let A := eqv (arr H (v 5) (v 2)) down down in (accepted Down A, map (fun order => in_order order Down A) [[0; 1; 2; 3; 4; 5; 6]; [0; 1; 5; 3; 6; 2; 4]]) = (true, [false; true]). Proof. vm_compute. reflexivity. Qed.

(* The two closed facts that induction needs of a shape (Core/ContractInduction.v),
   up to dimension 6, over any heads *)
Definition shape_checks hs m k : bool := let A := shape (K := name) m k in let has t B := checks name (table_with hs) 60 (disk A) t B in
  has (refl_ rule_ (generic A) (top A)) (eqv (generic A) (top A) (top A)) &&
  (Nat.eqb (m + k) 0 || is_pattern rule_ name_eqb (disk A) (pattern rule_ A) && has (pattern rule_ A) (generic A)).
Definition shapes n := flat_map (fun d => map (fun m => (m, d - m)) (seq 0 (S d))) (seq 0 (S n)).
Lemma shapes_checked hs : forallb (fun p => shape_checks hs (fst p) (snd p)) (shapes 6) = true. Proof. vm_compute. reflexivity. Qed.
Lemma name_eqb_refl a : name_eqb a a = true. Proof. destruct a as [[|[]|[]|[]]|n]; cbn; auto using Nat.eqb_refl. Qed.
Lemma shape_ok hs m k : m + k <= 6 -> refl_good rule_ (table_with hs) (shape m k) * (m + k <> 0 -> pattern_good rule_ (table_with hs) (shape m k)).
Proof.
  intros le. pose proof (proj1 (forallb_forall _ _) (shapes_checked hs) (m, k)) as here.
  assert (listed : In (m, k) (shapes 6)).
  { unfold shapes. apply in_flat_map. exists (m + k). split; [apply in_seq; lia|]. apply in_map_iff. exists m. split; [f_equal; lia|apply in_seq; lia]. }
  specialize (here listed). cbn [fst snd] in here. unfold shape_checks in here. apply andb_true_iff in here as [r p]. split.
  - exact (snd (checks_sound _ _ _ _ _ _ r)).
  - intros other. destruct (Nat.eqb_spec (m + k) 0); [contradiction|]. cbn [orb] in p. apply andb_true_iff in p as [p q]. split; [exact p|exact (snd (checks_sound _ _ _ _ _ _ q))].
Qed.
(* Induction on c : a ≡_B y into any type of cells A, up to dimension 6, over any heads *)
Section Six.
Context (hs : list (Ctx name * Ty name)).
Local Notation S := (table_with hs).
Lemma shape_of G A : ok_ty name S G A -> last_gaps A = true -> dim A <= 6 -> refl_good rule_ S A * (is_star A = false -> pattern_good rule_ S A).
Proof.
  intros d l le. pose proof (has_shape S G A d l) as found.
  assert (some : { mk | generic A = shape (fst mk) (snd mk) /\ dim A = fst mk + snd mk }).
  { destruct (find (fun mk => eqb_ty name name_eqb (generic A) (shape (fst mk) (snd mk)) && Nat.eqb (dim A) (fst mk + snd mk)) (shapes 6)) as [mk|] eqn:e.
    - apply find_some in e as [_ e]. apply andb_true_iff in e as [e f]. exists mk. split; [exact (proj1 (eqb_sound name name_eqb name_eqb_sound) _ _ e)|now apply Nat.eqb_eq].
    - exfalso. destruct found as (m & k & g & f & _). pose proof (find_none _ _ e (m, k)) as no. cbn [fst snd] in no.
      rewrite g, f, Nat.eqb_refl, (proj1 (eqb_refl name name_eqb name_eqb_refl)) in no. discriminate no.
      unfold shapes. apply in_flat_map. exists (m + k). split; [apply in_seq; lia|]. apply in_map_iff. exists m. split; [f_equal; lia|apply in_seq; lia]. }
  destruct some as [[m k] [g f]]. cbn [fst snd] in *. destruct (shape_ok hs m k ltac:(lia)) as [r p]. destruct (shape_facts rule_ S A) as [to_r to_p]. rewrite g in to_r, to_p.
  split; [exact (to_r r)|]. intros other. apply to_p, p. rewrite <- f. now destruct A.
Qed.
Context (P : Ctx name) (B : Ty name) (a : Tm name) (A : Ty name) (wP : ok_ctx name S P) (dB : ok_ty name S P B) (da : ok_tm name S P a B)
  (sA : is_star A = false) (dA : ok_ty name S (motive_ctx P B a) A) (lB : last_gaps B = true) (sB6 : dim B <= 6).
Definition induction := ind_ok rule_ S (fun _ _ _ e _ => e) name_eqb_refl P B a A wP dB da sA dA (refl_typed_at rule_ S P B a (fst (shape_of P B dB lB sB6)) (last_low B lB) dB da).
Definition induction_at_base := ind_at_base rule_ S (fun _ _ _ e _ => e) name_eqb_refl P B a A wP dB da sA dA (refl_typed_at rule_ S P B a (fst (shape_of P B dB lB sB6)) (last_low B lB) dB da).
End Six.

(* |c| and (eqv), at types of dimension up to 6, over any heads *)
Section Inverses.
Context (hs : list (Ctx name * Ty name)) (G : Ctx name) (A : Ty name) (shape : has_arrows A = true) (dA : ok_ty name (table_with hs) G A) (small : dim A <= 6).
Let lA : last_gaps A = true := all_last A (arrows_below (table_with hs) G A shape dA).
Definition arrow_of_cell a b c wfG := arrow_ok rule_ (table_with hs) (fun _ _ _ e _ => e) name_eqb_refl G A a b c (fst (shape_of hs G A dA lA small)) wfG shape dA.
Definition cell_of_inverse a b t s s' l r := eqv_of_ok rule_ (table_with hs) (fun _ _ _ e _ => e) name_eqb_refl unit_shape then_shape G A a b t s s' l r shape dA.
Definition arrow_of_inverse a b t s s' l r da db dt ds ds' dl dr := eqv_arrow_ok rule_ (table_with hs) (fun _ _ _ e _ => e) name_eqb_refl unit_shape then_shape G A a b t s s' l r shape dA
  da db dt ds ds' dl dr (fst (shape_of hs G A dA lA small)).
End Inverses.

(* Patterns are made of variables and coherences, also in an argument that
   contraction drops (review of PR 2856). q : x ≡ x is (eqv) on 1_x with
   inverse data. q ≡ refl and q⁻¹ ≡ refl are refused, though q is typed. *)
Definition P1 := ctx [star].
Definition u1 := one (v 0).
Definition l1 := c_ P1 (eqv (o (v 0) (v 0)) (comp (v 0) (v 0) (v 0) u1 u1) u1) (args [v 0]).
Definition q := eqv_of rule_ star (args [v 0; v 0; u1; u1; u1; l1; l1]).
Example q_typed : in_ P1 q (e (v 0) (v 0)) = true. Proof. vm_compute. reflexivity. Qed.
Example q_not_refl : refused P1 (eqv (e (v 0) (v 0)) q (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.
Example q_inverse_not_refl : refused P1 (eqv (e (v 0) (v 0)) (inverse (v 0) (v 0) q) (rf star (v 0))) = true. Proof. vm_compute. reflexivity. Qed.

(* The rows with the acceptance test as a parameter: at the globular test they are the rows *)
Example rows_with_globular : forall c ix, coh_rows_with (K := name) rule_ name_eqb (fun _ => false) (globular_accept (K := name)) c ix = coh_rows rule_ name_eqb c ix.
Proof. reflexivity. Qed.
