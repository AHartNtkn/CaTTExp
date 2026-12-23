(* The symbols of Core/ImgCells.v in a table with the one coherence rule for ≡
   (Core/Contract.v) and opaque heads for the formers that their arities
   mention. A head has an arity and a type and nothing else, so what is
   checked here is that the four symbols' arities and types are well formed
   and that the checker reads their premises: an Inv premise given at the
   wrong map, or an arrow where ≡ is asked, is refused. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Side Core.Contract Core.ImgCells.
Import ListNotations.

Inductive nm := rule_ (c : coh_name) | head_ (n : nat) | op_ (o : op_name).
Definition nm_eqb a b := match a, b with
  | rule_ a, rule_ b => coh_name_eqb a b | head_ n, head_ m => Nat.eqb n m | op_ a, op_ b => op_eqb a b | _, _ => false end.
Lemma nm_eqb_sound a b : nm_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn; try discriminate; intros h; f_equal;
    [now apply coh_name_eqb_sound|now apply Nat.eqb_eq|now apply op_eqb_sound].
Qed.

Definition v := @var nm.
Definition ctx (As : list (Ty nm)) : Ctx nm := context As.
Definition hd n (ts : list (Tm nm)) : Tm nm := former (head_ n) d_nil (arguments ts).
(* The formers, as opaque heads *)
Definition core L := hd 0 [L].
Definition iota L := hd 1 [L].
Definition img L G g := hd 2 [L; G; g].
Definition pb L G g0 := hd 3 [L; G; g0].
Definition diag L G g0 := hd 4 [L; G; g0].
Definition fact L G g0 := hd 5 [L; G; g0].
Definition cubeobj X := hd 6 [X].
Definition cubemap X Y f := hd 7 [X; Y; f].
Definition oo (x y : Tm nm) : Ty nm := arr star x y.
Definition three := ctx [star; star; oo (v 1) (core (v 0))].
Definition heads : list (Ctx nm * Ty nm) := [
  (ctx [star], star);
  (ctx [star], oo (core (v 0)) (v 0));
  (ctx [star; star; oo (v 1) (v 0)], star);
  (three, star);
  (three, oo (v 1) (pb (v 0) (v 1) (v 2)));
  (three, oo (v 1) (core (img (v 0) (v 1) (then_ star (v 1) (core (v 0)) (v 0) (v 2) (iota (v 0))))));
  (ctx [star], star);
  (ctx [star; star; oo (v 0) (v 1)], oo (cubeobj (v 0)) (cubeobj (v 1)))].

Definition T : table nm := {|
  term_rows := fun k ix => match k, ix with
    | rule_ c, _ => coh_rows rule_ nm_eqb c ix
    | head_ n, d_nil => option_map (fun h => {| premises := []; arity := fst h; result := snd h |}) (nth_error heads n)
    | op_ o, _ => op_rows rule_ op_ core iota img pb diag fact cubeobj cubemap o ix
    | _, _ => None end;
  same_name := nm_eqb; same_name_sound := nm_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := fun _ => 1; width_subst := fun _ _ => le_n _; width_former := fun _ h => False_ind _ (Nat.nle_succ_diag_l 1 h) |}.
Definition accepts := checks nm T 40.

Definition img_ar := img_arity rule_ core pb diag.
Definition cubes_ar := cubes_arity rule_ cubeobj cubemap.
Definition sym k := former (op_ k) d_nil (ids 5).
Definition img_c_type := img_c_ty core iota img.
Definition img_d_type := img_d_ty rule_ op_ core iota img fact.
Definition cubes_c_type : Ty nm := cubes_c_ty.
Definition cubes_d_type := cubes_d_ty rule_ op_.

(* The four symbols at their arities *)
Example img_c_ok : accepts img_ar (sym img_c) img_c_type = true. Proof. vm_compute. reflexivity. Qed.
Example img_d_ok : accepts img_ar (sym img_d) img_d_type = true. Proof. vm_compute. reflexivity. Qed.
Example cubes_c_ok : accepts cubes_ar (sym cubes_c) cubes_c_type = true. Proof. vm_compute. reflexivity. Qed.
Example cubes_d_ok : accepts cubes_ar (sym cubes_d) cubes_d_type = true. Proof. vm_compute. reflexivity. Qed.
Lemma cubes_d_wf : ok_tm nm T cubes_ar (sym cubes_d) cubes_d_type.
Proof. exact (snd (checks_sound _ _ 40 _ _ _ cubes_d_ok)). Qed.
Lemma img_d_wf : ok_tm nm T img_ar (sym img_d) img_d_type.
Proof. exact (snd (checks_sound _ _ 40 _ _ _ img_d_ok)). Qed.

(* A use: (cubes) at a map with Inv(Cube(f)) in a larger context, Z first *)
Definition use_ctx := ctx [star; star; star; oo (v 1) (v 2); eqv star (cubeobj (v 1)) (cubeobj (v 2));
  eqv (oo (cubeobj (v 1)) (cubeobj (v 2))) (arrow_of rule_ star (cubeobj (v 1)) (cubeobj (v 2)) (v 4)) (cubemap (v 1) (v 2) (v 3))].
Example cubes_used : accepts use_ctx (former (op_ cubes_c) d_nil (arguments [v 1; v 2; v 3; v 4; v 5])) (eqv star (v 1) (v 2)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused *)
(* (cubes) from Inv(f) itself, not Inv(Cube(f)): refused because the premise of (cubes)
   is Inv(Cube(f)). (Inv(f) from Inv(f) would be harmless; the point is only that the
   row reads the premise it states.) *)
Definition inv_f_ctx := ctx [star; star; oo (v 0) (v 1); eqv star (v 0) (v 1);
  eqv (oo (v 0) (v 1)) (arrow_of rule_ star (v 0) (v 1) (v 3)) (v 2)].
Definition inv_f_typed := check_ctx nm T (check_premises nm T 40) inv_f_ctx.
Example cubes_from_inv_f_refused : (inv_f_typed, accepts inv_f_ctx (sym cubes_c) cubes_c_type) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* (cubes) with an arrow Cube(X) → Cube(Y) where c : Cube(X) ≡ Cube(Y) is asked *)
Definition arrow_c_ctx := ctx [star; star; oo (v 0) (v 1); oo (cubeobj (v 0)) (cubeobj (v 1));
  eqv (oo (cubeobj (v 0)) (cubeobj (v 1))) (v 3) (cubemap (v 0) (v 1) (v 2))].
Example cubes_arrow_refused :
  (check_ctx nm T (check_premises nm T 40) arrow_c_ctx, accepts arrow_c_ctx (sym cubes_c) cubes_c_type) = (true, false).
Proof. vm_compute. reflexivity. Qed.
(* (img) at g : G → L, not g₀ : G → Core(L). The refusal is already at the
   context: the fibre product G ×_{Core L} G needs g₀ into Core(L). *)
Definition img_bare_ctx := ctx [star; star; oo (v 1) (v 0); eqv star (v 1) (pb (v 0) (v 1) (v 2));
  eqv (oo (v 1) (pb (v 0) (v 1) (v 2))) (arrow_of rule_ star (v 1) (pb (v 0) (v 1) (v 2)) (v 3)) (diag (v 0) (v 1) (v 2))].
Example img_bare_refused :
  (check_ctx nm T (check_premises nm T 40) img_bare_ctx, accepts img_bare_ctx (sym img_c) img_c_type) = (false, false).
Proof. vm_compute. reflexivity. Qed.
(* (img) with the diagonal's ≡ given at another map G → G ×_{Core L} G *)
Definition img_other_ctx := ctx [star; star; oo (v 1) (core (v 0)); eqv star (v 1) (pb (v 0) (v 1) (v 2));
  oo (v 1) (pb (v 0) (v 1) (v 2));
  eqv (oo (v 1) (pb (v 0) (v 1) (v 2))) (arrow_of rule_ star (v 1) (pb (v 0) (v 1) (v 2)) (v 3)) (v 4)].
Example img_other_refused :
  (check_ctx nm T (check_premises nm T 40) img_other_ctx,
   accepts img_other_ctx (former (op_ img_c) d_nil (arguments [v 0; v 1; v 2; v 3; v 5])) img_c_type) = (true, false).
Proof. vm_compute. reflexivity. Qed.
