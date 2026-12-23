(* Examples for Core/StructuresGrpd.v. The table is the kernel's (Core/Kernel.v)
   with the structure rows read through grpd_rows: one line differs. The
   example is the core Core(Y) := last(W groupoid; e : W → Y). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Brep Core.StructureNames Core.Structures Core.Desc Core.Kernel Core.StructuresGrpd.
Import ListNotations.

Abbreviation name := (head Empty_set).
Definition no_def (a b : Empty_set) : bool := match a with end.
Definition rows (k : name) (ix : Data name) : option (row name) := match k with
  | rule c => coh_rows rule (same_head no_def) c ix
  | structure b => grpd_rows structure rule b ix
  | descent d => desc_rows structure rule descent d ix
  | defined _ => None end.
Definition T : table name := {|
  term_rows := rows; type_rows := fun _ _ => None; same_name := same_head no_def;
  same_name_sound := same_head_sound no_def (fun a => match a with end);
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition checks (G : Ctx name) t A := Typing.checks name T 60 G t A.
Definition ctx_ok (G : Ctx name) := check_ctx name T (check_premises name T 60) G.

Abbreviation st_ := (@structure Empty_set).
Abbreviation rl_ := (@rule Empty_set).
Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Definition ar (x y : nat) : Ty name := arr star (var x) (var y).
(* (Y; W; e : W → Y), W labelled *)
Definition Ec := ctx [star; star; ar 1 0].
Definition grp : labels := [(1, inv)].
Definition hd k i ls s : Tm name := former (structure (mk_st k false 1 i)) (d_ctx Ec ls d_nil) s.
Definition Y1 := ctx [star].
Definition Core := hd s_form 1 grp (ids 1).
Definition iota := hd s_gen 2 grp (ids 1).
Definition cC := hd s_gen 3 grp (ids 1).
Definition rC := hd s_gen 4 grp (ids 1).
Definition c1 X := cot st_ X.
Example core_formed : checks Y1 Core star = true. Proof. vm_compute. reflexivity. Qed.
Example iota_typed : checks Y1 iota (arr star Core (var 0)) = true. Proof. vm_compute. reflexivity. Qed.
(* The core's own datum: c : a ≡ b and r : |c| ≡ u at C₁(Core) *)
Example core_datum_c : checks Y1 cC (datum_c st_ Core) = true. Proof. vm_compute. reflexivity. Qed.
Example core_datum_r : checks Y1 rC (subst_ty (datum_r st_ rl_ Core 3) (sub_extend (sub_extend (sub_extend (ids 1) Core) iota) cC)) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma core_datum_wf : ok_tm name T Y1 cC (datum_c st_ Core).
Proof. exact (snd (checks_sound _ _ 60 _ _ _ core_datum_c)). Qed.

(* Factor: a groupoid W with e : W → Y and its datum gives W → Core(Y), and e ≡ [σ] ; ι *)
Definition Ec' := with_datum st_ rl_ Ec [1].
Example datum_context_ok : ctx_ok Ec' = true. Proof. vm_compute. reflexivity. Qed.
Definition lift := hd s_lift 1 grp (ids 5).
Example lift_typed : checks Ec' lift (arr star (var 1) Core) = true. Proof. vm_compute. reflexivity. Qed.
Example lift_cell : checks Ec' (hd s_lift_cell 2 grp (ids 5))
  (eqv (arr star (var 1) (var 0)) (var 2) (comp (var 1) Core lift (var 0) iota)) = true.
Proof. vm_compute. reflexivity. Qed.
(* (unit): [υ] ≡ 1 *)
Example unit_ok : checks Y1 (hd s_unit 1 grp (ids 1))
  (eqv (arr star Core Core) (hd s_lift 1 grp (sub_extend (sub_extend (sub_extend (sub_extend (ids 1) Core) iota) cC) rC)) (unit_ star Core)) = true.
Proof. vm_compute. reflexivity. Qed.

(* Refused *)
(* the lift at a W without its datum *)
Example lift_without_datum : checks Ec (hd s_lift 1 grp (ids 3)) (arr star (var 1) Core) = false.
Proof. vm_compute. reflexivity. Qed.
(* the datum given by an arrow: c : a → b and r : c ≡ u, a well-typed context *)
Definition ab1 := arr (arr star (c1 (var 1)) (var 1)) (end_a st_ (var 1)) (end_b st_ (var 1)).
Definition Ec_arrow := ctx [star; star; ar 1 0; ab1; eqv ab1 (var 3) (ucell st_ (var 1))].
Example arrow_datum_context_ok : ctx_ok Ec_arrow = true. Proof. vm_compute. reflexivity. Qed.
Example lift_at_arrow : checks Ec_arrow (hd s_lift 1 grp (ids 5)) (arr star (var 1) Core) = false.
Proof. vm_compute. reflexivity. Qed.
(* the label on an operation, a label other than inv, a carrier labelled twice, a first signature *)
Example label_on_operation : rows (structure (mk_st s_form false 1 1)) (d_ctx Ec [(2, inv)] d_nil) = None.
Proof. reflexivity. Qed.
Example label_ps : rows (structure (mk_st s_form false 1 1)) (d_ctx Ec [(1, ps)] d_nil) = None.
Proof. reflexivity. Qed.
Example label_twice : rows (structure (mk_st s_form false 1 1)) (d_ctx Ec [(1, inv); (1, inv)] d_nil) = None.
Proof. reflexivity. Qed.
Example label_first : rows (structure (mk_st s_form true 1 1)) (d_ctx Ec grp d_nil) = None.
Proof. reflexivity. Qed.
(* Without the label, Core(Y) is Y itself: the last structure (W; e : W → Y) *)
Example unlabelled_is_last : checks Y1 (hd s_form 1 [] (ids 1)) star = true. Proof. vm_compute. reflexivity. Qed.
