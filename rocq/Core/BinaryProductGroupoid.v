(* A binary product of groupoids is a retract of its free groupoid.
   The retraction uses only the two ordinary product projections. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Contract Core.Cells Core.Subst Core.Equations Core.CarrierData
  Core.Structures Core.StructureNames.
From CaTTExp Require Core.TopGroupoid.
From CaTTExp Require Import Core.BinaryProductMaps Core.GroupoidRetract Core.FreeGroupoidMaps.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation P := (BinaryProductMaps.P).
Local Abbreviation leg := (BinaryProductMaps.leg).

Definition product_groupoids_context :=
  ctx_of [star; star; datum_c st A; datum_r st cell A 2; datum_c st B; datum_r st cell B 4].

Local Definition reflect := free_groupoid_object P.
Local Definition into := mp P reflect (free_groupoid_unit P).
Local Definition reflect_c := free_groupoid_comparison P.
Local Definition reflect_r := free_groupoid_arrow_law P.
Local Definition factor_arguments (target : Tm K) j d e :=
  subs [P; target; leg j; v d; v e].
Local Definition factor target j d e := free_groupoid_factor (factor_arguments target j d e).
Local Definition factor_law target j d e :=
  subst_tm free_groupoid_factor_comparison (factor_arguments target j d e).
Local Definition to_A := factor A 3 2 3.
Local Definition to_B := factor B 4 4 5.
Local Definition retraction :=
  at_head st s_lift false 2 2 (sig_ix (prod_sig (K := K))) (subs [A; B; reflect; to_A; to_B]).
Local Definition out := mp reflect P retraction.
Local Definition round_trip := cmp into out.
Local Definition leg_projection j :=
  usual_lift_cell_at st cell bare_same (@multimap Empty_set) false 2 j
    (sig_ix (prod_sig (K := K))) (subs [A; B; reflect; to_A; to_B]).
Local Definition round_trip_leg target j d e :=
  let q := mp P target (leg j) in
  let f := mp reflect target (factor target j d e) in
  let projection := eqn reflect target (tm f) (tm (cmp out q)) (leg_projection j) in
  let agrees := eqn P target (tm (cmp into f)) (tm q) (factor_law target j d e) in
  pf (path cell (assoc cell into out q)
    [pre_ cell into (turn cell projection); agrees; turn cell (one_l cell q)]).

Local Definition map_comparison_arguments :=
  subs [A; B; P; leg 3; leg 4; tm round_trip; tm (id_ P);
    round_trip_leg A 3 2 3; round_trip_leg B 4 4 5].
Local Lemma map_comparison_arguments_ok :
  ok_sub K bare_kernel product_groupoids_context map_comparison_arguments binary_product_map_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Definition product_groupoid_retraction :=
  subst_tm binary_product_map_comparison map_comparison_arguments.
Theorem product_groupoid_retraction_ok :
  ok_tm K bare_kernel product_groupoids_context product_groupoid_retraction
    (eqv (hom P P) (tm round_trip) (tm (id_ P))).
Proof. exact (tm_subst K bare_kernel _ _ _ map_comparison_arguments_ok eq_refl _ _ binary_product_map_comparison_ok). Qed.

Local Definition groupoid_args :=
  subs [P; reflect; tm into; tm out; product_groupoid_retraction; reflect_c; reflect_r].
Local Lemma groupoid_args_ok :
  ok_sub K bare_kernel product_groupoids_context groupoid_args groupoid_retract_context.
Proof.
  apply ok_snoc; [|].
  2: { refine (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60) _ _ _ _). vm_compute. reflexivity. }
  apply ok_snoc; [|].
  2: { refine (infer_sound K bare_kernel (check_premises K bare_kernel 60)
         (check_premises_sound K bare_kernel 60) _ _ _ _). vm_compute. reflexivity. }
  apply ok_snoc; [|exact product_groupoid_retraction_ok].
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition product_groupoid_path := subst_tm groupoid_retract_path groupoid_args.
Definition product_groupoid_beta := subst_tm groupoid_retract_beta groupoid_args.

Theorem product_groupoid_data :
  (ok_tm K bare_kernel product_groupoids_context product_groupoid_path (datum_c st P) *
   ok_tm K bare_kernel product_groupoids_context product_groupoid_beta
     (subst_ty (datum_r st cell P 6) (sub_extend (ids 6) product_groupoid_path)))%type.
Proof.
  destruct groupoid_retract_data as [path beta]. split.
  - exact (tm_subst K bare_kernel _ _ _ groupoid_args_ok eq_refl _ _ path).
  - exact (tm_subst K bare_kernel _ _ _ groupoid_args_ok eq_refl _ _ beta).
Qed.

Print Assumptions product_groupoid_retraction_ok.
Print Assumptions product_groupoid_data.

(* A groupoid in a context consists of three actual kernel terms. *)
Definition groupoid_arrow_type (X c : Tm K) :=
  eqv (arr (hom (cot st X) X) (end_a st X) (end_b st X))
    (arrow_of cell (hom (cot st X) X) (end_a st X) (end_b st X) c) (ucell st X).

Record groupoid_at (D : Ctx K) := {
  groupoid_object : Tm K;
  groupoid_comparison : Tm K;
  groupoid_arrow_law : Tm K;
  groupoid_object_ok : ok_tm K bare_kernel D groupoid_object star;
  groupoid_comparison_ok : ok_tm K bare_kernel D groupoid_comparison (datum_c st groupoid_object);
  groupoid_arrow_law_ok : ok_tm K bare_kernel D groupoid_arrow_law
    (groupoid_arrow_type groupoid_object groupoid_comparison)
}.
Arguments groupoid_object {D}.
Arguments groupoid_comparison {D}.
Arguments groupoid_arrow_law {D}.

Local Lemma product_object_ok : ok_tm K bare_kernel product_groupoids_context P star.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Definition binary_groupoid_at D (a b : groupoid_at D) : groupoid_at D.
Proof.
  set (args := subs [groupoid_object a; groupoid_object b; groupoid_comparison a;
    groupoid_arrow_law a; groupoid_comparison b; groupoid_arrow_law b]).
  assert (typed : ok_sub K bare_kernel D args product_groupoids_context).
  { unfold args. apply ok_snoc; [|exact (groupoid_arrow_law_ok _ b)].
    apply ok_snoc; [|exact (groupoid_comparison_ok _ b)].
    apply ok_snoc; [|exact (groupoid_arrow_law_ok _ a)].
    apply ok_snoc; [|exact (groupoid_comparison_ok _ a)].
    apply ok_snoc; [|exact (groupoid_object_ok _ b)].
    apply ok_snoc; [constructor|exact (groupoid_object_ok _ a)]. }
  destruct product_groupoid_data as [comparison comparison_law].
  refine {| groupoid_object := subst_tm P args;
            groupoid_comparison := subst_tm product_groupoid_path args;
            groupoid_arrow_law := subst_tm product_groupoid_beta args |}.
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ product_object_ok).
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ comparison).
  - exact (tm_subst K bare_kernel _ _ _ typed eq_refl _ _ comparison_law).
Defined.

Local Definition terminal_data_type :=
  ctx_of [star; datum_c st (v 0); datum_r st cell (v 0) 1].
Definition terminal_groupoid_at (D : Ctx K) : groupoid_at D.
Proof.
  assert (into : ok_sub K bare_kernel D sub_empty empty) by constructor.
  pose proof (sub_subst K bare_kernel _ _ _ into eq_refl _ _ TopGroupoid.top_groupoid
    (eq_refl : ctx_in terminal_data_type = true)) as typed.
  refine {| groupoid_object := TopGroupoid.top_;
            groupoid_comparison := TopGroupoid.top_c;
            groupoid_arrow_law := TopGroupoid.top_r |}.
  - exact (var_subst K bare_kernel _ _ _ typed eq_refl 0 star eq_refl).
  - exact (var_subst K bare_kernel _ _ _ typed eq_refl 1 (datum_c st (v 0)) eq_refl).
  - exact (var_subst K bare_kernel _ _ _ typed eq_refl 2 (datum_r st cell (v 0) 1) eq_refl).
Defined.

(* The nullary product is terminal and a one-factor product is the
   supplied groupoid itself. The order of the remaining entries is kept. *)
Fixpoint finite_groupoid_product D (factors : list (groupoid_at D)) : groupoid_at D :=
  match factors with
  | [] => terminal_groupoid_at D
  | a :: tail => match tail with
    | [] => a
    | _ :: _ => binary_groupoid_at D a (finite_groupoid_product D tail)
    end
  end.

Print Assumptions binary_groupoid_at.
Print Assumptions finite_groupoid_product.
