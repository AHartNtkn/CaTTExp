(* Weights of the raw arguments and contexts inspected by typing premises. *)
From CaTTExp.Kernel Require Import Rules.

Definition sum_sizes {X : Type} (size : X -> nat) (xs : list X) : nat :=
  fold_right (fun x n => size x + n) 0 xs.

(* El's operands are variables and the generated fibration uses four
   instances of the same comma template. *)
Definition el_comma_template_limit := 128.
Definition el_lift_template_limit := 16384.
Definition el_part_limit := el_lift_template_limit * (4 * el_comma_template_limit).
Definition el_entry_limit := fib_size * (1 + el_part_limit).

(* A full value has four declaration parts. Each uses a fixed
   composition, pullback, or inverse template. *)
Definition full_value_entry_limit := 4 * (1 + 64 * 2048).

(* A star comparison consumes two displayed boundary pairs per level.
   The initial types are fixed templates over the family projections. *)
Fixpoint star_comparison_budget dimensions initial :=
  match dimensions with 0 => initial
  | S dimensions => star_comparison_budget dimensions (32 + 4*initial)
  end.

Definition star_comparison_limit boundary_length :=
  star_comparison_budget (Nat.div2 boundary_length) 1024 + 512.

(* Prefix-dependent builders inspect earlier field boundaries and projection
   targets. Count boundary slots without counting their displayed terms. *)
Fixpoint type_geometry (A : ty) : nat :=
  match A with
  | star => 1
  | maps Xs _ => 1 + length Xs
  | cell _ _ A _ _ => 1 + type_geometry A
  end.

Definition entry_geometry (e : entry) : nat :=
  match e with field A _ => type_geometry A | _ => 1 end.

Definition reads_prefix (e : entry) : bool :=
  match e with over _ | over_cell _ _ _ _ | over_cell_first _ _ => true | _ => false end.

(* A step adds the two ends of each face to the generated type. The
   remaining declaration and argument overhead is quadratic in the number
   of boundary slots. This coefficient is a proof measure. *)
Definition postcompose_seed g := 64 * S g * S g.

Fixpoint postcompose_multiplier g fuel : nat :=
  match fuel with
  | 0 => postcompose_seed g
  | S fuel => postcompose_seed g + 2*g*postcompose_multiplier g fuel
  end.

(* Charge the numbered transport before substituting any raw boundary.
   A step pays for the contexts of reflexivity, the substituted second
   type, and the contractions assembling the two comparison terms. *)
Definition comma_template_limit := 32768 + 2048*8192.

Definition transport_step_allowance m := 64*S m*S m*m + 64*m + (32*m)*(32*m) + 64.

Fixpoint transport_template_multiplier g depth :=
  match depth with
  | 0 => 4
  | S depth => comma_template_limit +
      16 * transport_step_allowance (4*g+3 + transport_template_multiplier g depth)
  end.

Definition transported_prefix_template_limit es :=
  let g := S (sum_sizes entry_geometry es) in transport_template_multiplier g g.

Definition full_transport_declaration_limit es :=
  let b := transported_prefix_template_limit es in
  32 + 16*b + (b+2)*(b+3).

Definition entry_prefix_multiplier (e : entry) (es : list entry) : nat :=
  if reads_prefix e then
    let g := S (sum_sizes entry_geometry es) in
    match e with
    | over _ => S (2 * postcompose_multiplier g (2+g))
    | over_cell_first _ _ => S (transported_prefix_template_limit es)
    | over_cell _ _ _ _ => full_transport_declaration_limit es
    | _ => 0
    end
  else 0.

(* The full transport comparison substitutes its own first part into
   the second type and also uses it in the moving term. *)
Definition entry_prefix_charge_basis (e : entry) own prefix :=
  match e with over_cell _ _ _ _ => S (prefix + own) | _ => S prefix end.

Fixpoint signature_prefix_rank (weight : entry -> nat) (es : list entry) : nat :=
  match es with
  | [] => 0
  | e :: es =>
      let prefix := signature_prefix_rank weight es in
      weight e + entry_prefix_multiplier e es * entry_prefix_charge_basis e (weight e) prefix + prefix
  end.

(* Naturality can build a pullback over the tensor of displayed sources. *)
Definition natural_family_reserve displayed := 1024 * (1 + displayed).

(* The arrow telescope builds a cylinder and compares it at its two ends.
   These coefficients count the composition layers, the endpoint whiskers,
   and the four declaration types generated from the displayed operands. *)
Definition composition_seed g := 64 * S g * S g.

Fixpoint composition_multiplier g fuel :=
  match fuel with
  | 0 => 1
  | S fuel => composition_seed g * (1 + composition_multiplier (S g) fuel)
  end.

Fixpoint endpoint_multiplier g fuel :=
  match fuel with
  | 0 => 1
  | S fuel => composition_seed g * (1 + endpoint_multiplier g fuel)
  end.

Fixpoint cylinder_composite_multiplier k levels :=
  match levels with
  | 0 => 1
  | S levels => k * (1 + cylinder_composite_multiplier k levels)
  end.

Definition cylinder_join_multiplier g :=
  cylinder_composite_multiplier (composition_multiplier (S g) (S (S g))) (S g).

Definition cylinder_endpoint_multiplier g := endpoint_multiplier g (2+g).

Fixpoint cylinder_multiplier g fuel :=
  match fuel with
  | 0 => 1
  | S fuel =>
      let t := cylinder_multiplier g fuel in
      let e := cylinder_endpoint_multiplier g in
      composition_seed g * ((1+t)*(1+e) + cylinder_join_multiplier g*(1+t+e))
  end.

Definition arrow_cylinder_multiplier g := cylinder_multiplier g (3 * S g).

Definition arrow_move_multiplier g :=
  128 * S g * S g * (1 + cylinder_endpoint_multiplier g + arrow_cylinder_multiplier g).

Definition arrow_part_multiplier g := 2 * arrow_move_multiplier g.

Definition arrow_telescope_multiplier g := 64 * (1 + arrow_part_multiplier g).

(* A generated morphism frame is charged through its displayed signature.
   The coefficient must agree on a signature and its ambient substitution. *)
Class MorphismTelescopeScale := {
  morphism_telescope_scale : sg -> nat
}.

Definition single_carrier_signature P :=
  match entries P with
  | [e] => match e with carrier => true | _ => false end
  | _ => false
  end.

Definition carrier_telescope_scale P := if single_carrier_signature P then 16 else 1.

#[global] Instance checker_telescope_scale : MorphismTelescopeScale :=
  {| morphism_telescope_scale := carrier_telescope_scale |}.

Lemma carrier_telescope_scale_tr V v up f P :
  carrier_telescope_scale (tr_sg V v up f P) = carrier_telescope_scale P.
Proof.
  destruct P as [d [|e [|e' es]]]; [reflexivity|destruct e; reflexivity|reflexivity].
Qed.

Lemma checker_telescope_scale_tr V v up f P :
  morphism_telescope_scale (tr_sg V v up f P) = morphism_telescope_scale P.
Proof. apply carrier_telescope_scale_tr. Qed.

Fixpoint type_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (A : ty) {struct A} : nat :=
  match A with
  | star => 1
  | maps Xs Z => 1 + sum_sizes (term_rank symbol_cost) Xs + (term_rank symbol_cost) Z
  | cell _ _ B t u => 1 + (type_rank symbol_cost) B + (term_rank symbol_cost) t + (term_rank symbol_cost) u
  end
with term_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (t : tm) {struct t} : nat :=
  let args := sum_sizes (term_rank symbol_cost) in
  let faces := sum_sizes (fun p : tm * tm => (term_rank symbol_cost) (fst p) + (term_rank symbol_cost) (snd p)) in
  match t with
  | var _ => 1
  | coh D A s => 3 + sum_sizes (fun B => S ((type_rank symbol_cost) B)) D + (type_rank symbol_cost) A + args s
  | op h s => 3 + symbol_cost h + args s
  | con M C p s => 2 + (motive_rank symbol_cost) M + (type_rank symbol_cost) C + (term_rank symbol_cost) p + args s
  | conb M C p => 2 + (motive_rank symbol_cost) M + (type_rank symbol_cost) C + (term_rank symbol_cost) p
  | inv _ _ A x y t s s' l r => 2 + (type_rank symbol_cost) A + args [x; y; t; s; s'; l; r]
  | gen P _ => 1 + (signature_rank symbol_cost) P
  | lft P s _ => 1 + (signature_rank symbol_cost) P + args s
  (* The displayed arity inserts the free arrow of rank 16 and one cell
     constructor per pair of faces. *)
  | arr Xs Ys A bs p q r _ => 18 + length bs + args Xs + args Ys + faces bs + args [A; p; q; r]
  | res _ A C Ws t _ => 2 + args Ws + args [A; C; t]
  end
with telescope_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (E : tel) {struct E} : nat :=
  let args := sum_sizes (term_rank symbol_cost) in
  match E with
  | ePt _ _ A u => 5 + 2 * (type_rank symbol_cost) A + (term_rank symbol_cost) u
  | eLift P s | eMor P s => morphism_telescope_scale P * (1 + (signature_rank symbol_cost) P + args s)
  | eArr Xs Ys A bs p q r =>
      arrow_telescope_multiplier (S (length Xs + length Ys + length bs)) *
        (1 + (args Xs + args Ys +
          sum_sizes (fun b : tm * tm => (term_rank symbol_cost) (fst b) + (term_rank symbol_cost) (snd b)) bs +
          args [A; p; q; r]))
  | eRes _ A C Ws t =>
      64 * (1 + (args Ws + (term_rank symbol_cost) A + (term_rank symbol_cost) C + (term_rank symbol_cost) t))
  end
with signature_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (P : sg) {struct P} : nat :=
  match P with Sg _ es => 1 + signature_prefix_rank (entry_rank symbol_cost) es end
with entry_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (e : entry) {struct e} : nat :=
  let faces := sum_sizes (fun p : tm * tm => (term_rank symbol_cost) (fst p) + (term_rank symbol_cost) (snd p)) in
  match e with
  | carrier => 2
  | el _ _ => el_entry_limit
  | proj B => 3 + (term_rank symbol_cost) B
  | over B | over_cell_first B _ => 1 + (term_rank symbol_cost) B
  | field A _ => 1 + (type_rank symbol_cost) A
  | over_value w _ => full_value_entry_limit * (1 + (value_rank symbol_cost) w)
  | over_value_first w _ => 3 + (value_rank symbol_cost) w
  | over_cell w c i _ => 1 + sum_sizes (term_rank symbol_cost) (w :: c :: i)
  | star_cell _ F G _ bs => star_comparison_limit (length bs) * (1 + 3*((value_rank symbol_cost) F + (value_rank symbol_cost) G + faces bs))
  | star_cell_first F G _ bs => 2 + length bs + (value_rank symbol_cost) F + (value_rank symbol_cost) G + faces bs
  end
with value_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (w : value) {struct w} : nat :=
  match w with
  (* A pullback's signature is a fixed template. Give both copies of the
     family data room for its total object and its projection. *)
  | pulled X t N F => 256 * (1 + (term_rank symbol_cost) X + (term_rank symbol_cost) t + (term_rank symbol_cost) N + (family_rank symbol_cost) F)
  | itself N F => 1 + (term_rank symbol_cost) N + (family_rank symbol_cost) F
  | structure Z P => 1 + (term_rank symbol_cost) Z + (signature_rank symbol_cost) P
  end
with family_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (F : family) {struct F} : nat :=
  match F with
  | Fam _ _ G => 1 + sum_sizes (term_rank symbol_cost) G
  | Val w => 1 + (value_rank symbol_cost) w
  end
with motive_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (M : contraction_motive) {struct M} : nat :=
  match M with
  | ordinary_motive E => 1 + (telescope_rank symbol_cost) E
  | family_motive P sigma sources _ F G =>
      morphism_telescope_scale P * (1 + (signature_rank symbol_cost) P + sum_sizes (term_rank symbol_cost) sigma) +
        natural_family_reserve (sum_sizes (term_rank symbol_cost) sources + (motive_value_rank symbol_cost) F + (motive_value_rank symbol_cost) G)
  end
with motive_value_rank (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale} (w : motive_value) {struct w} : nat :=
  match w with
  | motive_direct w => 1 + (value_rank symbol_cost) w
  | motive_after w f => 1 + (value_rank symbol_cost) w + (term_rank symbol_cost) f
  end.

Section SyntaxRank.
Context (symbol_cost : nat -> nat) `{scale : MorphismTelescopeScale}.

Definition context_rank := sum_sizes (fun A => S ((type_rank symbol_cost) A)).
Definition arguments_rank := sum_sizes (term_rank symbol_cost).

Definition judgment_rank (J : judgment) : nat :=
  match J with
  | j_ctx Γ => context_rank Γ
  | j_ty Γ A => context_rank Γ + (type_rank symbol_cost) A
  | j_tm Γ t _ => context_rank Γ + (term_rank symbol_cost) t
  | j_args Γ s _ => context_rank Γ + arguments_rank s + 1
  | j_sub Γ s Δ => context_rank Γ + arguments_rank s + 2 + context_rank Δ
  | j_side _ => 0
  | j_natural Γ P C D => context_rank Γ + (signature_rank symbol_cost) P + (type_rank symbol_cost) C +
      match D with
      | no_families => 1
      | displayed_families sources _ F G =>
          natural_family_reserve (arguments_rank sources + (motive_value_rank symbol_cost) F + (motive_value_rank symbol_cost) G)
      end
  end.

End SyntaxRank.

Lemma sum_sizes_app {X : Type} (size : X -> nat) xs ys :
  sum_sizes size (xs ++ ys) = sum_sizes size xs + sum_sizes size ys.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (size x + sum_sizes size (xs ++ ys) =
    size x + sum_sizes size xs + sum_sizes size ys).
  rewrite IH. lia.
Qed.

Lemma member_size_le_sum {X : Type} (size : X -> nat) x xs :
  In x xs -> size x <= sum_sizes size xs.
Proof.
  induction xs as [|y ys IH]; [contradiction|].
  change (y = x \/ In x ys -> size x <= size y + sum_sizes size ys).
  intros [<-|in_tail]; [lia|]. specialize (IH in_tail); lia.
Qed.

Definition typing_rule_decreases cost J (ps : list judgment) : Prop :=
  Forall (fun P => judgment_rank cost P < judgment_rank cost J) ps.

Definition term_typing_rule_decreases Σ cost t : Prop :=
  forall Γ A ps, rule_tm Σ Γ t = Some (ps, A) ->
    typing_rule_decreases cost (j_tm Γ t A) ps.
