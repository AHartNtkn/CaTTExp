From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith GrayMarks DesArity DesHeads Kernel.Rules Kernel.Brep.
Import ListNotations.

(* (G-abs), abstraction over the points of a groupoid (spec 06 §6.10, ledger
   E28), as closed heads in the style of Kernel/Brep.v and Kernel/Full.v.

   The rule is LIFT for the restriction along the fibre inclusion
   ι_g : Y_g → Y over a generic point g : ⊤ → G, where G is grpd_1,
   q : Y → G, and G, Y, Z do not mention g. It is stated here for maps
   Y → Z, that is, for sections of the projection Y × Z → Y:
     R : 𝒦(Y, Z) → 𝒦_{Γ, g}(Y_g, Z),   f ↦ ι_g ; f.
   Sections of an arbitrary r : P → Y follow by applying this at Z := P and
   at Z := Y (a section is a map f with an inv cell f ; r ⇒ 1, and the
   restriction commutes with ; r), so the map form is the primitive here; see
   notes/g-abs-rocq.md.

   The index, over parameters P with marks ns, is
     d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z rest))))
   with items G (0), Y (1), q : Y → G (2), Z (3), then rest. P_g below is
   P ▸ (g : ⊤ → G), with g the variable len P, and F := Y_g, I := ι_g there.
     abs u : Y → Z over P               rest = u, for u : F → Z over P_g
     β_u : I ; abs u ⇒ u, inv, over P_g rest = u
     lift ᾱ : f ⇒ f′ over P             rest = bnds, α, for α : I ◃ f ⇒ I ◃ f′ over P_g
     E_α : I ◃ ᾱ ⇒ α, inv, over P_g     rest = bnds, α
   bnds = s₁, t₁, …, s_k, t_k is the boundary of f and f′ (f = s_k, f′ = t_k)
   between maps Y → Z, so k = 1 is LIFT₁ (two maps with a common
   restriction are joined) and k ≥ 2 is LIFT_k. The lift has no premise other
   than α, and it is a lift of α, so it is inv when α is (LIFT-inv). η is not
   a primitive: η_f : abs(I ; f) ⇒ f is the lift of β_{I ; f} (eta_of
   below).

   ⊤ and the fibre are parameters: [top] is a closed term (⊤ = lim_ε,
   BrepPhi.top_tm on main), and [fibre G Y q g], [leg G Y q g] give the
   pullback of q along g and its leg to Y. The kernel has no pullback head
   at a parameter-dependent cospan yet; the obligations need only that the
   three commute with unfolding and are bounded (GAbsNatural.v,
   GAbsFuel.v). The heads are sound only when [top] is terminal and
   (fibre, leg) is the pullback of q along g, which no obligation here checks.
   The premise G grpd_1 is a required mark on item 0. *)

Inductive gabs_kind := a_abs | a_beta | a_lift | a_lift_cmp.

Definition gabs_number k := match k with a_abs => 0 | a_beta => 1 | a_lift => 2 | a_lift_cmp => 3 end.
Definition gabs_eqb a b := Nat.eqb (gabs_number a) (gabs_number b).
Lemma gabs_eqb_sound a b : gabs_eqb a b = true -> a = b.
Proof. unfold gabs_eqb. intros e. apply Nat.eqb_eq in e. now destruct a, b. Qed.
Lemma gabs_eqb_refl a : gabs_eqb a a = true.
Proof. apply Nat.eqb_refl. Qed.

Section Left.
Context {K : Type}.

(* Left whiskering h ◃ x of an n-cell x between maps a → b by h : c → a, as
   a coherence over the pasting context c, a, h : c → a, b, s₁, t₁, …, x. In
   ldisk n the objects are c = 0, a = 1, b = 3, the level-j boundary is
   2j + 2, 2j + 3, and the top cell is 2n + 2. *)
Definition lsrc m := match m with 0 => 1 | _ => m + m + 2 end.
Fixpoint ldisk_ty n : Ty K :=
  match n with
  | 0 => star
  | S m => arr (ldisk_ty m) (var (lsrc m)) (var (m + m + 3))
  end.
Fixpoint ldisk n : Ctx K :=
  match n with
  | 0 => extend (extend (extend empty star) star) (arr star (var 0) (var 1))
  | S m => extend (extend (ldisk m) (ldisk_ty m)) (ldisk_ty (S m))
  end.
Definition llift m (y : Tm K) : Sub K := subs (map var (seq 0 (m + m + 2)) ++ [y]).
Fixpoint lwty n : Ty K :=
  match n with
  | 0 | 1 => arr star (var 0) (var 3)
  | S m => arr (subst_ty (lwty m) (llift m (var (m + m + 2))))
               (coh (ldisk m) (lwty m) (llift m (var (m + m + 2))))
               (coh (ldisk m) (lwty m) (llift m (var (m + m + 3))))
  end.
Definition lwhisk_sub L (X h W U : Tm K) bnds y : Sub K :=
  sub_app (sub_app (subs [X; W; h; U]) (sub_firstn (L + L - 2) bnds)) (subs [y]).
(* h ◃ y for an L-cell y with boundary bnds, between maps W → U, h : X → W *)
Definition lwhisk L X h W U bnds y : Tm K := coh (ldisk L) (lwty L) (lwhisk_sub L X h W U bnds y).
Definition lwhisk_ty L X h W U bnds y : Ty K := subst_ty (lwty L) (lwhisk_sub L X h W U bnds y).
End Left.

Section GAbs.
Context {K : Type} (gabs : gabs_kind -> K) (top : Tm K)
  (fibre leg : Tm K -> Tm K -> Tm K -> Tm K -> Tm K).

Definition gabs_ix (P : Ctx K) ns G Y q Z rest : Data K := d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z rest)))).
Definition at_head k (ix : Data K) p : Tm K := former (gabs k) ix (id_sub_n K p).
Definition point_ctx (P : Ctx K) G := extend P (arr star top G).

Definition base_premises (P : Ctx K) ns G Y q : list (premise K) :=
  let p := len P in
  [has_ctx P ns; has_item P ns 0 star [grpd 1] false; has_item P ns 1 star [] false;
   has_item P ns 2 (arr star Y G) [] false; has_item P ns 3 star [] false;
   has_tm (point_ctx P G) ns (fibre G Y q (var p)) star [];
   has_tm (point_ctx P G) ns (leg G Y q (var p)) (arr star (fibre G Y q (var p)) Y) []].

Definition gabs_rule (k : gabs_kind) (ix : Data K) : option (rule K) :=
  match ix with
  | d_ctx P ns (d_tm G (d_tm Y (d_tm q (d_tm Z rest)))) =>
      let p := len P in
      let Pg := point_ctx P G in
      let F := fibre G Y q (var p) in
      let I := leg G Y q (var p) in
      match k, rest with
      | a_abs, d_tm u d_nil =>
          Some (plain_rule p P ns (arr star Y Z)
                  (base_premises P ns G Y q ++ [has_item Pg ns 4 (arr star F Z) [] false])
                  no_verdict false)
      | a_beta, d_tm u d_nil =>
          let A := at_head a_abs ix p in
          Some (plain_rule (S p) Pg ns (arr (arr star F Z) (comp F Y I Z A) u)
                  [has_ctx Pg ns; has_tm P ns A (arr star Y Z) []; has_tm Pg ns I (arr star F Y) []]
                  inv_verdict false)
      | a_lift, d_sub bnds (d_tm al d_nil) =>
          let n := Nat.div2 (sub_len K bnds) in
          let sn := sub_lookup K bnds (n + n - 2) in
          let tn := sub_lookup K bnds (n + n - 1) in
          if Nat.eqb (sub_len K bnds) (n + n) && Nat.ltb 0 n then
            Some (plain_rule p P ns (cell_ty Y Z bnds n)
                    (base_premises P ns G Y q ++ cell_premises P ns Y Z bnds n ++
                     [has_item Pg ns 4 (arr (lwhisk_ty n F I Y Z bnds sn) (lwhisk n F I Y Z bnds sn)
                                            (lwhisk n F I Y Z bnds tn)) [] true])
                    no_verdict true)
          else None
      | a_lift_cmp, d_sub bnds (d_tm al d_nil) =>
          let n := Nat.div2 (sub_len K bnds) in
          let sn := sub_lookup K bnds (n + n - 2) in
          let tn := sub_lookup K bnds (n + n - 1) in
          let Lt := at_head a_lift ix p in
          if Nat.eqb (sub_len K bnds) (n + n) && Nat.ltb 0 n then
            Some (plain_rule (S p) Pg ns
                    (arr (arr (lwhisk_ty n F I Y Z bnds sn) (lwhisk n F I Y Z bnds sn) (lwhisk n F I Y Z bnds tn))
                         (lwhisk (S n) F I Y Z bnds Lt) al)
                    [has_ctx Pg ns; has_tm P ns Lt (cell_ty Y Z bnds n) []; has_tm Pg ns I (arr star F Y) []]
                    inv_verdict false)
          else None
      | _, _ => None
      end
  | _ => None
  end.

(* η is derived: for f : Y → Z over P, η_f : abs(I ; f) ⇒ f is the lift of
   β_{I ; f} : I ; abs(I ; f) ⇒ I ; f (a 1-cell between maps F → Z, which
   is I ◃ of the two maps), and its triangle is that lift's E. Both are inv
   because β is. *)
Definition abs_of (P : Ctx K) ns G Y q Z u : Tm K := at_head a_abs (gabs_ix P ns G Y q Z (d_tm u d_nil)) (len P).
Definition beta_of (P : Ctx K) ns G Y q Z u : Tm K := at_head a_beta (gabs_ix P ns G Y q Z (d_tm u d_nil)) (S (len P)).
Definition eta_ix (P : Ctx K) ns G Y q Z f : Data K :=
  let p := len P in
  let u := comp (fibre G Y q (var p)) Y (leg G Y q (var p)) Z f in
  gabs_ix P ns G Y q Z (d_sub (subs [abs_of P ns G Y q Z u; f]) (d_tm (beta_of P ns G Y q Z u) d_nil)).
Definition eta_of (P : Ctx K) ns G Y q Z f : Tm K := at_head a_lift (eta_ix P ns G Y q Z f) (len P).
Definition eta_triangle_of (P : Ctx K) ns G Y q Z f : Tm K := at_head a_lift_cmp (eta_ix P ns G Y q Z f) (S (len P)).

End GAbs.
