From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Syntax GraySupport GrayMarks Pure CheckWith.
Import ListNotations.
Import Syntax (mark, marks, inv).
Import GrayMarks (verdict, jinv, jps, no_marks).

(* Prototype for notes/rocq-kernel-design.md. Every former is a closed head
   applied to a substitution. This file only computes: it has a fuelled
   checker, no judgment and no soundness theorem. Nothing may depend on it. *)

Inductive kind :=
| des_left_inverse (n : nat)
| all (q i : nat)                (* ∀, with q parameters, at the sort in entry i *)
| leg (q i : nat)
| lam (p q i : nat)              (* p is the length of the parameter context *)
| beta (p q i : nat)
| lam_cell (p q i : nat)
| beta_cell (p q i : nat).

Inductive Ty :=
| star
| arr (A : Ty) (t u : Tm)
with Tm :=
| var (i : nat)
| coh (D : Ctx) (A : Ty) (s : Sub)
| app (k : kind) (ix : Idx) (s : Sub)
with Ctx := empty | extend (G : Ctx) (A : Ty)
with Sub := nil_sub | snoc (s : Sub) (t : Tm)
with Idx :=
| inil
| ictx (D : Ctx) (ms : marks) (ix : Idx)
| itm (t : Tm) (ix : Idx)
| isub (s : Sub) (ix : Idx).

Fixpoint len G := match G with empty => 0 | extend G _ => S (len G) end.
Fixpoint sub_len s := match s with nil_sub => 0 | snoc s _ => S (sub_len s) end.
Fixpoint lookup G i :=
  match G with
  | empty => None
  | extend G A => if Nat.eqb i (len G) then Some A else lookup G i
  end.
Fixpoint at_level s i :=
  match s with
  | nil_sub => var i
  | snoc s t => if Nat.eqb i (sub_len s) then t else at_level s i
  end.

(* Substitution stops at an index, as it stops at the data of a coherence. *)
Fixpoint tm_sub t s :=
  match t with
  | var i => at_level s i
  | coh D A r => coh D A (compose r s)
  | app k ix r => app k ix (compose r s)
  end
with compose r s :=
  match r with
  | nil_sub => nil_sub
  | snoc r t => snoc (compose r s) (tm_sub t s)
  end.
Fixpoint ty_sub A s :=
  match A with star => star | arr B t u => arr (ty_sub B s) (tm_sub t s) (tm_sub u s) end.

Fixpoint id_sub n := match n with 0 => nil_sub | S n => snoc (id_sub n) (var n) end.
Fixpoint take n G :=
  match G with empty => empty | extend G' _ => if Nat.leb (len G) n then G else take n G' end.
Fixpoint extend_sub s n m :=       (* s followed by the variables n, ..., n + m - 1 *)
  match m with 0 => s | S m => snoc (extend_sub s n m) (var (n + m)) end.

(* P followed by the entries of E after its first q, instantiated along v : P -> E|q *)
Fixpoint instantiate P q v E :=
  match E with
  | empty => P
  | extend E' A =>
      if Nat.leb (len E) q then P
      else extend (instantiate P q v E') (ty_sub A (extend_sub v (len P) (len E' - q)))
  end.
Definition model P q v E := extend_sub v (len P) (len E - q).
Definition shift_marks p q (ms : marks) : marks :=
  map (fun '(i, m) => (p + (i - q), m)) (filter (fun '(i, _) => Nat.leb q i) ms).
Definition below q (ms : marks) : marks := filter (fun '(i, _) => Nat.ltb i q) ms.

Definition kind_eqb a b :=
  match a, b with
  | des_left_inverse n, des_left_inverse m => Nat.eqb n m
  | all q i, all r j | leg q i, leg r j => Nat.eqb q r && Nat.eqb i j
  | lam p q i, lam o r j | beta p q i, beta o r j
  | lam_cell p q i, lam_cell o r j | beta_cell p q i, beta_cell o r j =>
      Nat.eqb p o && (Nat.eqb q r && Nat.eqb i j)
  | _, _ => false
  end.
Fixpoint ty_eqb A B :=
  match A, B with
  | star, star => true
  | arr A t u, arr B t' u' => ty_eqb A B && (tm_eqb t t' && tm_eqb u u')
  | _, _ => false
  end
with tm_eqb t u :=
  match t, u with
  | var i, var j => Nat.eqb i j
  | coh D A s, coh E B r => ctx_eqb D E && (ty_eqb A B && sub_eqb s r)
  | app k ix s, app l iy r => kind_eqb k l && (idx_eqb ix iy && sub_eqb s r)
  | _, _ => false
  end
with ctx_eqb D E :=
  match D, E with
  | empty, empty => true
  | extend D A, extend E B => ctx_eqb D E && ty_eqb A B
  | _, _ => false
  end
with sub_eqb s r :=
  match s, r with
  | nil_sub, nil_sub => true
  | snoc s t, snoc r u => sub_eqb s r && tm_eqb t u
  | _, _ => false
  end
with idx_eqb ix iy :=
  match ix, iy with
  | inil, inil => true
  | ictx D ms ix, ictx E ns iy => ctx_eqb D E && (Syntax.marks_eqb ms ns && idx_eqb ix iy)
  | itm t ix, itm u iy => tm_eqb t u && idx_eqb ix iy
  | isub s ix, isub r iy => sub_eqb s r && idx_eqb ix iy
  | _, _ => false
  end.

(* A coherence's data is pure, so the ported pure checker decides it. *)
Fixpoint erase_ty A : option (Syntax.Ty Empty_set) :=
  match A with
  | star => Some Syntax.star
  | arr B t u =>
      match erase_ty B, erase_tm t, erase_tm u with
      | Some B, Some t, Some u => Some (Syntax.arr B t u)
      | _, _, _ => None
      end
  end
with erase_tm t : option (Syntax.Tm Empty_set) :=
  match t with
  | var i => Some (Syntax.var i)
  | coh D A s =>
      match erase_ctx D, erase_ty A, erase_sub s with
      | Some D, Some A, Some s => Some (Syntax.coh D A s)
      | _, _, _ => None
      end
  | app _ _ _ => None
  end
with erase_ctx D : option (Syntax.Ctx Empty_set) :=
  match D with
  | empty => Some Syntax.empty
  | extend D A =>
      match erase_ctx D, erase_ty A with
      | Some D, Some A => Some (Syntax.extend D A)
      | _, _ => None
      end
  end
with erase_sub s : option (Syntax.Sub Empty_set) :=
  match s with
  | nil_sub => Some Syntax.sub_empty
  | snoc s t =>
      match erase_sub s, erase_tm t with
      | Some s, Some t => Some (Syntax.sub_extend s t)
      | _, _ => None
      end
  end.

Definition head_ok D A :=
  match erase_ctx D, erase_ty A with
  | Some D, Some A =>
      match CheckWith.infer Pure.pure GraySupport.gray_side D
              (Syntax.coh D A (Syntax.id_sub Empty_set D)) with
      | Some _ => true | None => false
      end
  | _, _ => false
  end.
Definition coherence_marks D A judgments :=
  match erase_ctx D, erase_ty A with
  | Some D, Some A =>
      GrayMarks.coherence_verdict Pure.pure [] D A judgments (Syntax.id_sub Empty_set D)
  | _, _ => no_marks
  end.

(* Composites that result types need *)
Definition obs (x y : nat) := arr star (var x) (var y).
Definition comp_ctx := extend (extend (extend (extend (extend empty star) star) (obs 0 1)) star) (obs 1 3).
Definition subs := fold_left snoc.
Definition comp a b f c g := coh comp_ctx (obs 0 3) (subs [a; b; f; c; g] nil_sub).
Definition whisk_ctx :=
  extend (extend (extend (extend (extend (extend (extend empty star) star)
    (obs 0 1)) (obs 0 1)) (arr (obs 0 1) (var 2) (var 3))) star) (obs 1 5).
Definition whisker a b f g al c h :=
  coh whisk_ctx (arr (obs 0 5) (comp (var 0) (var 1) (var 2) (var 5) (var 6))
                               (comp (var 0) (var 1) (var 3) (var 5) (var 6)))
    (subs [a; b; f; g; al; c; h] nil_sub).

Fixpoint disk_ty n := match n with 0 => star | S m => arr (disk_ty m) (var (m + m)) (var (S (m + m))) end.
Fixpoint disk n := match n with 0 => extend empty star | S m => extend (extend (disk m) (disk_ty m)) (disk_ty (S m)) end.

(* What a former is: closed premises, an arity with required marks, a result
   type, and the cells whose invertibility makes the application inv. *)
Inductive premise :=
| has_ctx (D : Ctx) (ms : marks)
| has_ty (D : Ctx) (ms : marks) (t : Tm) (A : Ty)
| has_sub (D : Ctx) (ms : marks) (s : Sub) (E : Ctx) (ns : marks).
Record rule := {
  parameters : nat;
  premises : list premise;
  arity : Ctx;
  arity_marks : marks;
  result : Ty;
  lifts : option (list (Ctx * marks * Tm))
}.

(* Positivity for the fragment used below: unbased sorts, and operations from
   an object without sorts, or from a sort, into a sort. *)
Fixpoint uses_from q t :=
  match t with
  | var i => Nat.leb q i
  | coh _ _ s => sub_uses q s
  | app _ _ s => sub_uses q s
  end
with sub_uses q s := match s with nil_sub => false | snoc s t => sub_uses q s || uses_from q t end.
Definition sort_at q E t :=
  match t with
  | var i => Nat.leb q i && match lookup E i with Some star => true | _ => false end
  | _ => false
  end.
Fixpoint positive q E0 E :=
  match E with
  | empty => true
  | extend E' A =>
      if Nat.leb (len E) q then true
      else positive q E0 E' &&
        match A with
        | star => true
        | arr star src tgt => (sort_at q E0 src || negb (uses_from q src)) && sort_at q E0 tgt
        | _ => false
        end
  end.

Definition forall_at E ms q i s := app (all q i) (ictx E ms inil) s.
Definition leg_at E ms q i s := app (leg q i) (ictx E ms inil) s.

Definition rule_of (k : kind) (ix : Idx) : option rule :=
  match k, ix with
  | des_left_inverse n, inil =>
      Some {| parameters := len (disk (S n)); premises := []; arity := disk (S n);
              arity_marks := [(S n + S n, inv)];
              result := arr (disk_ty n) (var (S (n + n))) (var (n + n)); lifts := Some [] |}
  | all q i, ictx E ms inil =>
      if positive q E E && (sort_at q E (var i) && Nat.leb q (len E)) then
        Some {| parameters := q; premises := [has_ctx E ms]; arity := take q E;
                arity_marks := below q ms; result := star; lifts := None |}
      else None
  | leg q i, ictx E ms inil =>
      Some {| parameters := q; premises := [has_ty (take q E) (below q ms) (forall_at E ms q i (id_sub q)) star];
              arity := E; arity_marks := ms;
              result := arr star (forall_at E ms q i (id_sub q)) (var i); lifts := None |}
  | lam p q i, ictx P ns (ictx E ms (isub v (itm W (itm c inil)))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      if Nat.eqb p (len P) then
        Some {| parameters := p;
                premises := [has_ty P ns (forall_at E ms q i v) star; has_ty P ns W star;
                             has_ty D ds c (arr star W (var (p + (i - q))))];
                arity := P; arity_marks := ns;
                result := arr star W (forall_at E ms q i v); lifts := None |}
      else None
  | beta p q i, ictx P ns (ictx E ms (isub v (itm W (itm c inil)))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let L := app (lam p q i) ix (id_sub p) in
      Some {| parameters := p; premises := [has_ty P ns L (arr star W U)];
              arity := D; arity_marks := ds;
              result := arr (arr star W X)
                (comp W U L X (leg_at E ms q i (model P q v E))) c;
              lifts := Some [] |}
  | lam_cell p q i, ictx P ns (ictx E ms (isub v (itm W (itm f (itm g (itm al inil)))))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let P1 := leg_at E ms q i (model P q v E) in
      if Nat.eqb p (len P) then
        Some {| parameters := p;
                premises := [has_ty P ns f (arr star W U); has_ty P ns g (arr star W U);
                  has_ty D ds al (arr (arr star W X) (comp W U f X P1) (comp W U g X P1))];
                arity := P; arity_marks := ns;
                result := arr (arr star W U) f g; lifts := Some [(D, ds, al)] |}
      else None
  | beta_cell p q i, ictx P ns (ictx E ms (isub v (itm W (itm f (itm g (itm al inil)))))) =>
      let D := instantiate P q v E in
      let ds := ns ++ shift_marks p q ms in
      let X := var (p + (i - q)) in
      let U := forall_at E ms q i v in
      let P1 := leg_at E ms q i (model P q v E) in
      let L := app (lam_cell p q i) ix (id_sub p) in
      Some {| parameters := p; premises := [has_ty P ns L (arr (arr star W U) f g)];
              arity := D; arity_marks := ds;
              result := arr (arr (arr star W X) (comp W U f X P1) (comp W U g X P1))
                (whisker W U f g L X P1) al;
              lifts := Some [] |}
  | _, _ => None
  end.

(* The marks that an application induces on its parameters. Premises are
   checked under these marks, as (COH) reads F(Δ, μ_γ). *)
Fixpoint induced (vs : list verdict) i : marks :=
  match vs with
  | [] => []
  | v :: vs => (if jinv v then [(i, inv)] else []) ++ induced vs (S i)
  end.
Definition premise_marks p (env ms : marks) : marks :=
  env ++ filter (fun '(i, _) => Nat.leb p i) ms.

Fixpoint judge fuel (ms : marks) (t : Tm) : verdict :=
  match fuel with
  | 0 => no_marks
  | S fuel =>
      let args := fix args s := match s with nil_sub => [] | snoc s t => args s ++ [judge fuel ms t] end in
      match t with
      | var i => {| jinv := GrayMarks.has_mark GrayMarks.is_inv ms i; jps := false |}
      | coh D A s => coherence_marks D A (args s)
      | app k ix s =>
          match rule_of k ix with
          | Some r =>
              match lifts r with
              | Some cells =>
                  let env := induced (firstn (parameters r) (args s)) 0 in
                  {| jinv := forallb (fun '(_, ds, c) =>
                       jinv (judge fuel (premise_marks (parameters r) env ds) c)) cells; jps := false |}
              | None => no_marks
              end
          | None => no_marks
          end
      end
  end.

Section Check.
Context (fuel : nat) (infer : marks -> Ctx -> Tm -> option Ty).
Definition check_tm ms G t A := match infer ms G t with Some B => ty_eqb B A | None => false end.
Definition check_ty ms G A :=
  match A with star => true | arr B t u => check_tm ms G t B && check_tm ms G u B end.
Fixpoint check_ctx ms G := match G with empty => true | extend G A => check_ctx ms G && check_ty ms G A end.
Fixpoint check_args ms G s D :=
  match s, D with
  | nil_sub, empty => true
  | snoc s t, extend D A => check_args ms G s D && check_tm ms G t (ty_sub A s)
  | _, _ => false
  end.
Definition check_marks ms s (ns : marks) :=
  forallb (fun '(i, m) => match m with inv => jinv (judge fuel ms (at_level s i)) | _ => false end) ns.
Definition check_sub ms G s D ns := check_args ms G s D && check_marks ms s ns.
Definition check_premise p env h :=
  match h with
  | has_ctx D ds => check_ctx (premise_marks p env ds) D
  | has_ty D ds t A => check_tm (premise_marks p env ds) D t A
  | has_sub D ds s E ns => check_sub (premise_marks p env ds) D s E ns
  end.
Fixpoint judges ms s := match s with nil_sub => [] | snoc s t => judges ms s ++ [judge fuel ms t] end.
End Check.

Fixpoint infer fuel ms G t : option Ty :=
  match fuel with
  | 0 => None
  | S fuel =>
      let rec := infer fuel in
      match t with
      | var i => lookup G i
      | coh D A s => if head_ok D A && check_args rec ms G s D then Some (ty_sub A s) else None
      | app k ix s =>
          match rule_of k ix with
          | Some r =>
              let env := induced (firstn (parameters r) (judges fuel ms s)) 0 in
              if check_sub fuel rec ms G s (arity r) (arity_marks r) &&
                 forallb (check_premise fuel rec (parameters r) env) (premises r)
              then Some (ty_sub (result r) s) else None
          | None => None
          end
      end
  end.
Definition checks ms G t A := check_ctx (infer 60) ms G && check_tm (infer 60) ms G t A.
