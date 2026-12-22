From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import TypingWith GrayMarks DesArity DesHeads Kernel.Rules Kernel.Brep Kernel.Full.
Import ListNotations.

(* SUB, the wide sub-object on invertible cells (spec 06 §6.9), with the
   repair of ledger S83, as closed heads in the style of Kernel/Full.v.

   The profile π = (ms₁, …, msₙ; τ) is in the name: [s_levels] = ms₁, …, msₙ
   (so n is stored, never matched) and [s_tail] = τ. The sub-object is
   named by the index
     d_ctx Q qs (d_tm T (d_tm L d_nil))
   with T ⊤ and L : ⋆ over Q. The other formers have the index
     d_ctx P ns (d_ctx Q qs (d_sub v (d_tm T (d_tm L rest))))
   with v : P → Q; below, L stands for L[v]. Items: T is 0, L is 1, then
   those of [rest].
     Sub(L; π) : ⋆, ι : Sub → L                         rest = d_nil
     ⟨h⟩ : W → Sub, ε_h : ι ∘ ⟨h⟩ ⇒ h (inv)              rest = W, h
     (SUB-cons) ē : u ⇒ u′ (inv), C_e : ē ▹ ι ⇒ e (inv)  rest = W, bnds, e
   ⟨h⟩ has the premises of (SUB-uni), one per level and one for the tail,
   each over its own generic cell:
     level j (1 ≤ j ≤ n): over P ▸ a generic level-j cell α of 𝒦(T, W),
       α ▹ h has the marks msⱼ;
     tail, when τ is not empty: over P ▸ X : ⋆ ▸ a generic level-(n+1)
       cell α of 𝒦(X, W), α ▹ h has the marks τ.
   (SUB-cons) is at every level k ≥ 1 (k = 1: f, g : W → Sub), with the one
   premise that e : u ▹ ι ⇒ u′ ▹ ι is inv. It is stated as its own rule (spec
   §6.9, groupoid-core §2.2). There is no primitive η, ε⁻, η⁻ or inverse law:
   η_f is (SUB-cons) at e = ε_{f;ι} (below), inverses come from (DES).
   [is_top] must accept only closed terms: the rules use the index's T
   over P unsubstituted, while the hooks compare with T[s₀].
   (SUB-lift) for a β that is not inv, with (SUB-uni)'s premises at
   W ⊗ D^{k+1}, is not encoded here. (SUB-mark) and (SUB-tail) are
   Kernel/SubMark.v. *)

Inductive sub_kind := s_form | s_iota | s_intro | s_eps | s_cons | s_cons_cmp.
Record sub_name := mk_sub { s_kind : sub_kind; s_levels : list (list mark); s_tail : list mark }.

Definition sub_kind_number k :=
  match k with s_form => 0 | s_iota => 1 | s_intro => 2 | s_eps => 3 | s_cons => 4 | s_cons_cmp => 5 end.
Fixpoint levels_eqb (xs ys : list (list mark)) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => mark_list_eqb x y && levels_eqb xs' ys'
  | _, _ => false
  end.
Definition sub_eqb a b :=
  Nat.eqb (sub_kind_number (s_kind a)) (sub_kind_number (s_kind b)) &&
  levels_eqb (s_levels a) (s_levels b) && mark_list_eqb (s_tail a) (s_tail b).

Lemma levels_eqb_sound xs ys : levels_eqb xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; cbn [levels_eqb]; try discriminate; [reflexivity|].
  intros e. apply andb_true_iff in e as [e rest]. now rewrite (mark_list_eqb_sound x y e), (IH ys rest).
Qed.
Lemma levels_eqb_refl xs : levels_eqb xs xs = true.
Proof. induction xs as [|x xs IH]; [reflexivity|]. cbn [levels_eqb]. now rewrite mark_list_eqb_refl, IH. Qed.
Lemma sub_eqb_sound a b : sub_eqb a b = true -> a = b.
Proof.
  destruct a as [k ls t], b as [k' ls' t']. unfold sub_eqb. cbn [s_kind s_levels s_tail].
  intros e. apply andb_true_iff in e as [e same]. apply andb_true_iff in e as [e lv].
  apply mark_list_eqb_sound in same. apply levels_eqb_sound in lv. subst.
  apply Nat.eqb_eq in e. now destruct k, k'; try discriminate.
Qed.
Lemma sub_eqb_refl a : sub_eqb a a = true.
Proof. unfold sub_eqb. now rewrite Nat.eqb_refl, levels_eqb_refl, mark_list_eqb_refl. Qed.

Section Sub.
Context {K : Type} (sub : sub_name -> K) (is_top : Tm K -> bool).

Definition sub_ix (Q : Ctx K) qs T L : Data K := d_ctx Q qs (d_tm T (d_tm L d_nil)).
Definition sub_over (P : Ctx K) ns Q qs (v : Sub K) T L rest : Data K :=
  d_ctx P ns (d_ctx Q qs (d_sub v (d_tm T (d_tm L rest)))).
Definition sub_head k ls tl (ix : Data K) (v : Sub K) : Tm K := former (sub (mk_sub k ls tl)) ix v.

(* A generic level-j cell of 𝒦(D, W) after P: the boundary s₁, t₁, …, s_j, t_j
   at levels p, …, p + 2j − 1, then the cell at p + 2j *)
Definition gen_bnds p i : Sub K := subs (map var (seq p (i + i))).
Fixpoint disk_bd (P : Ctx K) (D W : Tm K) p i : Ctx K :=
  match i with
  | 0 => P
  | S i' => extend (extend (disk_bd P D W p i') (cell_ty D W (gen_bnds p i') i')) (cell_ty D W (gen_bnds p i') i')
  end.
Definition disk_over (P : Ctx K) (D W : Tm K) j : Ctx K :=
  extend (disk_bd P D W (len P) j) (cell_ty D W (gen_bnds (len P) j) j).

(* The premise of (SUB-uni) at level j, and at the tail *)
Definition level_premise (P : Ctx K) ns T W X h j (ms : list mark) : premise K :=
  let p := len P in
  has_tm (disk_over P T W j) ns (whisk (S j) T W (gen_bnds p j) (var (p + (j + j))) X h)
         (whisk_ty (S j) T W (gen_bnds p j) (var (p + (j + j))) X h) ms.
Fixpoint level_premises (P : Ctx K) ns T W X h j (ls : list (list mark)) : list (premise K) :=
  match ls with
  | [] => []
  | ms :: ls' => level_premise P ns T W X h j ms :: level_premises P ns T W X h (S j) ls'
  end.
Definition tail_premises (P : Ctx K) ns W X h n (tl : list mark) : list (premise K) :=
  match tl with
  | [] => []
  | _ => let p := len P in
         let P' := extend P star in
         [has_tm (disk_over P' (var p) W n) ns
            (whisk (S n) (var p) W (gen_bnds (S p) n) (var (S p + (n + n))) X h)
            (whisk_ty (S n) (var p) W (gen_bnds (S p) n) (var (S p + (n + n))) X h) tl]
  end.

(* Each entry of a profile is ∅ or inv (spec §6.9) *)
Definition entry_ok (ms : list mark) := match ms with [] | [inv] => true | _ => false end.
Definition profile_ok (nm : sub_name) := forallb entry_ok (s_levels nm) && entry_ok (s_tail nm).

Definition sub_rule (nm : sub_name) (ix : Data K) : option (rule K) :=
  let ls := s_levels nm in
  let tl := s_tail nm in
  if negb (profile_ok nm) then None else
  match ix with
  | d_ctx Q qs (d_tm T (d_tm L d_nil)) =>
      let q := len Q in
      if is_top T then
        match s_kind nm with
        | s_form =>
            Some (plain_rule q Q qs star
                    [has_ctx Q qs; has_item Q qs 0 star [] false; has_item Q qs 1 star [] false] no_verdict false)
        | s_iota =>
            Some (plain_rule q Q qs (arr star (sub_head s_form ls tl ix (id_sub_n K q)) L)
                    [has_ctx Q qs; has_tm Q qs (sub_head s_form ls tl ix (id_sub_n K q)) star []] no_verdict false)
        | _ => None
        end
      else None
  | d_ctx P ns (d_ctx Q qs (d_sub v (d_tm T (d_tm L rest)))) =>
      let p := len P in
      let base := sub_ix Q qs T L in
      let U := sub_head s_form ls tl base v in
      let I := sub_head s_iota ls tl base v in
      let X := subst_tm K L v in
      if is_top T && Nat.eqb (sub_len K v) (len Q) then
        match s_kind nm, rest with
        | s_intro, d_tm W (d_tm h d_nil) =>
            Some (plain_rule p P ns (arr star W U)
                    ([has_ctx P ns; has_tm P ns U star []; has_item P ns 2 star [] false;
                      has_item P ns 3 (arr star W X) [] false] ++
                     level_premises P ns T W X h 1 ls ++ tail_premises P ns W X h (S (length ls)) tl)
                    no_verdict false)
        | s_eps, d_tm W (d_tm h d_nil) =>
            let N := sub_head s_intro ls tl ix (id_sub_n K p) in
            Some (plain_rule p P ns (arr (arr star W X) (comp W U N X I) h)
                    [has_ctx P ns; has_tm P ns N (arr star W U) []] inv_verdict false)
        | s_cons, d_tm W (d_sub bnds (d_tm e d_nil)) =>
            let k := Nat.div2 (sub_len K bnds) in
            let sk := sub_lookup K bnds (k + k - 2) in
            let tk := sub_lookup K bnds (k + k - 1) in
            if Nat.eqb (sub_len K bnds) (k + k) && Nat.ltb 0 k then
              Some (plain_rule p P ns (cell_ty W U bnds k)
                      ([has_ctx P ns; has_tm P ns U star []; has_item P ns 2 star [] false] ++
                       cell_premises P ns W U bnds k ++
                       [has_item P ns 3 (arr (whisk_ty k W U bnds sk X I) (whisk k W U bnds sk X I)
                                             (whisk k W U bnds tk X I)) [inv] false])
                      inv_verdict false)
            else None
        | s_cons_cmp, d_tm W (d_sub bnds (d_tm e d_nil)) =>
            let k := Nat.div2 (sub_len K bnds) in
            let sk := sub_lookup K bnds (k + k - 2) in
            let tk := sub_lookup K bnds (k + k - 1) in
            let C := sub_head s_cons ls tl ix (id_sub_n K p) in
            if Nat.eqb (sub_len K bnds) (k + k) && Nat.ltb 0 k then
              Some (plain_rule p P ns
                      (arr (arr (whisk_ty k W U bnds sk X I) (whisk k W U bnds sk X I) (whisk k W U bnds tk X I))
                           (whisk (S k) W U bnds C X I) e)
                      [has_ctx P ns; has_tm P ns C (cell_ty W U bnds k) []] inv_verdict false)
            else None
        | _, _ => None
        end
      else None
  | _ => None
  end.

(* η is derived (S83): for f : W → Sub, η_f : ⟨f ; ι⟩ ⇒ f is (SUB-cons) at
   e = ε_{f;ι}, which is inv, so no component premise is needed at any
   profile. Its triangle is the comparison. *)
Definition sub_intro_of ls tl (P : Ctx K) ns Q qs v T L W h : Tm K :=
  sub_head s_intro ls tl (sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil))) (id_sub_n K (len P)).
Definition sub_eps_of ls tl (P : Ctx K) ns Q qs v T L W h : Tm K :=
  sub_head s_eps ls tl (sub_over P ns Q qs v T L (d_tm W (d_tm h d_nil))) (id_sub_n K (len P)).
Definition sub_eta_ix ls tl (P : Ctx K) ns Q qs v T L W f : Data K :=
  let base := sub_ix Q qs T L in
  let h := comp W (sub_head s_form ls tl base v) f (subst_tm K L v) (sub_head s_iota ls tl base v) in
  sub_over P ns Q qs v T L
    (d_tm W (d_sub (subs [sub_intro_of ls tl P ns Q qs v T L W h; f]) (d_tm (sub_eps_of ls tl P ns Q qs v T L W h) d_nil))).
Definition sub_eta_of ls tl (P : Ctx K) ns Q qs v T L W f : Tm K :=
  sub_head s_cons ls tl (sub_eta_ix ls tl P ns Q qs v T L W f) (id_sub_n K (len P)).
Definition sub_eta_triangle_of ls tl (P : Ctx K) ns Q qs v T L W f : Tm K :=
  sub_head s_cons_cmp ls tl (sub_eta_ix ls tl P ns Q qs v T L W f) (id_sub_n K (len P)).

End Sub.
