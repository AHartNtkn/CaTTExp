From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia PArith.BinPos.
From CaTTExp Require Import TypingWith GrayMarks DesArity DesHeads Kernel.Rules Kernel.Brep.
Import ListNotations.

(* FULL, the full sub-object on points (spec 06 §6.8, with the repair of
   ledger S83), as closed heads in the style of Kernel/Brep.v.

   The sub-object is named by the index
     d_ctx Q qs (d_tm T (d_tm L (d_ty A (d_tm c d_nil))))
   over its parameters Q with marks qs: T is ⊤ (a term that [is_top]
   accepts), L : ⋆ over Q, and the property c : A over Q ▸ (x : T → L). The
   marks that c(x) is asked to have are in the name. The formers other than
   Full and ι have the index
     d_ctx P ns (d_ctx Q qs (d_sub v (d_tm T (d_tm L (d_ty A (d_tm c rest))))))
   over parameters P, with v : P → Q; below, L stands for L[v]. Items of an
   index count its terms: T is item 0, L item 1, c item 2, and the items of
   [rest] (W, h or W, α) follow.
     Full(L; x. c ms) : ⋆                              rest = d_nil
     ι : Full → L                                       rest = d_nil
     ⟨h⟩ : W → Full, premise c(w ; h) ms over w : T → W rest = W, h
     ε_h : ι ∘ ⟨h⟩ ⇒ h, inv                             rest = W, h
     lift ᾱ : u ⇒ u′ for α : u ▹ ι ⇒ u′ ▹ ι            rest = W, bnds, α
     E_α : ᾱ ▹ ι ⇒ α, inv                               rest = W, bnds, α
   The lift is (FULL-lift) at every level: bnds = s₁, t₁, …, s_k, t_k are
   the boundary of u and u′ (u = s_k, u′ = t_k), so k = 1 lifts a cell
   between maps W → Full. It has no premise, and it is a lift of α, so it is
   inv when α is (LIFT-inv). There is no primitive η, ε⁻ or η⁻: η is the
   lift of ε_{ι∘f} (eta_of below), and the inverses come from (DES).
   FULL-mark, the clause of the mark judgment, is Kernel/FullMark.v.
   [is_top] must accept only closed terms: the rules use the index's T
   over P unsubstituted, while the hooks compare with T[s₀]. *)

Inductive full_kind := f_form | f_iota | f_intro | f_eps | f_lift | f_lift_cmp.
Record full_name := mk_full { f_kind : full_kind; f_marks : list mark }.

Definition full_kind_number k :=
  match k with f_form => 0 | f_iota => 1 | f_intro => 2 | f_eps => 3 | f_lift => 4 | f_lift_cmp => 5 end.
Fixpoint mark_list_eqb (xs ys : list mark) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => mark_eqb x y && mark_list_eqb xs' ys'
  | _, _ => false
  end.
Definition full_eqb a b :=
  Nat.eqb (full_kind_number (f_kind a)) (full_kind_number (f_kind b)) && mark_list_eqb (f_marks a) (f_marks b).

Lemma mark_eqb_true a b : mark_eqb a b = true -> a = b.
Proof. destruct a, b; cbn [mark_eqb]; try discriminate; try reflexivity; intros e; first [apply Nat.eqb_eq in e | apply Pos.eqb_eq in e]; now subst. Qed.
Lemma mark_eqb_same a : mark_eqb a a = true.
Proof. destruct a; cbn [mark_eqb]; [reflexivity|reflexivity|apply Nat.eqb_refl|apply Pos.eqb_refl]. Qed.
Lemma mark_list_eqb_sound xs ys : mark_list_eqb xs ys = true -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys]; cbn [mark_list_eqb]; try discriminate; [reflexivity|].
  intros e. apply andb_true_iff in e as [e rest]. now rewrite (mark_eqb_true x y e), (IH ys rest).
Qed.
Lemma mark_list_eqb_refl xs : mark_list_eqb xs xs = true.
Proof. induction xs as [|x xs IH]; [reflexivity|]. cbn [mark_list_eqb]. now rewrite mark_eqb_same, IH. Qed.
Lemma full_eqb_sound a b : full_eqb a b = true -> a = b.
Proof.
  destruct a as [k ms], b as [l ns]. unfold full_eqb. cbn [f_kind f_marks].
  intros e. apply andb_true_iff in e as [e same]. apply mark_list_eqb_sound in same. subst ns.
  apply Nat.eqb_eq in e. now destruct k, l; try discriminate.
Qed.
Lemma full_eqb_refl a : full_eqb a a = true.
Proof. unfold full_eqb. now rewrite Nat.eqb_refl, mark_list_eqb_refl. Qed.

Section Full.
Context {K : Type} (full : full_name -> K) (is_top : Tm K -> bool).

(* Full(L; x. c ms) and ι have the index of the sub-object alone, over its
   own parameters Q, and are applied to an instance of Q. The other formers
   name the sub-object by that index and an instance v : P → Q, as Brep.v
   names ∀_E, so the sub-object they mention is the same term wherever it
   is written. *)
Definition full_ix (Q : Ctx K) qs T L A c : Data K := d_ctx Q qs (d_tm T (d_tm L (d_ty A (d_tm c d_nil)))).
Definition over_ix (P : Ctx K) ns Q qs (v : Sub K) T L A c rest : Data K :=
  d_ctx P ns (d_ctx Q qs (d_sub v (d_tm T (d_tm L (d_ty A (d_tm c rest)))))).
Definition full_at ms (ix : Data K) (v : Sub K) : Tm K := former (full (mk_full f_form ms)) ix v.
Definition iota_at ms (ix : Data K) (v : Sub K) : Tm K := former (full (mk_full f_iota ms)) ix v.
Definition at_head k ms (ix : Data K) p : Tm K := former (full (mk_full k ms)) ix (id_sub_n K p).
(* The point w ; h for the bound w : T → W at level p *)
Definition point_of p (T W L h : Tm K) : Tm K := comp T W (var p) L h.

Definition full_rule (n : full_name) (ix : Data K) : option (rule K) :=
  let ms := f_marks n in
  match ix with
  | d_ctx Q qs (d_tm T (d_tm L (d_ty A (d_tm c d_nil)))) =>
      let q := len Q in
      if is_top T then
        match f_kind n with
        | f_form =>
            Some (plain_rule q Q qs star
                    [has_ctx Q qs; has_item Q qs 0 star [] false; has_item Q qs 1 star [] false;
                     has_ty (extend Q (arr star T L)) qs A; has_item (extend Q (arr star T L)) qs 2 A [] false]
                    no_verdict false)
        | f_iota =>
            Some (plain_rule q Q qs (arr star (full_at ms ix (id_sub_n K q)) L)
                    [has_ctx Q qs; has_tm Q qs (full_at ms ix (id_sub_n K q)) star []] no_verdict false)
        | _ => None
        end
      else None
  | d_ctx P ns (d_ctx Q qs (d_sub v (d_tm T (d_tm L (d_ty A (d_tm c rest)))))) =>
      let p := len P in
      let base := full_ix Q qs T L A c in
      let U := full_at ms base v in
      let I := iota_at ms base v in
      let X := subst_tm K L v in
      if is_top T && Nat.eqb (sub_len K v) (len Q) then
        match f_kind n, rest with
        | f_intro, d_tm W (d_tm h d_nil) =>
            let s := sub_extend v (point_of p T W X h) in
            Some (plain_rule p P ns (arr star W U)
                    [has_ctx P ns; has_tm P ns U star []; has_item P ns 3 star [] false;
                     has_item P ns 4 (arr star W X) [] false;
                     has_tm (extend P (arr star T W)) ns (subst_tm K c s) (subst_ty A s) ms]
                    no_verdict false)
        | f_eps, d_tm W (d_tm h d_nil) =>
            let N := at_head f_intro ms ix p in
            Some (plain_rule p P ns (arr (arr star W X) (comp W U N X I) h)
                    [has_ctx P ns; has_tm P ns N (arr star W U) []] inv_verdict false)
        | f_lift, d_tm W (d_sub bnds (d_tm al d_nil)) =>
            let k := Nat.div2 (sub_len K bnds) in
            let sk := sub_lookup K bnds (k + k - 2) in
            let tk := sub_lookup K bnds (k + k - 1) in
            if Nat.eqb (sub_len K bnds) (k + k) && Nat.ltb 0 k then
              Some (plain_rule p P ns (cell_ty W U bnds k)
                      ([has_ctx P ns; has_tm P ns U star []; has_item P ns 3 star [] false] ++
                       cell_premises P ns W U bnds k ++
                       [has_item P ns 4 (arr (whisk_ty k W U bnds sk X I) (whisk k W U bnds sk X I)
                                             (whisk k W U bnds tk X I)) [] true])
                      no_verdict true)
            else None
        | f_lift_cmp, d_tm W (d_sub bnds (d_tm al d_nil)) =>
            let k := Nat.div2 (sub_len K bnds) in
            let sk := sub_lookup K bnds (k + k - 2) in
            let tk := sub_lookup K bnds (k + k - 1) in
            let Lt := at_head f_lift ms ix p in
            if Nat.eqb (sub_len K bnds) (k + k) && Nat.ltb 0 k then
              Some (plain_rule p P ns
                      (arr (arr (whisk_ty k W U bnds sk X I) (whisk k W U bnds sk X I) (whisk k W U bnds tk X I))
                           (whisk (S k) W U bnds Lt X I) al)
                      [has_ctx P ns; has_tm P ns Lt (cell_ty W U bnds k) []] inv_verdict false)
            else None
        | _, _ => None
        end
      else None
  | _ => None
  end.

(* η is derived (S83): for f : W → Full, η_f : ⟨f ; ι⟩ ⇒ f is the lift of
   ε_{f;ι} : ⟨f ; ι⟩ ; ι ⇒ f ; ι, and its triangle is that lift's E. Both
   are inv because ε is. *)
Definition intro_of ms (P : Ctx K) ns Q qs v T L A c W h : Tm K :=
  at_head f_intro ms (over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil))) (len P).
Definition eps_of ms (P : Ctx K) ns Q qs v T L A c W h : Tm K :=
  at_head f_eps ms (over_ix P ns Q qs v T L A c (d_tm W (d_tm h d_nil))) (len P).
Definition eta_ix ms (P : Ctx K) ns Q qs v T L A c W f : Data K :=
  let base := full_ix Q qs T L A c in
  let h := comp W (full_at ms base v) f (subst_tm K L v) (iota_at ms base v) in
  over_ix P ns Q qs v T L A c
    (d_tm W (d_sub (subs [intro_of ms P ns Q qs v T L A c W h; f]) (d_tm (eps_of ms P ns Q qs v T L A c W h) d_nil))).
Definition eta_of ms (P : Ctx K) ns Q qs v T L A c W f : Tm K :=
  at_head f_lift ms (eta_ix ms P ns Q qs v T L A c W f) (len P).
Definition eta_triangle_of ms (P : Ctx K) ns Q qs v T L A c W f : Tm K :=
  at_head f_lift_cmp ms (eta_ix ms P ns Q qs v T L A c W f) (len P).

End Full.
