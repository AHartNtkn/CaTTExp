From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Kernel.Rules DesHeads GrayMarks Kernel.Brep Kernel.Cones.
Import ListNotations.

(* BREP at a general cone target Φ = (Θ, θ) (spec 09 §9.3, BREP-form,
   BREP-leg, BREP-intro), as closed heads beside Kernel/Brep.v's Φ = X_i.

   Index of ∀ and of the legs:  d_ctx E ms (d_ctx Θ [] (d_sub θ fs)),
   where E is a declaration with q parameters (as in Kernel/Brep.v), Θ a
   closed diagram context, θ a substitution from Θ into E, and fs the
   fillers of Θ's composite boundaries, encoded as a list of
   d_ctx Q [] (d_ty B (d_tm Π ...)) ending in d_nil.
   Index of Λ: d_ctx P ns (d_ctx E ms (d_ctx Θ [] (d_sub θ (d_sub υ
   (d_tm W (d_sub c fs)))))), with W item 0 and the cone c a substitution.

   Φ(W) over a context D is phi_ext: D followed by the cone's components,
   Θ's variables sent to θ and the apex to W. Every head carries the cone
   context it uses as a has_ctx premise, so the kernel checks each cone
   (Kernel/Cones.v). The legs are sibling heads, one per entry j of Θ
   (rocq-kernel-design.md §4, results with several parts).

   Restrictions against the spec, all of which only remove instances: θ sends
   each object of Θ to a sort variable of Δ or to a term free of Δ (the spec
   allows any `lim` object); Θ, the fillers and the cone are former-free
   (phi_decl); Θ's marks are not read, and the legs and Λ rebuild ∀ with
   none, so a ∀ whose Θ has marks has no legs. Every rule is a
   Brep.plain_rule, whose last premise is that the result is well formed.

   Not here yet: β at a general Φ (a cell of cones, which needs the cone
   transfor Tr_1 and precomposition of a cone with a map), Λ on cells, the
   cone rule's cells u and w. ⊤ = ∀ at E = Θ = [] is `top_tm` below, with `to_top_tm`. *)

Inductive phi_kind := g_all | g_leg | g_lam | g_lam_cell.

Record phi_name := mk_phi { g_kind : phi_kind; g_p : nat; g_q : nat; g_j : nat }.

Definition phi_kind_number k :=
  match k with g_all => 0 | g_leg => 1 | g_lam => 2 | g_lam_cell => 3 end.

Definition phi_eqb a b :=
  Nat.eqb (phi_kind_number (g_kind a)) (phi_kind_number (g_kind b)) &&
  (Nat.eqb (g_p a) (g_p b) && (Nat.eqb (g_q a) (g_q b) && Nat.eqb (g_j a) (g_j b))).

Lemma phi_eqb_sound a b : phi_eqb a b = true -> a = b.
Proof.
  destruct a as [k p q j], b as [l o r i]; unfold phi_eqb; cbn [g_kind g_p g_q g_j].
  rewrite !andb_true_iff, !Nat.eqb_eq. intros (same & -> & -> & ->).
  destruct k, l; try discriminate; reflexivity.
Qed.

Lemma phi_eqb_refl a : phi_eqb a a = true.
Proof. unfold phi_eqb. now rewrite !Nat.eqb_refl. Qed.

Section BrepPhi.
Context {K : Type} (phi : phi_name -> K) (eqbK : K -> K -> bool).

Fixpoint read_fillers (d : Data K) : option (fillers (K:=K)) :=
  match d with
  | d_nil => Some []
  | d_ctx Q _ (d_ty B (d_tm Π rest)) =>
      option_map (fun fs => (Q, B, Π) :: fs) (read_fillers rest)
  | _ => None
  end.

(* The components of Cone(Θ; c), as types over Cone(Θ; c). *)
Definition cone_entry (fs : fillers) (Θ : Ctx K) j : Ty K :=
  match lookup (cone_ctx eqbK fs Θ) (S (len Θ + j)) with Some T => T | None => star end.

Fixpoint sub_terms (s : Sub K) : list (Tm K) :=
  match s with sub_empty => [] | sub_extend r t => sub_terms r ++ [t] end.

Fixpoint sub_of_list (ts : list (Tm K)) (acc : Sub K) : Sub K :=
  match ts with [] => acc | t :: rest => sub_of_list rest (sub_extend acc t) end.

(* Φ(W) over D: D, then the components, with θ' : Θ → D and apex W over D. *)
Definition phi_sub (Θ : Ctx K) (θ' : Sub K) (W : Tm K) (ps : list (Tm K)) : Sub K :=
  sub_of_list ps (sub_extend θ' W).

Fixpoint phi_ext_from (fs : fillers) (Θ : Ctx K) (θ' : Sub K) (W : Tm K) (D : Ctx K) (j fuel : nat)
  : Ctx K :=
  match fuel with
  | 0 => D
  | S fuel' =>
      let ps := map (fun j' => var (len D - j + j')) (seq 0 (len Θ)) in
      phi_ext_from fs Θ θ' W (extend D (subst_ty (cone_entry fs Θ j) (phi_sub Θ θ' W ps)))
        (S j) fuel'
  end.

Definition phi_ext fs Θ θ' W D := phi_ext_from fs Θ θ' W D 0 (len Θ).

(* Θ, its fillers and so its cone context contain no former, so that
   unfolding opaque definitions leaves them as they are (the obligation
   `natural`). This is a restriction: a diagram or filler that uses (DES)
   inverses is not accepted yet. *)
Fixpoint pure_tm (t : Tm K) : bool :=
  match t with
  | var _ => true
  | coh G A s => pure_ctx G && pure_ty A && pure_sub s
  | _ => false
  end
with pure_ty (A : Ty K) : bool :=
  match A with star => true | arr B t u => pure_ty B && pure_tm t && pure_tm u end
with pure_ctx (G : Ctx K) : bool :=
  match G with empty => true | extend G A => pure_ctx G && pure_ty A end
with pure_sub (s : Sub K) : bool :=
  match s with sub_empty => true | sub_extend s t => pure_sub s && pure_tm t end.

Definition pure_fillers (fs : fillers (K:=K)) :=
  forallb (fun '(Q, B, Π) => pure_ctx Q && pure_ty B && pure_tm Π) fs.

(* θ sends objects of Θ to sorts or to objects free of Δ (spec: lim over Δ). *)
Fixpoint target_ok q (E : Ctx K) (Θ : Ctx K) (θ : Sub K) : bool :=
  match Θ, θ with
  | empty, sub_empty => true
  | extend Θ' A, sub_extend θ' t =>
      target_ok q E Θ' θ' &&
      match A with
      | star => sort_var q E t || negb (uses_from q t)
      | _ => true
      end
  | _, _ => false
  end.

Definition phi_decl q (E : Ctx K) ms (Θ : Ctx K) (θ : Sub K) (fs : fillers) :=
  positive q E ms && Nat.eqb (sub_len K θ) (len Θ) && target_ok q E Θ θ && pure_ctx Θ && pure_fillers fs
  && pure_ctx (cone_ctx eqbK fs Θ).

Definition all_phi E ms Θ θ fsd q (s : Sub K) : Tm K :=
  former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ [] (d_sub θ fsd))) s.
Definition leg_phi E ms Θ θ fsd q j (s : Sub K) : Tm K :=
  former (phi (mk_phi g_leg 0 q j)) (d_ctx E ms (d_ctx Θ [] (d_sub θ fsd))) s.

Definition phi_rule (b : phi_name) (ix : Data K) : option (rule K) :=
  let q := g_q b in let p := g_p b in let j := g_j b in
  match g_kind b, ix with
  | g_all, d_ctx E ms (d_ctx Θ _ (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          if phi_decl q E ms Θ θ fs then
            Some (plain_rule q (take q E) (below q ms) star
                    [has_ctx E ms; has_ctx (phi_ext fs Θ θ (var (len E)) (extend E star)) ms]
                    no_verdict false)
          else None
      | None => None
      end
  | g_leg, d_ctx E ms (d_ctx Θ _ (d_sub θ fsd)) =>
      match read_fillers fsd with
      | Some fs =>
          if phi_decl q E ms Θ θ fs && Nat.ltb j (len Θ) then
            let U := all_phi E ms Θ θ fsd q (id_sub_n K q) in
            let legs := map (fun j' => leg_phi E ms Θ θ fsd q j' (id_sub_n K (len E))) (seq 0 (len Θ)) in
            let T := subst_ty (cone_entry fs Θ j) (phi_sub Θ θ U legs) in
            Some (plain_rule q E ms T
                    [has_ctx E ms; has_ctx (phi_ext fs Θ θ U E) ms] no_verdict false)
          else None
      | None => None
      end
  | g_lam, d_ctx P ns (d_ctx E ms (d_ctx Θ _ (d_sub θ (d_sub v (d_tm W (d_sub c fsd)))))) =>
      match read_fillers fsd with
      | Some fs =>
          let D := instantiate P q v E in
          let ds := ns ++ shift_marks p q ms in
          let θ' := compose K θ (model P q v E) in
          let U := former (phi (mk_phi g_all 0 q 0)) (d_ctx E ms (d_ctx Θ [] (d_sub θ fsd))) v in
          let F := phi_ext fs Θ θ' W D in
          if phi_decl q E ms Θ θ fs && Nat.eqb p (len P) && Nat.eqb (sub_len K v) q
             && Nat.eqb (sub_len K c) (len Θ) then
            Some (plain_rule p P ns (arr star W U)
                    [has_ctx P ns; has_tm P ns U star []; has_item P ns 0 star [] false;
                     has_ctx F ds; has_sub D ds (sub_of_list (sub_terms c) (id_sub_n K (len D))) F []]
                    no_verdict false)
          else None
      | None => None
      end
  | _, _ => None
  end.

(* ⊤, the limit of the empty diagram over the empty declaration, and the map
   to it from an object W of a parameter context P with marks ns. *)
Definition top_tm : Tm K := all_phi empty [] empty sub_empty d_nil 0 sub_empty.
Definition to_top_tm (P : Ctx K) ns (W : Tm K) : Tm K :=
  former (phi (mk_phi g_lam (len P) 0 0))
    (d_ctx P ns (d_ctx empty [] (d_ctx empty [] (d_sub sub_empty (d_sub sub_empty (d_tm W (d_sub sub_empty d_nil)))))))
    (id_sub_n K (len P)).

End BrepPhi.
