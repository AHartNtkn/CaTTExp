(* Thm 13 (§10). Expand opaque applications from the newest declaration to the oldest. *)
From CaTTExp.Kernel Require Import Rules.

(* Missing arguments occur only in raw, ill-typed applications. A closed
   default makes the total raw operation commute with ambient substitution. *)
Definition opaque_argument (s : list tm) (i : nat) : tm := nth i s top.

Section Expand.
Context (h : nat) (b : tm).

Fixpoint unfold_ty (A : ty) : ty :=
  match A with
  | star => star
  | maps Xs Z => maps (map unfold_tm Xs) (unfold_tm Z)
  | cell k g A t u => cell k g (unfold_ty A) (unfold_tm t) (unfold_tm u)
  end
with unfold_tm (t : tm) : tm :=
  let terms := map unfold_tm in
  let pairs := map (fun p => (unfold_tm (fst p), unfold_tm (snd p))) in
  match t with
  | var i => var i
  | coh D A s => coh (map unfold_ty D) (unfold_ty A) (terms s)
  | op i s => if i =? h then sub (opaque_argument (terms s)) b else op i (terms s)
  | con M C p s => con (unfold_motive M) (unfold_ty C) (unfold_tm p) (terms s)
  | conb M C p => conb (unfold_motive M) (unfold_ty C) (unfold_tm p)
  | inv d g A x y t s s' l r =>
      inv d g (unfold_ty A) (unfold_tm x) (unfold_tm y) (unfold_tm t)
        (unfold_tm s) (unfold_tm s') (unfold_tm l) (unfold_tm r)
  | gen P i => gen (unfold_sg P) i
  | lft P s i => lft (unfold_sg P) (terms s) i
  | arr Xs Ys A bs p q r i =>
      arr (terms Xs) (terms Ys) (unfold_tm A) (pairs bs) (unfold_tm p)
        (unfold_tm q) (unfold_tm r) i
  | res d A C Ws t i => res d (unfold_tm A) (unfold_tm C) (terms Ws) (unfold_tm t) i
  end
with unfold_tel (E : tel) : tel :=
  let terms := map unfold_tm in
  match E with
  | ePt d g A u => ePt d g (unfold_ty A) (unfold_tm u)
  | eLift P s => eLift (unfold_sg P) (terms s)
  | eMor P s => eMor (unfold_sg P) (terms s)
  | eArr Xs Ys A bs p q r =>
      eArr (terms Xs) (terms Ys) (unfold_tm A)
        (map (fun b => (unfold_tm (fst b), unfold_tm (snd b))) bs)
        (unfold_tm p) (unfold_tm q) (unfold_tm r)
  | eRes d A C Ws t => eRes d (unfold_tm A) (unfold_tm C) (terms Ws) (unfold_tm t)
  end
with unfold_sg (P : sg) : sg :=
  match P with Sg d es => Sg d (map unfold_entry es) end
with unfold_entry (e : entry) : entry :=
  let pairs := map (fun p => (unfold_tm (fst p), unfold_tm (snd p))) in
  match e with
  | carrier => carrier
  | proj B => proj (unfold_tm B)
  | el v s => el v s
  | field A r => field (unfold_ty A) r
  | over w => over (unfold_tm w)
  | over_value w r => over_value (unfold_value w) r
  | over_cell w c i r => over_cell (unfold_tm w) (unfold_tm c) (map unfold_tm i) r
  | star_cell k F G r bs => star_cell k (unfold_value F) (unfold_value G) r (pairs bs)
  | over_value_first w r => over_value_first (unfold_value w) r
  | over_cell_first w r => over_cell_first (unfold_tm w) r
  | star_cell_first F G r bs => star_cell_first (unfold_value F) (unfold_value G) r (pairs bs)
  end
with unfold_value (w : value) : value :=
  match w with
  | pulled X t N F => pulled (unfold_tm X) (unfold_tm t) (unfold_tm N) (unfold_fam F)
  | itself N F => itself (unfold_tm N) (unfold_fam F)
  | structure Z P => structure (unfold_tm Z) (unfold_sg P)
  end
with unfold_fam (F : family) : family :=
  match F with
  | Fam v s G => Fam v s (map unfold_tm G)
  | Val w => Val (unfold_value w)
  end
with unfold_motive (M : contraction_motive) : contraction_motive :=
  match M with
  | ordinary_motive E => ordinary_motive (unfold_tel E)
  | family_motive P sigma sources d F G =>
      family_motive (unfold_sg P) (map unfold_tm sigma) (map unfold_tm sources) d
        (unfold_motive_value F) (unfold_motive_value G)
  end
with unfold_motive_value (w : motive_value) : motive_value :=
  match w with
  | motive_direct w => motive_direct (unfold_value w)
  | motive_after w f => motive_after (unfold_value w) (unfold_tm f)
  end.

Definition unfold_ctx := map unfold_ty.
Definition unfold_args := map unfold_tm.
Definition unfold_entries := map unfold_entry.
Definition unfold_side (s : side_condition) : side_condition :=
  match s with
  | s_gap k g A => s_gap k g (unfold_ty A)
  | s_coherent D A => s_coherent (unfold_ctx D) (unfold_ty A)
  | s_cells A => s_cells (unfold_ty A)
  | s_maps A => s_maps (unfold_ty A)
  | s_signature P => s_signature (unfold_sg P)
  | s_any P => s_any (unfold_sg P)
  end.

Definition unfold_natural_data (D : natural_data) : natural_data :=
  match D with
  | no_families => no_families
  | displayed_families sources d F G =>
      displayed_families (unfold_args sources) d (unfold_motive_value F) (unfold_motive_value G)
  end.

Definition unfold_judgment (J : judgment) : judgment :=
  match J with
  | j_ctx Γ => j_ctx (unfold_ctx Γ)
  | j_ty Γ A => j_ty (unfold_ctx Γ) (unfold_ty A)
  | j_tm Γ t A => j_tm (unfold_ctx Γ) (unfold_tm t) (unfold_ty A)
  | j_args Γ s D => j_args (unfold_ctx Γ) (unfold_args s) (unfold_ctx D)
  | j_sub Γ s D => j_sub (unfold_ctx Γ) (unfold_args s) (unfold_ctx D)
  | j_side s => j_side (unfold_side s)
  | j_natural Γ P C D =>
      j_natural (unfold_ctx Γ) (unfold_sg P) (unfold_ty C) (unfold_natural_data D)
  end.
End Expand.

Fixpoint unfold_registry_from {X : Type} (step : nat -> tm -> X -> X)
    (next : nat) (Σ : list opaque) (x : X) : X :=
  match Σ with
  | [] => x
  | o :: later => step next (body o) (unfold_registry_from step (S next) later x)
  end.

Definition unfold_registry (Σ : list opaque) (J : judgment) : judgment :=
  unfold_registry_from unfold_judgment symbol_count Σ J.

Lemma unfold_registry_from_app {X : Type} (step : nat -> tm -> X -> X) k Σ Δ x :
  unfold_registry_from step k (Σ ++ Δ) x =
  unfold_registry_from step k Σ (unfold_registry_from step (k + length Σ) Δ x).
Proof.
  induction Σ as [|o Σ IH] in k |- *.
  - cbn [app length unfold_registry_from]. now rewrite Nat.add_0_r.
  - cbn [app length unfold_registry_from]. rewrite IH. f_equal.
    now rewrite Nat.add_succ_r.
Qed.

Lemma unfold_registry_last Σ o J :
  unfold_registry (Σ ++ [o]) J =
  unfold_registry Σ (unfold_judgment (symbol_count + length Σ) (body o) J).
Proof. unfold unfold_registry. now rewrite unfold_registry_from_app. Qed.
