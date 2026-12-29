(* Equal substituted expressions agree at all the names they use. *)
From CaTTExp.Kernel Require Import Syntax.
From CaTTExp.Facts Require Import Substitution SubstitutionFixedConstructors.

Local Notation sub_faces f bs :=
  (map (fun b => (sub f (fst b), sub f (snd b))) bs).

Local Lemma substitution_comparisons :
  (forall A, ty_comparison A) /\ (forall t, tm_comparison t) /\ (forall E, tel_comparison E) /\
  (forall P, sg_comparison P) /\ (forall e, entry_comparison e) /\ (forall w, value_comparison w) /\
  (forall F, family_comparison F) /\
  (forall M, motive_comparison M) /\ (forall w, motive_value_comparison w).
Proof.
  apply syntax_ind.
  - intros f f' g g' _ _. reflexivity.
  - intros Xs at_Xs Z at_Z.
    compare_substituted_constructor (fun '(Xs', Z') => maps Xs' Z')
      (fun f => (sub_args f Xs, sub f Z)).
  - intros k gap A at_A t at_t u at_u.
    compare_substituted_constructor (fun '(A', t', u') => cell k gap A' t' u')
      (fun f => (sub_ty f A, sub f t, sub f u)).
  - intros n f f' g g' keeps. exact (keeps n).
  - intros D _ A _ s at_s.
    compare_substituted_constructor (coh D A) (fun f => sub_args f s).
  - intros h s at_s.
    compare_substituted_constructor (op h) (fun f => sub_args f s).
  - intros E at_E C at_C p at_p e at_e.
    compare_substituted_constructor (fun '(E', C', p', e') => con E' C' p' e')
      (fun f => (sub_motive f E, sub_ty (up_sub (tel_size (motive_tel E)) f) C, sub f p, sub_args f e)).
  - intros E at_E C at_C p at_p.
    compare_substituted_constructor (fun '(E', C', p') => conb E' C' p')
      (fun f => (sub_motive f E, sub_ty (up_sub (tel_size (motive_tel E)) f) C, sub f p)).
  - intros b gap A at_A x at_x y at_y t at_t s at_s s' at_s' l at_l r at_r.
    compare_substituted_constructor
      (fun '(A', x', y', t', u, v, l', r') => inv b gap A' x' y' t' u v l' r')
      (fun f => (sub_ty f A, sub f x, sub f y, sub f t, sub f s, sub f s', sub f l, sub f r)).
  - intros S at_S i.
    compare_substituted_constructor (fun S' => gen S' i) (fun f => sub_sg f S).
  - intros S at_S s at_s i.
    compare_substituted_constructor (fun '(S', s') => lft S' s' i)
      (fun f => (sub_sg f S, sub_args f s)).
  - intros Xs at_Xs Ys at_Ys A at_A bs at_bs p at_p q at_q r at_r i.
    compare_substituted_constructor
      (fun '(Xs', Ys', A', bs', p', q', r') => arr Xs' Ys' A' bs' p' q' r' i)
      (fun f => (sub_args f Xs, sub_args f Ys, sub f A, sub_faces f bs, sub f p, sub f q, sub f r)).
  - intros left A at_A C at_C Ws at_Ws t at_t i.
    compare_substituted_constructor (fun '(A', C', Ws', t') => res left A' C' Ws' t' i)
      (fun f => (sub f A, sub f C, sub_args f Ws, sub f t)).
  - exact compare_eq_telescope.
  - exact compare_lift_telescope.
  - exact compare_morphism_telescope.
  - exact compare_arrow_telescope.
  - exact compare_residual_telescope.
  - exact compare_signature.
  - intros f f' g g' _ _. reflexivity.
  - exact compare_projection.
  - intros v s f f' g g' keeps same. reflexivity.
  - exact compare_field.
  - exact compare_cell_over_object.
  - exact compare_value_over.
  - exact compare_cell_over.
  - exact compare_family_cell.
  - exact compare_initial_value_over.
  - exact compare_initial_cell_over.
  - exact compare_initial_family_cell.
  - intros S at_S t at_t N at_N F at_F.
    compare_substituted_constructor (fun '(S', t', N', F') => pulled S' t' N' F')
      (fun f => (sub f S, sub f t, sub f N, sub_fam f F)).
  - intros N at_N F at_F.
    compare_substituted_constructor (fun '(N', F') => itself N' F')
      (fun f => (sub f N, sub_fam f F)).
  - intros Z at_Z P at_P.
    compare_substituted_constructor (fun '(Z', P') => structure Z' P')
      (fun f => (sub f Z, sub_sg f P)).
  - intros v s G at_G.
    compare_substituted_constructor (Fam v s) (fun f => sub_args f G).
  - intros w at_w.
    compare_substituted_constructor Val (fun f => sub_value f w).
  - intros E at_E.
    compare_substituted_constructor ordinary_motive (fun f => sub_tel f E).
  - intros P at_P sigma at_sigma sources at_sources d F at_F G at_G.
    compare_substituted_constructor (fun '(P', sigma', sources', F', G') => family_motive P' sigma' sources' d F' G')
      (fun f => let under := up_sub (sg_size P + sg_mor P) f in
        (sub_sg f P, sub_args f sigma, sub_args under sources, sub_motive_value under F, sub_motive_value under G)).
  - intros w at_w.
    compare_substituted_constructor motive_direct (fun f => sub_value f w).
  - intros w at_w t at_t.
    compare_substituted_constructor (fun '(w', t') => motive_after w' t')
      (fun f => (sub_value f w, sub f t)).
Qed.

Lemma substitution_comparison_tm t f f' g g' :
  preserves_images f f' g g' -> sub f t = sub f' t -> sub g t = sub g' t.
Proof. exact (proj1 (proj2 substitution_comparisons) t f f' g g'). Qed.

Lemma substitution_comparison_ty A f f' g g' :
  preserves_images f f' g g' -> sub_ty f A = sub_ty f' A -> sub_ty g A = sub_ty g' A.
Proof. exact (proj1 substitution_comparisons A f f' g g'). Qed.

Lemma substitution_preserves_fixed t f g :
  (forall i, f i = var i -> g i = var i) -> sub f t = t -> sub g t = t.
Proof.
  intros preserves fixed.
  rewrite <- (sub_tm_identity t var (fun _ => eq_refl)) at 2.
  apply (substitution_comparison_tm t f var g var preserves).
  now rewrite (sub_tm_identity t var (fun _ => eq_refl)).
Qed.
