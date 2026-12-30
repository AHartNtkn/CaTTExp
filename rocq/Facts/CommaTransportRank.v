(* In dimension one transport uses the comma cone. Size its fixed beta
   template before filling it with the actual comparison and projections. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank SyntaxRankActions PostcomposeRank ElReserve
  SignatureOverCellPartsSubstitution TransportRankInstance TransportBoundaryRank.

Local Lemma comma_cone_beta_template_rank cost v s :
  term_rank cost (cone_beta (comma_sg v s (var 6) (var 5) (var 4)) [var 3; var 2; var 1; var 0] 2) <= 2048.
Proof. destruct v, s; apply Nat.leb_le; lazy; reflexivity. Qed.

Lemma comma_cone_beta_rank cost n v s E X p a b c d :
  1 <= n -> Forall (fun t => term_rank cost t <= n) [d;c;b;a;p;X;E] ->
  term_rank cost (cone_beta (comma_sg v s E X p) [a;b;c;d] 2) <= 2048*n.
Proof.
  intros positive each. set (f := at_ [d;c;b;a;p;X;E]).
  change (term_rank cost (cone_beta (comma_sg v s (sub f (var 6)) (sub f (var 5)) (sub f (var 4)))
    (sub_args f [var 3;var 2;var 1;var 0]) 2) <= 2048*n).
  rewrite <- SignatureOverCellPartsSubstitution.comma_cone_beta_substitution by reflexivity.
  eapply Nat.le_trans.
  - apply substituted_term_rank with (k := n); [exact positive|].
    unfold f. now apply ElReserve.bounded_template_images.
  - apply Nat.mul_le_mono_r, comma_cone_beta_template_rank.
Qed.

Local Lemma coherence_last_argument_rank cost D A args t :
  term_rank cost (gencoh D A (args ++ [t])) <=
  (3 + context_rank cost D + type_rank cost A + arguments_rank cost args) + term_rank cost t.
Proof.
  eapply Nat.le_trans; [apply gencoh_term_rank_bound|].
  unfold arguments_rank. rewrite sum_sizes_app.
  change (3 + context_rank cost D + type_rank cost A +
    (sum_sizes (term_rank cost) args + (term_rank cost t + 0)) <=
    (3 + context_rank cost D + type_rank cost A + sum_sizes (term_rank cost) args) + term_rank cost t).
  lia.
Qed.



Local Definition comma_transport_template v s k width :=
  transport 1 (Fam v s (vs 5 width))
    (Hom (Some ([var 1], var 2)) 0 [(k,var 3,var 4)]) (var (5+width)).

Local Ltac template_rank_compare := apply Nat.leb_le; lazy; reflexivity.

Local Lemma full_comma_transport_template_rank cost v s k :
  transport_pair_rank cost (comma_transport_template v s k fib_size) <= comma_template_limit.
Proof.
  destruct v, s.
  all: unfold comma_transport_template; cbn [transport faces rev app inputs output base_of nth];
    unfold transport_pair_rank, comma_pair; cbv zeta; cbn [pT pS fst_ snd_].
  all: lazymatch goal with
  | |- ?x + ?y + ?z + term_rank ?cost (gencoh ?D ?A
       [?u0; ?u1; ?u2; ?u3; ?u4; ?u5; ?u6; ?u7; ?u8; ?u9; cone_beta (comma_sg ?v ?s ?E ?X ?p)
          [?a;?b;?c;?d] 2]) <= _ =>
      let args := constr:([u0;u1;u2;u3;u4;u5;u6;u7;u8;u9]) in
      pose proof (coherence_last_argument_rank cost D A args
        (cone_beta (comma_sg v s E X p) [a;b;c;d] 2)) as coherence_bound;
      assert (beta_bound : term_rank cost (cone_beta (comma_sg v s E X p) [a;b;c;d] 2) <= 2048*8192)
      by (apply comma_cone_beta_rank; [template_rank_compare|];
          repeat apply Forall_cons; try apply Forall_nil; template_rank_compare);
      assert (remainder_bound : x+y+z+(3+context_rank cost D+type_rank cost A+arguments_rank cost args) <= 32768)
        by template_rank_compare;
      unfold comma_template_limit;
      cbn [app] in coherence_bound;
      lia
  end.
Qed.

Lemma comma_transport_template_rank cost v s k width :
  width = 0 \/ width = fib_size ->
  transport_pair_rank cost (comma_transport_template v s k width) <= comma_template_limit.
Proof.
  intros [empty | full]; subst width; [|apply full_comma_transport_template_rank].
  set (f := fun i => var (match i with 1 | 2 | 3 | 4 => i | 13 => 5 | _ => 0 end)).
  pose proof (transport_instance_rank cost 1 f 1 v s (vs 5 fib_size)
    (Hom (Some ([var 1],var 2)) 0 [(k,var 3,var 4)]) (var (5+fib_size))
    eq_refl (Nat.le_refl _) (fun _ => Nat.le_refl _)) as instance.
  rewrite Nat.mul_1_r in instance.
  change (transport_pair_rank cost (transport 1 (Fam v s (repeat (var 0) fib_size))
    (Hom (Some ([var 1],var 2)) 0 [(k,var 3,var 4)]) (var 5)) <=
    transport_pair_rank cost (comma_transport_template v s k fib_size)) in instance.
  assert (empty_family : transport 1 (Fam v s (repeat (var 0) fib_size))
    (Hom (Some ([var 1],var 2)) 0 [(k,var 3,var 4)]) (var 5) = comma_transport_template v s k 0).
  { destruct v; reflexivity. }
  rewrite empty_family in instance. eapply Nat.le_trans; [exact instance|apply full_comma_transport_template_rank].
Qed.

Lemma comma_transport_operand_rank cost v s k G So X u w r :
  (length G = 0 \/ length G = fib_size) ->
  Forall (fun t => term_rank cost t <= 1) G ->
  term_rank cost So <= 1 -> term_rank cost X <= 1 -> term_rank cost u <= 1 ->
  term_rank cost w <= 1 -> term_rank cost r <= 1 ->
  transport_pair_rank cost (comma_pair (Fam v s G) So X k u w r) <= comma_template_limit.
Proof.
  intros width family So_small X_small u_small w_small r_small.
  set (H := Hom (Some ([So],X)) 0 [(k, match v with Cocart => u | Cart => w end,
    match v with Cocart => w | Cart => u end)]).
  assert (parts : hom_parts_rank cost 1 H).
  { unfold H, hom_parts_rank. cbn [inputs output base_of faces].
    split; [now constructor|split; [exact X_small|]].
    constructor; [|constructor]. destruct v; now split. }
  pose proof (transport_boundary_instance cost 1 1 v s G H r (Nat.le_refl 1)
    (transport_boundary_arguments_rank cost 1 H G r parts family r_small)) as instance.
  rewrite Nat.mul_1_r in instance.
  change (transport_pair_rank cost (transport 1 (Fam v s G) H r) <=
    transport_pair_rank cost (comma_transport_template v s k (length G))) in instance.
  eapply Nat.le_trans with (transport_pair_rank cost (comma_transport_template v s k (length G))).
  - destruct v; exact instance.
  - now apply comma_transport_template_rank.
Qed.
