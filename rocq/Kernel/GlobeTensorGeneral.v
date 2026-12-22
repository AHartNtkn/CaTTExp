From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax TypingWith Subst DesArity DesInterfaces Kernel.Rules Kernel.Worlds Kernel.Typing Kernel.Definitions Kernel.Brep Kernel.Multimap
  Kernel.Names Kernel.GlobeTensor.
Import ListNotations.

(* W ⊗ Dᵏ is typed for every k and every object W, at once. *)

Section Disk.
Context {K : Type}.

Lemma lookup_extend (G : Ctx K) A i : i < len G -> lookup (extend G A) i = lookup G i.
Proof. intros below. cbn [lookup]. destruct (Nat.eqb_spec i (len G)); [lia|reflexivity]. Qed.

Lemma lookup_disk_prefix m i : i < len (disk (K:=K) m) -> lookup (disk (K:=K) (S m)) i = lookup (disk m) i.
Proof.
  intros below. cbn [disk]. rewrite lookup_extend; [|cbn [len]; lia]. now apply lookup_extend.
Qed.

Lemma lookup_disk_le n m i : m <= n -> i < len (disk (K:=K) m) -> lookup (disk (K:=K) n) i = lookup (disk m) i.
Proof.
  induction 1 as [|n le IH]; intros below; [reflexivity|].
  rewrite lookup_disk_prefix; [now apply IH|]. rewrite !disk_len in *. lia.
Qed.

Lemma lookup_disk_top m : lookup (disk (K:=K) m) (m + m) = Some (disk_ty m).
Proof.
  destruct m as [|m]; [reflexivity|]. cbn [disk lookup len]. rewrite disk_len.
  replace (S m + S m) with (S (S (m + m))) by lia. now rewrite Nat.eqb_refl.
Qed.

Lemma lookup_disk_one n : 1 <= n -> lookup (disk (K:=K) n) 1 = Some star.
Proof. intros le. rewrite (lookup_disk_le n 1 1); [reflexivity|exact le|cbn; lia]. Qed.
Lemma lookup_disk_two n : 1 <= n -> lookup (disk (K:=K) n) 2 = Some (arr star (var 0) (var 1)).
Proof. intros le. rewrite (lookup_disk_le n 1 2); [reflexivity|exact le|cbn; lia]. Qed.

Lemma bottom_disk_ty j : bottom (K:=K) (disk_ty (S j)) = Some (var 0, var 1).
Proof. induction j as [|j IH]; [reflexivity|]. cbn [disk_ty bottom] in *. exact IH. Qed.

Lemma take_disk n : take 1 (disk (K:=K) n) = extend empty star.
Proof.
  induction n as [|n IH]; [reflexivity|]. cbn [disk take len]. rewrite disk_len.
  replace (Nat.leb (S (S (S (n + n)))) 1) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (Nat.leb (S (S (n + n))) 1) with false by (symmetry; apply Nat.leb_gt; lia).
  exact IH.
Qed.

Section Entries.
(* Any declaration that starts like a disk: W, X, and an arrow W → X *)
Context (eqk : K -> K -> bool) (E : Ctx K)
  (one : lookup E 1 = Some star) (two : lookup E 2 = Some (arr star (var 0) (var 1))).

Lemma sort_base_one : sort_base 1 E 1 = None.
Proof. unfold sort_base, sort_at. rewrite one, two. reflexivity. Qed.
Lemma at_base_one : at_base 1 E (var 1) = Some None.
Proof.
  unfold at_base. replace (sort_at 1 E 1) with true; [now rewrite sort_base_one|].
  unfold sort_at. now rewrite one.
Qed.
Lemma source_zero : source_ok 1 E (var 0) = true.
Proof. reflexivity. Qed.

Lemma entry_disk e j : entry_ok eqk 1 E [] e (disk_ty j) = true.
Proof.
  unfold entry_ok. destruct (is_struct 1 E e || is_companion eqk 1 E [] e); [reflexivity|].
  destruct j as [|[|j]]; [reflexivity| |].
  - cbn [disk_ty Nat.add]. rewrite source_zero, at_base_one. reflexivity.
  - cbn [disk_ty]. pose proof (bottom_disk_ty (S j)) as bt. cbn [disk_ty bottom] in bt.
    remember (disk_ty (K:=K) (S j)) as B eqn:HB. destruct B as [|B' t u].
    + cbn [disk_ty] in HB. discriminate.
    + destruct j as [|j].
      * cbn [disk_ty] in HB. injection HB as -> -> ->. cbn -[at_base source_ok cell_companion_ok]. rewrite at_base_one. exact source_zero.
      * cbn [disk_ty] in HB. injection HB as eB' -> ->. destruct B' as [|B'' t' u'].
        -- destruct j; discriminate eB'.
        -- cbn [bottom] in bt |- *. rewrite bt, source_zero. unfold unbased. now rewrite at_base_one.
Qed.

Lemma entries_disk m : entries_ok eqk 1 E [] (disk (K:=K) m) = true.
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [disk entries_ok len].
  rewrite disk_len.
  replace (Nat.leb (S (S (S (m + m)))) 1) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (Nat.leb (S (S (m + m))) 1) with false by (symmetry; apply Nat.leb_gt; lia).
  rewrite IH, !entry_disk. reflexivity.
Qed.

End Entries.

Lemma declaration_disk eqk n : 1 <= n -> declaration eqk 1 1 (disk (K:=K) n) [] = true.
Proof.
  intros big. unfold declaration, positive.
  rewrite entries_disk; [|apply lookup_disk_one, big|apply lookup_disk_two, big].
  unfold sort_at. rewrite lookup_disk_one by exact big. rewrite disk_len. reflexivity.
Qed.

Lemma declaration_sphere eqk k : 1 <= k -> declaration eqk 1 1 (extend (disk (K:=K) k) (disk_ty k)) [] = true.
Proof.
  intros big.
  assert (one : lookup (extend (disk (K:=K) k) (disk_ty k)) 1 = Some star)
    by (rewrite lookup_extend; [apply lookup_disk_one, big|rewrite disk_len; lia]).
  assert (two : lookup (extend (disk (K:=K) k) (disk_ty k)) 2 = Some (arr star (var 0) (var 1)))
    by (rewrite lookup_extend; [apply lookup_disk_two, big|rewrite disk_len; lia]).
  unfold declaration, positive. cbn [entries_ok len]. rewrite disk_len.
  replace (Nat.leb (S (S (k + k))) 1) with false by (symmetry; apply Nat.leb_gt; lia).
  rewrite entries_disk, entry_disk by assumption.
  unfold sort_at. rewrite one. reflexivity.
Qed.
End Disk.

Section Typed.
Context (sig : Signature).
Local Abbreviation K := (constants sig).
Context (kit : formers K).

Lemma disk_ok w m : ok_ctx sig kit w (disk m) * ok_ty sig kit w (disk m) (disk_ty m).
Proof.
  induction m as [|m [ctx ty]].
  - assert (c : ok_ctx sig kit w (disk 0)) by (apply ok_extend; [apply ok_empty|apply ok_star, ok_empty]).
    split; [exact c|apply ok_star, c].
  - assert (c1 : ok_ctx sig kit w (extend (disk m) (disk_ty m))) by (apply ok_extend; assumption).
    assert (t1 : ok_ty sig kit w (extend (disk m) (disk_ty m)) (disk_ty (S m))).
    { cbn [disk_ty]. apply ok_arr; apply ok_var; try exact c1.
      - rewrite lookup_extend; [apply lookup_disk_top|rewrite disk_len; lia].
      - cbn [lookup]. rewrite disk_len, Nat.eqb_refl. reflexivity. }
    assert (c2 : ok_ctx sig kit w (disk (S m))) by (cbn [disk]; apply ok_extend; assumption).
    split; [exact c2|]. cbn [disk_ty]. apply ok_arr; apply ok_var; try exact c2.
    + rewrite lookup_disk_prefix, lookup_disk_top; [reflexivity|rewrite disk_len; lia].
    + cbn [disk lookup len]. rewrite disk_len.
      replace (Nat.eqb (S (m + m)) (S (S (m + m)))) with false by (symmetry; apply Nat.eqb_neq; lia).
      now rewrite Nat.eqb_refl.
Qed.
End Typed.

Definition all_name := brep (mk_brep b_all 0 1 1).

Lemma tensor_head defs k : defs all_name = None ->
  head (rule_of (kernel_formers defs)) all_name (d_ctx (globe_decl (K:=kernel_name) k) [] d_nil) =
  Some (plain_rule 1 (extend empty star) [] star [has_ctx (globe_decl k) []] no_verdict false).
Proof.
  intros nodef. unfold head. cbn [rule_of kernel_formers with_definitions]. unfold rule_with. rewrite nodef.
  change (rule_of primitive_kit) with primitive_rule. unfold all_name, primitive_rule, brep_rule.
  cbn [b_kind b_q b_i b_p]. unfold globe_decl.
  rewrite (declaration_disk kernel_name_eqb (S k)) by lia.
  rewrite take_disk. cbn [below filter base_premises flat_map app]. reflexivity.
Qed.

(* W ⊗ Dᵏ is an object, for every k and every object W of every context, in
   every kernel whose definitions leave BREP's ∀ alone. *)
Theorem tensor_ok defs k w G W : defs all_name = None ->
  ok_tm kernel_names (kernel_formers defs) w G W star ->
  ok_tm kernel_names (kernel_formers defs) w G (tensor brep k W) star.
Proof.
  intros nodef typed.
  refine (ok_former kernel_names (kernel_formers defs) _ G all_name (d_ctx (globe_decl k) [] d_nil) _
            (subs [W]) (tensor_head defs k nodef) _ _).
  - cbn [arity arity_marks plain_rule]. eapply ok_snoc.
    + eapply ok_nil; [eapply ok_tm_ambient; exact typed|reflexivity].
    + exact typed.
    + reflexivity.
  - cbn [premises plain_rule app]. apply premise_ctx; [apply disk_ok|].
    apply premise_ty; [|apply no_premise]. apply ok_star. apply ok_extend; [apply ok_empty|apply ok_star, ok_empty].
Qed.

Theorem tensor_typed_every defs k ns G W : defs all_name = None ->
  kernel_typed defs ns G W star -> kernel_typed defs ns G (tensor brep k W) star.
Proof. apply tensor_ok. Qed.

(* The boundary W ⊗ ∂Dᵏ likewise, for every k ≥ 1 *)
Lemma boundary_head defs k : 1 <= k -> defs all_name = None ->
  head (rule_of (kernel_formers defs)) all_name (d_ctx (sphere_decl (K:=kernel_name) k) [] d_nil) =
  Some (plain_rule 1 (extend empty star) [] star [has_ctx (sphere_decl k) []] no_verdict false).
Proof.
  intros big nodef. unfold head. cbn [rule_of kernel_formers with_definitions]. unfold rule_with. rewrite nodef.
  change (rule_of primitive_kit) with primitive_rule. unfold all_name, primitive_rule, brep_rule.
  cbn [b_kind b_q b_i b_p]. unfold sphere_decl.
  rewrite (declaration_sphere kernel_name_eqb k big).
  replace (take 1 (extend (disk (K:=kernel_name) k) (disk_ty k))) with (@extend kernel_name empty star)
    by (cbn [take len]; rewrite disk_len, take_disk;
        replace (Nat.leb (S (S (k + k))) 1) with false by (symmetry; apply Nat.leb_gt; lia); reflexivity).
  cbn [below filter base_premises flat_map app]. reflexivity.
Qed.

Theorem boundary_ok defs k w G W : 1 <= k -> defs all_name = None ->
  ok_tm kernel_names (kernel_formers defs) w G W star ->
  ok_tm kernel_names (kernel_formers defs) w G (boundary brep k W) star.
Proof.
  intros big nodef typed.
  refine (ok_former kernel_names (kernel_formers defs) _ G all_name (d_ctx (sphere_decl k) [] d_nil) _
            (subs [W]) (boundary_head defs k big nodef) _ _).
  - cbn [arity arity_marks plain_rule]. eapply ok_snoc.
    + eapply ok_nil; [eapply ok_tm_ambient; exact typed|reflexivity].
    + exact typed.
    + reflexivity.
  - cbn [premises plain_rule app]. apply premise_ctx.
    + unfold sphere_decl. match goal with |- ok_ctx _ _ ?w _ => destruct (disk_ok kernel_names (kernel_formers defs) w k) as [c t] end.
      apply ok_extend; assumption.
    + apply premise_ty; [|apply no_premise]. apply ok_star. apply ok_extend; [apply ok_empty|apply ok_star, ok_empty].
Qed.
Theorem boundary_typed_every defs k ns G W : 1 <= k -> defs all_name = None ->
  kernel_typed defs ns G W star -> kernel_typed defs ns G (boundary brep k W) star.
Proof. apply boundary_ok. Qed.

(* Reading a k-cell as a map, for every k: any model s of G_k in G, that is
   a k-cell with its boundary, between maps from s₀ to s₁, gives the leg
   W ⊗ Dᵏ → C at W = s₀, C = s₁. *)
Definition leg_name := brep (mk_brep b_leg 0 1 1).

Lemma read_head defs k : defs leg_name = None ->
  head (rule_of (kernel_formers defs)) leg_name (d_ctx (globe_decl (K:=kernel_name) k) [] d_nil) =
  Some (plain_rule 1 (globe_decl k) [] (arr star (forall_at brep (globe_decl k) [] 1 1 (id_sub_n kernel_name 1)) (var 1))
          [has_ctx (globe_decl k) []] no_verdict false).
Proof.
  intros nodef. unfold head. cbn [rule_of kernel_formers with_definitions]. unfold rule_with. rewrite nodef.
  change (rule_of primitive_kit) with primitive_rule. unfold leg_name, primitive_rule, brep_rule.
  cbn [b_kind b_q b_i b_p]. unfold globe_decl.
  rewrite (declaration_disk kernel_name_eqb (S k)) by lia.
  assert (cs : ctx_scoped (K:=constants kernel_names) (disk (K:=kernel_name) (S k)) = true) by (apply ctx_scope_test, disk_closed).
  unfold rule_scoped. cbn [parameters arity result plain_rule]. rewrite disk_len, cs. reflexivity.
Qed.

Theorem read_ok defs k w G s : defs leg_name = None -> defs all_name = None ->
  ok_sub kernel_names (kernel_formers defs) w G s (globe_decl k) [] ->
  ok_tm kernel_names (kernel_formers defs) w G (leg_at brep (globe_decl k) [] 1 1 s)
    (arr star (tensor brep k (sub_lookup _ s 0)) (sub_lookup _ s 1)).
Proof.
  intros noleg noall model.
  refine (ok_former kernel_names (kernel_formers defs) _ G leg_name (d_ctx (globe_decl k) [] d_nil) _
            s (read_head defs k noleg) model _).
  cbn [premises plain_rule app]. apply premise_ctx; [apply disk_ok|].
  apply premise_ty; [|apply no_premise].
  match goal with |- ok_ty _ _ ?w _ _ => destruct (disk_ok kernel_names (kernel_formers defs) w (S k)) as [c _] end.
  apply ok_arr.
  - apply (tensor_ok defs k); [exact noall|]. apply ok_var; [exact c|].
    unfold globe_decl. rewrite (lookup_disk_le (S k) 0 0); [reflexivity|lia|cbn; lia].
  - apply ok_var; [exact c|]. unfold globe_decl. apply lookup_disk_one. lia.
Qed.

Theorem read_typed_every defs k ns G s : defs leg_name = None -> defs all_name = None ->
  ok_sub kernel_names (kernel_formers defs) (kernel_world ns G) G s (globe_decl k) [] ->
  kernel_typed defs ns G (leg_at brep (globe_decl k) [] 1 1 s)
    (arr star (tensor brep k (sub_lookup _ s 0)) (sub_lookup _ s 1)).
Proof. apply read_ok. Qed.

(* The disk of iterated identities on W is a model of Dᵐ, for every m. *)
Section Identities.
Context (defs : kernel_definitions).
Local Abbreviation kit := (kernel_formers defs).
Local Abbreviation KK := (constants kernel_names).

Lemma idsub_ok w G W m : ok_tm kernel_names kit w G W star ->
  (ok_sub kernel_names kit w G (fst (idsub (K:=KK) W m)) (disk m) [] *
   ok_tm kernel_names kit w G (snd (idsub W m)) (subst_ty (disk_ty m) (fst (idsub W m)))) *
  ((snd (idsub (K:=KK) W m) = sub_lookup _ (fst (idsub W m)) (m + m)) * (sub_len _ (fst (idsub (K:=KK) W m)) = S (m + m))).
Proof.
  intros typed. pose proof (ok_tm_ambient _ _ _ _ _ _ typed) as amb.
  induction m as [|m [[sub topt] [same size]]].
  - cbn [idsub fst snd disk disk_ty]. split; [split|split; reflexivity].
    + eapply ok_snoc; [eapply ok_nil; [exact amb|reflexivity]|exact typed|reflexivity].
    + exact typed.
  - cbn [idsub]. destruct (idsub W m) as [s t]. cbn [fst snd] in *.
    assert (s1 : ok_sub kernel_names kit w G (sub_extend s t) (extend (disk m) (disk_ty m)) []).
    { eapply ok_snoc; [exact sub|exact topt|reflexivity]. }
    assert (scope : scoped_ty (sub_len _ s) (disk_ty (K:=KK) m)) by (apply disk_ty_scope; lia).
    assert (i_ok : ok_tm kernel_names kit w G (id_on m s) (arr (subst_ty (disk_ty m) s) t t)).
    { unfold id_on.
      assert (ty : ok_tm kernel_names kit w G
        (coh (disk m) (arr (disk_ty m) (var (m + m)) (var (m + m))) s)
        (subst_ty (arr (disk_ty m) (var (m + m)) (var (m + m))) s)).
      { apply ok_coh; [apply disk_pasting|apply disk_ok| |apply des_side_identity|exact sub].
        destruct (disk_ok kernel_names kit (top kernel_names [] (len (disk (K:=KK) m))) m) as [c _].
        apply ok_arr; apply ok_var; try exact c; apply disk_top_lookup. }
      cbn [subst_ty subst_tm] in ty. rewrite <- same in ty. exact ty. }
    split; [split|split].
    + eapply ok_snoc; [exact s1| |reflexivity].
      cbn [disk_ty subst_ty subst_tm]. rewrite subst_ty_extend by exact scope.
      cbn [sub_lookup]. rewrite size, Nat.eqb_refl.
      replace (Nat.eqb (m + m) (S (m + m))) with false by (symmetry; apply Nat.eqb_neq; lia).
      rewrite <- same. exact i_ok.
    + rewrite subst_ty_extend.
      * cbn [disk_ty subst_ty subst_tm]. rewrite subst_ty_extend by exact scope.
        cbn [sub_lookup]. rewrite size, Nat.eqb_refl.
        replace (Nat.eqb (m + m) (S (m + m))) with false by (symmetry; apply Nat.eqb_neq; lia).
        rewrite <- same. exact i_ok.
      * cbn [sub_len]. apply disk_ty_scope. lia.
    + cbn [sub_lookup sub_len]. rewrite size. replace (S m + S m) with (S (S (m + m))) by lia.
      now rewrite Nat.eqb_refl.
    + cbn [sub_len]. rewrite size. lia.
Qed.
End Identities.

Lemma idsub_len {K} (W : Tm K) m : sub_len K (fst (idsub W m)) = S (m + m).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [idsub]. destruct (idsub W m) as [s t]. cbn [fst sub_len] in *. lia.
Qed.
Lemma idsub_prefix {K} (W : Tm K) m i : i < S (m + m) ->
  sub_lookup K (fst (idsub W (S m))) i = sub_lookup K (fst (idsub W m)) i.
Proof.
  intros below. pose proof (idsub_len W m) as size. cbn [idsub]. destruct (idsub W m) as [s t].
  cbn [fst sub_lookup sub_len] in *. rewrite size.
  replace (Nat.eqb i (S (S (m + m)))) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (Nat.eqb i (S (m + m))) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.
Lemma idsub_low {K} (W : Tm K) m i : i <= 1 -> sub_lookup K (fst (idsub W (S m))) i = W.
Proof.
  intros low. induction m as [|m IH].
  - destruct i as [|[|]]; [reflexivity|reflexivity|lia].
  - rewrite idsub_prefix by lia. exact IH.
Qed.

(* The projection W ⊗ Dᵏ → W, for every k *)
Theorem proj_typed_every defs k ns G W : defs leg_name = None -> defs all_name = None ->
  kernel_typed defs ns G W star -> kernel_typed defs ns G (proj brep k W) (arr star (tensor brep k W) W).
Proof.
  intros noleg noall typed.
  destruct (idsub_ok defs _ G W (S k) typed) as [[model _] _].
  pose proof (read_typed_every defs k ns G _ noleg noall model) as leg.
  rewrite !idsub_low in leg by lia. exact leg.
Qed.





