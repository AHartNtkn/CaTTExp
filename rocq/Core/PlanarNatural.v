(* The planar table does not see definitions (Core/Definitions.v, [natural]):
   a row computed from mapped data is the mapped row. Its coherence rows are
   Contract.v's rule with the list former and planar substitution as extra
   heads, so this is ContractNatural.v's [coh_natural_with]; unfolding
   definitions fixes those heads because they have rows and so no definition. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Side Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.ContractTable Core.Multimap Core.PlanarRule.
Import ListNotations.

Local Abbreviation K := pname.

Section Defs.
Variable defs : @definitions K.
Hypothesis apart : separate planar_table defs.
Local Abbreviation m := (unfold planar_table defs).

Lemma list_free n : defs (mmh (mm_list n)) = None.
Proof. exact (proj1 apart (mmh (mm_list n)) d_nil _ eq_refl). Qed.
Lemma psub_free a b c : defs (mmh (mm_psub a b c)) = None.
Proof. exact (proj1 apart (mmh (mm_psub a b c)) d_nil _ eq_refl). Qed.

(* A head with a row at d_nil is mapped to itself *)
Lemma map_head k r s : term_rows K planar_table k d_nil = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k d_nil s) = former k d_nil (map_sub m s).
Proof.
  intros found length. change (map_tm m (former k d_nil s)) with (put_tm (tm_image m k d_nil d_nil) (map_sub m s)).
  cbn [tm_image unfold]. rewrite (proj1 apart k d_nil r found). unfold itself. rewrite found. cbn [option_map put_tm].
  rewrite map_sub_len, length, Nat.eqb_refl. cbn [andb tm_in]. rewrite ids_in by lia. cbn [subst_tm].
  rewrite <- length, <- (map_sub_len m s). now rewrite compose_ids.
Qed.
Lemma sub_rev_len vs : sub_len (@sub_rev pname vs) = length vs.
Proof. induction vs; cbn; auto. Qed.
Lemma map_sub_rev vs : map_sub m (@sub_rev pname vs) = @sub_rev pname vs.
Proof. induction vs as [|v vs IH]; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma objlist_fixed vs : vs <> [] -> map_tm m (objlist mmh vs) = objlist mmh vs.
Proof.
  destruct vs as [|v [|w vs]]; [congruence|reflexivity|]. intros _. unfold objlist.
  rewrite (map_head (mmh (mm_list (length (v :: w :: vs) - 2))) _ _ eq_refl).
  - unfold sub_of. now rewrite map_sub_rev.
  - unfold sub_of. rewrite sub_rev_len, length_rev. cbn [arity len]. rewrite stars_len. cbn [length]. lia.
Qed.
Lemma hom_fixed vs z : vs <> [] -> map_ty m (mm_hom mmh vs z) = mm_hom mmh vs z.
Proof. intros ne. unfold mm_hom. change (arr star (map_tm m (objlist mmh vs)) (var z) = arr star (objlist mmh vs) (var z)). now rewrite objlist_fixed. Qed.
Lemma stars_fixed n : map_ctx m (@stars pname n) = @stars pname n.
Proof. induction n as [|n IH]; cbn; [reflexivity|]. now rewrite IH. Qed.
End Defs.

Lemma pname_eqb_refl k : pname_eqb k k = true.
Proof. destruct k as [[|[]|[]]|[n|a b c|]]; cbn; rewrite ?Nat.eqb_refl; reflexivity. Qed.
(* The rule has a row, so no definition has the name of the plain coherence *)
Lemma some_row : { ix & { r | term_rows K planar_table (rule plain_name) ix = Some r } }.
Proof.
  exists (index (extend empty star) (eqv star (var 0) (var 0)) (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty (var 0))).
  eexists. vm_compute. reflexivity.
Qed.

Theorem planar_table_natural : natural planar_table.
Proof.
  constructor.
  - intros defs apart [c|mm] ix r found all.
    + cbn [term_rows planar_table planar_rows] in *.
      apply (coh_natural_with rule pname_eqb pname_eqb_refl pname_eqb_sound accept extra (unfold planar_table defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl))
        with (T := with_definitions planar_table defs).
      * intros c' ix0 ix' r' here. exact (separate_itself planar_table defs (rule c') ix0 ix' r' apart here).
      * intros k iy n A e. discriminate.
      * intros k ix0 iy n t. now apply unfold_solid_image.
      * intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart _ _ _ here).
      * intros k ix' r' s e here length.
        assert (base : term_rows K planar_table k ix' = Some r').
        { destruct k as [c'|[n|a b c'|]]; try discriminate; cbn [term_rows with_definitions] in here;
            [rewrite (list_free defs apart) in here|rewrite (psub_free defs apart) in here]; exact here. }
        destruct k as [c'|[n|a b c'|]]; try discriminate; destruct ix'; try discriminate base;
          exact (map_head defs apart _ _ _ base length).
      * exact found.
      * exact all.
    + destruct mm as [n|a b c|]; cbn [term_rows planar_table planar_rows mm_rows] in found |- *; [..|discriminate];
        destruct ix; try discriminate; injection found as <-; unfold map_row; cbn [premises arity result map map_data].
      * cbn [map_ctx map_ty]. now rewrite (stars_fixed defs).
      * unfold psub_arity, psub_result. cbn [map_ctx]. unfold psub_f_ty, psub_g_ty.
        rewrite (stars_fixed defs), !(hom_fixed defs apart); [reflexivity|..]; unfold psub_Phi, psub_L1;
          [destruct a; cbn; congruence|cbn; congruence|destruct a; cbn; congruence].
  - intros defs apart k ix r found. discriminate.
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D A t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty A a), (tm t b), (tm u d).
Qed.
