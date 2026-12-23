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
Local Notation m := (unfold planar_table defs).

Lemma list_free n : defs (mmh (mm_list n)) = None.
Proof. exact (apart (mmh (mm_list n)) d_nil _ eq_refl). Qed.
Lemma psub_free a b c : defs (mmh (mm_psub a b c)) = None.
Proof. exact (apart (mmh (mm_psub a b c)) d_nil _ eq_refl). Qed.

(* A head with a row at d_nil is mapped to itself *)
Lemma map_head k r s : term_rows K planar_table k d_nil = Some r -> sub_len s = len (arity r) ->
  map_tm m (former k d_nil s) = former k d_nil (map_sub m s).
Proof.
  intros found length. change (map_tm m (former k d_nil s)) with (put_tm (tm_image m k d_nil d_nil) (map_sub m s)).
  cbn [tm_image unfold]. rewrite (apart k d_nil r found). unfold itself. rewrite found. cbn [option_map put_tm].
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
