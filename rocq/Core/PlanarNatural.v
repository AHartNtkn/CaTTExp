(* The planar tables do not see definitions (Core/Definitions.v, [natural]):
   a row computed from mapped data is the mapped row. Proved for [ptable E A],
   the coherence rule with extra heads E and condition A beside Multimap.v's
   rows, for any E among the list heads and any A: so for PlanarRule.v's
   planar_table and PlanarTree.v's tree_table. Its coherence rows are
   Contract.v's rule with the list former and planar substitution as extra
   heads, so this is ContractNatural.v's [coh_natural_with]; unfolding
   definitions fixes those heads because they have rows and so no definition. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Side Core.Maps Core.Definitions Core.Contract Core.ContractNatural Core.ContractTable Core.Multimap Core.MultimapNatural Core.PlanarRule Core.PlanarTree.
Import ListNotations.

Local Abbreviation K := pname.

Lemma pname_eqb_refl k : pname_eqb k k = true.
Proof. destruct k as [[|[]|[]|[]]|[n| |a b c]]; cbn; rewrite ?Nat.eqb_refl; reflexivity. Qed.

Section Table.
Variables (E : K -> bool) (A : Ctx K -> Ty K -> bool).
(* The extra heads are list heads *)
Hypothesis E_heads : forall k, E k = true -> match k with mmh _ => True | _ => False end.
(* The rule has a row, so no definition has the name of the plain coherence *)
Hypothesis some_row : { ix & { r | coh_rows_with rule pname_eqb E A plain_name ix = Some r } }.
Definition ptable : table K := {|
  term_rows := fun k ix => match k with
    | rule c => coh_rows_with rule pname_eqb E A c ix
    | mmh m => mm_rows mmh m ix end;
  same_name := pname_eqb; same_name_sound := pname_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation; width := mm_width view; width_subst := mm_width_subst view; width_former := mm_width_former view |}.

Theorem ptable_natural : natural ptable.
Proof.
  constructor.
  - intros defs apart [c|mm] ix r found all.
    + cbn [term_rows ptable] in *.
      apply (coh_natural_with rule pname_eqb pname_eqb_refl pname_eqb_sound A E (unfold ptable defs) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl))
        with (T := with_definitions ptable defs).
      * intros c' ix0 ix' r' here. exact (separate_itself ptable defs (rule c') ix0 ix' r' apart here).
      * intros k ix0 iy n t. now apply unfold_solid_image.
      * intros ix'. destruct some_row as [iy [r' here]]. cbn [term_rows with_definitions]. now rewrite (proj1 apart (rule plain_name) iy r' here).
      * reflexivity.
      * intros k ix' r' s e here length.
        pose proof (E_heads k e) as hk. destruct k as [c'|n]; [contradiction|]. exact (mm_image ptable mmh (fun _ _ => eq_refl) defs apart n ix' r' s here length).
      * exact found.
      * exact all.
    + exact (mm_natural ptable mmh (fun _ _ => eq_refl) defs apart mm ix r found).
  - intros defs D m dc. cbn. unfold is_pasting. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [_ [_ [cx _]]]. now rewrite (cx D dc).
  - intros defs D B t u m dc dt. cbn. unfold gray_coherence, gray_operation. destruct (plain_map m (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl)) as [ty [tm [cx _]]].
    cbn [deep_ty] in dt. apply andb_true_iff in dt as [a dt]. apply andb_true_iff in dt as [b d]. now rewrite (cx D dc), (ty B a), (tm t b), (tm u d).
  - intros defs apart G t d. refine (mm_width_natural ptable mmh (fun _ _ => eq_refl) defs apart view _ G t d).
    intros [c|n] p; cbn; congruence.
Qed.
End Table.

Lemma extra_heads k : extra k = true -> match k with mmh _ => True | _ => False end.
Proof. destruct k; cbn; try discriminate; auto. Qed.
Definition refl_ix : Data K :=
  index (extend empty star) (eqv star (var 0) (var 0)) (extend empty star) (eqv star (var 0) (var 0)) (sub_extend sub_empty (var 0)).
Theorem planar_table_natural : natural planar_table.
Proof.
  refine (ptable_natural extra accept extra_heads _). exists refl_ix. eexists. vm_compute. reflexivity.
Qed.
Theorem tree_table_natural : natural tree_table.
Proof.
  refine (ptable_natural tree_extra tree_accept extra_heads _). exists refl_ix. eexists. vm_compute. reflexivity.
Qed.
