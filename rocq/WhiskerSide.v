(* The Gray side condition reads a term only through its support (S141,
   notes/open-issues.md). Two types that agree at the objects and whose cells above
   have the same supports ([sim]), with ends of the same supports, have the same side
   condition ([gray_side_sim]); such types give coherences of the same support
   ([coh_top_sim]). So the disk with a type like that of its top cell passes as the
   disk with the bare cells ([disk_side_sim], used by Core/WhiskerReading.v). A unary
   coherence of the top cell of a disk has the support of its argument there
   ([unary_image]): the tool for showing, for every height, that the type the input
   word reads on the whiskering pattern is like that, used in Core/WhiskerShape.v
   ([Rk_sim]). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax GraySupport DesArity DesUnits.
Import ListNotations.

Section Side.
Context {K : Type}.

Fixpoint sim (A A' : Ty K) : Prop := match A, A' with
  | star, star => True
  | arr star t u, arr star t' u' => t = t' /\ u = u'
  | arr (arr _ _ _ as B) t u, arr (arr _ _ _ as B') t' u' => sim B B' /\ top_support t = top_support t' /\ top_support u = top_support u'
  | _, _ => False end.

Lemma sim_parts A A' : sim A A' -> endpoints A = endpoints A' /\ dim K A = dim K A' /\ type_support A = type_support A'.
Proof.
  revert A'. induction A as [|B IH t u]; intros A'; destruct A' as [|B' t' u']; cbn [sim]; try tauto.
  all: destruct B as [|C a b]; try destruct B' as [|C' a' b']; cbv iota; try tauto.
  - intros [-> ->]. auto.
  - intros [s [et eu]]. destruct (IH _ s) as [e1 [e2 e3]]. cbn [endpoints dim type_support] in *. rewrite e1, e2, e3, et, eu. auto.
Qed.
Theorem gray_side_sim G B a b B' a' b' t t' u u' : sim (arr B a b) (arr B' a' b') -> top_support t = top_support t' -> top_support u = top_support u' ->
  gray_side G (arr B a b) t u = gray_side G (arr B' a' b') t' u'.
Proof.
  intros s et eu. destruct (sim_parts _ _ s) as [e1 [e2 e3]].
  unfold gray_side, gray_coherence, gray_operation, coherence_case, ends_ok, term_support. rewrite e1, e2, e3, et, eu. reflexivity.
Qed.
(* A coherence over D depends on its type only through [sim] *)
Lemma coh_top_sim D A A' s : sim A A' -> top_support (coh D A s) = top_support (coh D A' s).
Proof.
  intros h. destruct A as [|B a b], A' as [|B' a' b']; cbn [sim] in h; try contradiction; try reflexivity.
  all: destruct B as [|C c d]; try destruct B' as [|C' c' d']; cbv iota in h; try contradiction.
  - destruct h as [-> ->]. reflexivity.
  - destruct h as [h [ea eb]]. destruct (sim_parts _ _ h) as [f1 [f2 f3]]. cbn [top_support].
    unfold coherence_case, ends_ok. rewrite f1, f3, ea, eb. reflexivity.
Qed.

(* A unary coherence of the top cell of a disk: its support is the image of the top *)
Theorem unary_image n s : top_support (coh (disk (K:=K) (S n)) (disk_ty (S n)) s) = image_support (sub_tops s) [[S n + S n]].
Proof.
  change (disk_ty (K:=K) (S n)) with (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))). cbn [top_support].
  destruct n as [|m]; [now rewrite disk_top_chain|].
  change (disk_ty (K:=K) (S m)) with (arr (disk_ty (K:=K) m) (var (m + m)) (var (S (m + m)))) at 1. cbv iota.
  change (arr (disk_ty (K:=K) m) (var (m + m)) (var (S (m + m)))) with (disk_ty (K:=K) (S m)). rewrite ends_differ.
  now rewrite disk_top_chain.
Qed.
Corollary unary_sim n A s : sim A (disk_ty (S n)) -> top_support (coh (disk (K:=K) (S n)) A s) = image_support (sub_tops s) [[S n + S n]].
Proof. intros h. rewrite (coh_top_sim _ _ _ s h). apply unary_image. Qed.
(* The disk with a type like that of its top cell: the side condition holds *)
Theorem disk_side_sim n B t u : sim (arr B t u) (disk_ty (S n)) -> gray_side (disk (K:=K) (S n)) B t u = true.
Proof.
  intros h. pose proof (disk_top_side (K:=K) n) as d.
  change (disk_ty (K:=K) (S n)) with (arr (disk_ty (K:=K) n) (var (n + n)) (var (S (n + n)))) in h.
  destruct n as [|m].
  - destruct B; cbn [sim disk_ty] in h; [|contradiction]. destruct h as [-> ->]. exact d.
  - change (disk_ty (K:=K) (S m)) with (arr (disk_ty (K:=K) m) (var (m + m)) (var (S (m + m)))) in h, d.
    destruct B as [|C a b]; cbn [sim] in h; [contradiction|]. destruct h as [h [et eu]].
    rewrite (gray_side_sim _ _ _ _ _ _ _ t (var (S m + S m)) u (var (S (S m + S m))) h et eu). exact d.
Qed.

End Side.
