(* Input vertices keep their labels under the two-place shift of a larger disk. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import KernelPieces SimultaneousWhiskTemplate SimultaneousWhiskValueImages.
Import ListNotations.

Local Lemma rename_edge_labels name next o k rho Gs :
  (forall j, o <= j < o+k -> rho (name j) = next j) ->
  generator_children (map (fun j => Edge (name j)) (seq o k)) Gs ->
  generator_children (map (fun j => Edge (next j)) (seq o k)) (map (rename_generator rho) Gs).
Proof.
  revert o Gs. induction k as [|k IH]; intros o Gs shifted labels.
  - inversion labels; subst. constructor.
  - cbn [seq map] in labels |- *. inversion labels as [|? G ? tail label rest]; subst.
    inversion label; subst. cbn [map rename_generator].
    constructor.
    + rewrite shifted by lia. constructor.
    + apply IH; [intros; apply shifted; lia|exact rest].
Qed.

Lemma rename_plug_forest_labels name next o m i k ps rho Gs :
  length ps <= k ->
  (forall j, i <= j < i+k -> rho (name j) = next j) ->
  (forall j, o <= j < o+plug_object_count ps -> rho (name j) = next j) ->
  (forall j, m <= j < m+plug_vertex_count ps -> rho (name j) = next j) ->
  generator_children (plug_forest name o m i k ps) Gs ->
  generator_children (plug_forest next o m i k ps) (map (rename_generator rho) Gs).
Proof.
  revert o m i k Gs. induction ps as [|[[Ws f]|] ps IH]; intros o m i [|k] Gs width inputs objects maps labels;
    cbn [plug_forest] in labels |- *; try (cbn [length] in width; lia).
  - inversion labels; subst. constructor.
  - exact (rename_edge_labels name next i (S k) rho Gs inputs labels).
  - inversion labels as [|? G ? tail label rest]; subst.
    inversion label as [|? ? ? ? c children belongs bound]; subst.
    destruct belongs as [<-|[]]. cbn [map rename_generator].
    constructor.
    + rewrite maps by (cbn [plug_vertex_count]; lia).
      constructor; [now left|].
      apply (rename_edge_labels name next o (length Ws) rho children); [|exact bound].
      intros j in_Ws. apply objects. cbn [plug_object_count]. lia.
    + apply IH; [cbn [length] in width; lia| | | |exact rest].
      * intros j inside. apply inputs. lia.
      * intros j inside. apply objects. cbn [plug_object_count]. lia.
      * intros j inside. apply maps. cbn [plug_vertex_count]. lia.
  - inversion labels as [|? G ? tail label rest]; subst.
    inversion label; subst. cbn [map rename_generator].
    constructor.
    + rewrite inputs by lia. constructor.
    + apply IH; [cbn [length] in width; lia| |exact objects|exact maps|exact rest].
      intros j inside. apply inputs. lia.
Qed.
