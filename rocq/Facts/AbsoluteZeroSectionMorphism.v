(* Form the directed components of the native level-zero endomorphism. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteZeroConeDirected
  AbsoluteZeroSectionArrow AbsoluteZeroGlue CompleteSubstitution ContractionReflexivityTyping SubstitutionJudgment TypedSubstitutionLaws SignatureContractionSubstitution SubstitutionInduction SignatureContextSubstitution MorphismContextSubstitution PlacesAmbientSyntax DirectedEndpointTransportLaws Presupposition ResultTypeFormation TermFormation EqualityTelescopeFormation RunSound UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Local Definition make_map_component W X x y z drop beta :=
  glue (H1 W X) [x;y;z] [(0,2,drop);(1,2,beta)] 0 1.

Local Definition map_component_triangle W X x y z drop beta :=
  let T := maps [v 0] (v 1) in
  let p := [star;star;T;T;T;eqT T (v 2) (v 4);eqT T (v 3) (v 4)] in
  let comp := make_map_component (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) in
  let extracted := glue (H1 (v 0) (v 1)) [v 2;v 3;v 4] [(0,1,comp);(0,2,v 5)] 1 2 in
  gencoh p (eqT (eqT T (v 3) (v 4)) extracted (v 6)) [W;X;x;y;z;drop;beta].

Local Opaque parallel_sg carried_arrow carried_arrow_long carried_prefix_drop cone_directed_transport
  directed_map_beta part_at glue zero_section_arrow reverse_map_equality move_unary_arrow
  directed_endpoint_transport_congruence.

Local Definition section_map_components side W X a b h p alpha :=
  let g := gap_at side in
  let l := thenm W W X h a in let r := thenm W W X h b in
  let beta := zero_section_second_boundary W X h a b p alpha in
  let P := parallel_sg g 1 X in let σ := [b;a;W] in
  let Q1 := part_at P σ 1 in let e1 := [h;W] in
  let ha := make_map_component W X (carried_ Q1 e1) l a (drop_ Q1 e1) alpha in
  let Q2 := part_at P σ 2 in let e2 := [ha;h;a;W] in
  let hb := make_map_component W X (carried_ Q2 e2) r b (drop_ Q2 e2) beta in
  let pa := map_component_triangle W X (carried_ Q1 e1) l a (drop_ Q1 e1) alpha in
  let pb := map_component_triangle W X (carried_ Q2 e2) r b (drop_ Q2 e2) beta in
  (ha,hb,pa,pb).

Local Definition section_arrow_parts (side : side) (W X a b z h p alpha zc : tm) :=
  let g := gap_at side in
  let '(ha,hb,pa,pb) := section_map_components side W X a b h p alpha in
  let l := thenm W W X h a in let r := thenm W W X h b in
  let beta := zero_section_second_boundary W X h a b p alpha in
  let alpha' := directed_map_beta g W W X a b a b h ha hb true in
  let beta' := directed_map_beta g W W X a b a b h ha hb false in
  let H := Hom (Some ([W],X)) g [(To,l,r)] in
  let pref := term (pre W h (Cel (view (unary_arrow g W X a b)) z)) in
  let carry := carried_arrow g W W X a b z a b h ha hb in
  let move := move_unary_arrow g W X a b l r alpha beta z in
  let move' := move_unary_arrow g W X a b l r alpha' beta' z in
  let aligned := directed_endpoint_transport_congruence Cocart side W X a b l r alpha' beta' alpha beta
    z z pa pb (reflT (unary_arrow g W X a b) z) in
  (H,carry,move',move,pref,
   cone_directed_transport side W W X a b z a b h ha hb,aligned,
   zero_section_arrow g W X h a b p alpha z zc).

Definition section_first_component side W X a b z h p alpha zc :=
  let '(H,carry,move',move,pref,to_move,aligned,last_step) :=
    section_arrow_parts side W X a b z h p alpha zc in
  glue H [carry;move';move;pref] [(0,1,to_move);(1,2,aligned);(2,3,last_step)] 0 3.

Definition section_second_component side W X a b z t h p alpha tc qz reused_carry reused_alignment reused_last :=
  let g := gap_at side in
  let '(ha,hb,_,_) := section_map_components side W X a b h p alpha in
  let '(H,carry,move',move,pref,to_move,aligned,last_step) :=
    section_arrow_parts side W X a b t h p alpha tc in
  let carry_t := carried_arrow_long g W W X a b z t a b z h ha hb qz in
  glue H [carry_t;carry;move';move;pref]
    [(0,1,carried_prefix_drop g W W X a b z t a b z h ha hb qz);
     (1,2,reused_carry);(2,3,reused_alignment);(3,4,reused_last)] 0 4.

Local Definition zero_section_morphism_args g :=
  let T := maps [v 0] (v 1) in
  let A := unary_arrow g (v 0) (v 1) (v 2) (v 3) in
  [star;star;T;T;A;A;maps [v 0] (v 0);eqT T (v 2) (v 3);
    eqT T (thenm (v 0) (v 0) (v 1) (v 6) (v 2)) (v 2);
    eqT A (v 4) (moved_native_identity g (v 0) (v 1) (v 2) (v 3) (v 7));
    eqT A (v 5) (moved_native_identity g (v 0) (v 1) (v 2) (v 3) (v 7))].


Definition abstract_model (side : side) : list tm := [v 5;v 6;v 7;v 8;v 10].
Definition abstract_morphism_ctx side :=
  let P := parallel_sg (gap_at side) 2 (v 9) in let σ := abstract_model side in
  mor_ctx P σ σ (one_mor Last (entries P) σ).

Definition source_context side := tel_ctx (zero_section_morphism_args (gap_at side)).
Definition lower_components side :=
  let '(ha,hb,_,_) := section_map_components side (v 10) (v 9) (v 8) (v 7) (v 4) (v 3) (v 2) in
  [hb;ha;v 4].
Definition first_component side :=
  section_first_component side (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 3) (v 2) (v 1).
Definition swap_arrows := [v 2;v 1;v 3;v 4;v 5;v 7;v 6;v 8;v 9;v 10;v 11].

Definition second_reused_paths side :=
  let '(_,_,_,_,_,carry,alignment,last_step) :=
    section_arrow_parts side (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 3) (v 2) (v 1) in
  let ρ := at_ swap_arrows in
  (sub ρ carry,sub ρ alignment,sub ρ last_step).

Definition second_component_open side :=
  let '(carry,alignment,last_step) := second_reused_paths side in
  section_second_component side (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 1) (v 0)
    carry alignment last_step.

Definition first_component_type side :=
  (nth 1 (abstract_morphism_ctx side) star)[^ lower_components side].
Definition second_component_frame side :=
  first_component_type side :: source_context side.
Definition second_component_type side :=
  let P := parallel_sg (gap_at side) 2 (v 10) in let σ := [v 6;v 7;v 8;v 9;v 11] in
  let '(ha,hb,_,_) := section_map_components side (v 11) (v 10) (v 9) (v 8) (v 5) (v 4) (v 3) in
  (hd star (mor_ctx P σ σ (one_mor Last (entries P) σ)))[^ [v 0;hb;ha;v 5]].

Definition first_paths side :=
  let '(H,carry,move',move,pref,to_move,aligned,last_step) :=
    section_arrow_parts side (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 3) (v 2) (v 1) in
  (j_tm (source_context side) to_move (eq_ H carry move'),
   j_tm (source_context side) aligned (eq_ H move' move),
   j_tm (source_context side) last_step (eq_ H move pref)).

Definition second_paths side :=
  let g := gap_at side in
  let C := second_component_frame side in
  let '(ha,hb,_,_) := section_map_components side (v 11) (v 10) (v 9) (v 8) (v 5) (v 4) (v 3) in
  let '(H,carry,move',move,pref,to_move,aligned,last_step) :=
    section_arrow_parts side (v 11) (v 10) (v 9) (v 8) (v 6) (v 5) (v 4) (v 3) (v 1) in
  let carry_t := carried_arrow_long g (v 11) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
    (v 9) (v 8) (v 7) (v 5) ha hb (v 0) in
  let '(to_move,aligned,last_step) := second_reused_paths side in
  (j_tm C (carried_prefix_drop g (v 11) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6)
      (v 9) (v 8) (v 7) (v 5) ha hb (v 0)) (eq_ H carry_t carry),
   j_tm C to_move (eq_ H carry move'),
   j_tm C aligned (eq_ H move' move),
   j_tm C last_step (eq_ H move pref)).

Definition second_component_plug side qz :=
  qz :: ids (length (source_context side)).
Local Definition second_component side :=
  sub (at_ (second_component_plug side (first_component side))) (second_component_open side).
Definition all_components side :=
  second_component side :: first_component side :: lower_components side.

Definition zero_section_native_morphism side W X a b z t h p alpha zc tc :=
  sub_args (at_ [tc;zc;alpha;p;h;t;z;b;a;X;W]) (all_components side).
