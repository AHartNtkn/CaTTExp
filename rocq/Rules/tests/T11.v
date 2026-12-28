From CaTTExp Require Export T10.
Local Notation v := var.
Definition tests := both (fun o s => map (fun i => T (FC o s, lft (Sg First (arrow1 o s)) (gens (Sg First (arrow1 o s))) i)) (seq 10 6)).
