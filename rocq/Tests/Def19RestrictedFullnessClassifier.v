From CaTTExp.Tests Require Import OverStar.
From CaTTExp.Facts Require Import FullStarFillers.

Definition fullness_fillers :=
  full_star_fillers Cart Before (var fib_size) (vs 0 fib_size).

Definition filler_initial := tl (entries fullness_fillers).
