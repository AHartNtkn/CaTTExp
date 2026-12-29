#!/bin/bash
# sharing.sh FILE: puts a memory into the traversals and the equality tests of FILE, the extracted kernel (see share.ml). Without it
# the program copies the equal parts of a term, and the terms of the slow tests do not fit into the memory of the machine.
# 1. tr_ty and the others: the result for a part of a term is computed once.
# 2. eqty and the others: two terms are equal if they have the same number.
# 3. 1_σ is computed once for each σ.
# 4. The memory of a weakening by m is kept for the next one by m.
# 5. The signature checks record is built once for the most recent side budget.
sed -E -i "$1" -f - <<'EOF'
s/^let (tr_(ty|tm|tel|sg|entry|value|fam)) at_var up =$/let \1 at_var up = Share.traversal at_var up (fun table at_var up ->/
s/^  in (tr_(ty|tm|tel|sg|entry|value|fam)0)$/  in \1)/
s/^  (let rec|and) tr_(ty|tm|tel|sg|entry|value|fam)0 f( [a-z0-9]+)? = ?(function)?$/  \1 tr_\20 f x = Share.memo table "\2" f x tr_\21\n  and tr_\21 f\3 = \4/
s/^  and tr_(motive|motive_value) f = function$/  and tr_\1 f x = Share.memo table "\1" f x tr_\11\n  and tr_\11 f = function/
s/^(let rec|and) eq(ty|tm) ([^ ]+) ([^ ]+) =$/\1 eq\2 x y = Share.equal_in Share.order_\2 x y\nand eq\2_ \3 \4 =/
s/^(let rec|and) (eqtel|eqsg|eqentry|eqvalue|eqfam|eq_motive|eq_motive_value) ([^ ]+) ([^ ]+) =$/\1 \2 x y = Share.equal x y\nand \2_ \3 \4 =/
s/^let rec one_mor d es ([^ ]+) =/let rec one_mor d es s = Share.recall "one_mor" (d, es, s) (fun () -> one_mor_ d es s)\nand one_mor_ d es \1 =/
/^let (wk|wk_ty|wk_sg|wk_value) m =$/{s/m =$/m x = Share.shift m;/;n;s/$/ x/}
/^let cov_b n =$/i\
let checks_at =\
  let previous_signature_checks = ref None in\
  fun fuel ->\
    match !previous_signature_checks with\
    | Some (budget, checks) when budget = fuel -> checks\
    | _ ->\
        let checks = checks_at fuel in\
        previous_signature_checks := Some (fuel, checks);\
        checks\

EOF
# 7 traversals with 9 parts each, 9 tests of equality, one_mor and 4 weakenings.
[ "$(grep -c 'Share\.' "$1")" = 84 ] || { echo "sharing.sh does not fit the extracted program $1"; exit 1; }

[ "$(grep -c '^  let previous_signature_checks = ref None in$' "$1")" = 1 ] || { echo "signature budget sharing does not fit $1"; exit 1; }
