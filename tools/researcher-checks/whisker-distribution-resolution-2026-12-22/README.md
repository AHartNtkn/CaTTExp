# Finite check for the whisker-distribution resolution (S65)

`python3 drops.py [limit]` (default limit 6 on letters × symbols, about 15 seconds).

For each action word h and list p it builds the poset Ref(h, p) of refinements, the part D(h, p) in which a letter of h has passed a piece of p, and checks that D(h, p) is contractible (it reduces to a point by removing beat points; otherwise the script computes homology mod 2). It also checks that the weight Φ never increases under refinement. See `notes/whisker-distribution-resolution.md` §4, Lemmas 4 and 7. The simplicial structure, the charts and the comparison with the operad are not checked by machine.
