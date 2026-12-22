"""Whiskers around the new cell in cells between modifications, at depths 2 to 4 (review brep-higher-forms).

Directed faces exist only for disks of dimension k <= 2 (whiskers.py).  There, every whisker
around the new cell (M'_h, then N'_h, ...) must have a cell of the top depth, and some of these
are Gray cells e.N_y or N_x.e, not components N_e.
Run: python3 -B depth_whiskers.py
"""
from whiskers import Hom, good, signs


def main():
    for lax in (True, False):
        for r in (2, 3, 4):
            *_, (_, alive) = signs(1, r, lax)
            nests, kinds = 0, set()
            for a in alive:
                for p in (0, 1):
                    faces = good(Hom(p, r, a), ('R', (p, 0), (r, 0)))
                    for s in (0, 1):
                        ways = [w for f in faces for w in f.get(('R', (p, 0), (r - 1, s)), ())]
                        assert ways
                        nests += len(ways)
                        kinds |= {(b[0], b[2][0]) for w in ways for level in w for b in level}
            assert all(q == r for _, q in kinds)
            print('lax  ' if lax else 'oplax', f'depth {r}, k <= 2: {len(alive)} sign choices, {nests} nests; '
                  f'whiskers below the top cut: {sorted(t for t, _ in kinds)}, all of depth {r}')


if __name__ == '__main__':
    main()
