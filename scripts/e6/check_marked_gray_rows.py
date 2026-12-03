"""Check the Gray support test against signed tableau inversion on disk tensors."""

from collections import Counter
from itertools import combinations, product

from interchange_pasting_minimum import globe, gray_layers


def check_tensor(degrees, pieces):
    factors = [globe(d, p) for d, p in zip(degrees, pieces)]
    basis = list(product(*factors))
    words = [tuple((i, b) for i, b in enumerate(atom) if b[0]) for atom in basis]
    letters = sorted({b for word in words for b in word})
    cells = [cell for k, layer in enumerate(gray_layers(*factors)) if k for cell in layer]

    def image(mask):
        return Counter(w for i, w in enumerate(words) if mask & (1 << i))

    def differential(chain):
        boundary = Counter()
        for word, multiplicity in chain.items():
            sign = 1
            for pos, (slot, b) in enumerate(word):
                for face, coefficient in factors[slot][b].items():
                    replacement = ((slot, face),) if face[0] else ()
                    boundary[word[:pos] + replacement + word[pos + 1:]] += (
                        sign * multiplicity * coefficient)
                sign *= (-1) ** b[0]
        return {w: n for w, n in boundary.items() if n}

    rows = []
    for cell in cells:
        mask, duplicate = cell[-1]
        assert mask == duplicate
        top = image(mask)
        source, target = map(image, cell[-2])
        inverse = {w: -n for w, n in top.items()}
        boundary = dict(source)
        for w, n in target.items():
            boundary[w] = boundary.get(w, 0) - n
        assert differential(inverse) == {w: n for w, n in boundary.items() if n}
        assert all(n + inverse[w] == 0 for w, n in top.items())
        rows.append((mask, inverse))

    for size in range(len(letters) + 1):
        for chosen in combinations(letters, size):
            marked = set(chosen)
            bad = sum(1 << i for i, atom in enumerate(basis)
                      if not any((slot, b) in marked for slot, b in enumerate(atom)))
            for mask, inverse in rows:
                positive = all(n >= 0 or marked.intersection(w) for w, n in inverse.items())
                assert positive == (mask & bad == 0)
    return len(rows) * 2 ** len(letters)


if __name__ == "__main__":
    count = sum(check_tensor(degrees, pieces) for degrees, pieces in (
        ((1, 1), (2, 2)), ((2, 1), (2, 1)), ((2, 2), (1, 1)), ((3, 2), (1, 1))))
    print(f"Checked the signed inverse and support criterion in {count:,} marked tableaux.")
