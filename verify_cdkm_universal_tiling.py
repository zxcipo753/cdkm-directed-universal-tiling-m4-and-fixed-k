"""Exact finite checks for Universal Tournament Tilings in Directed Graphs.

Run with Python 3.8 or later. Multiplicity matrices represent missing arcs.
In directed masks, bit n*i+j represents the arc from i to j. A cut mask
in the bisection test instead indexes the list of all balanced cuts.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def pop(x):
    # Use the binary representation for compatibility with Python 3.8.
    return bin(x).count("1")


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def pairs(n):
    return tuple(combinations(range(n), 2))


def blank(n):
    return [[0] * n for _ in range(n)]


def matrix(n, edges):
    a = blank(n)
    for i, j, w in edges:
        if i > j:
            i, j = j, i
        require(0 <= i < j < n and 1 <= w <= 2 and not a[i][j], "invalid edge")
        a[i][j] = a[j][i] = w
    return a


def valid(g, k, m):
    n = k * m
    return (
        len(g) == n
        and all(len(row) == n for row in g)
        and all(g[i][i] == 0 and sum(g[i]) <= 2 * k - 1 for i in range(n))
        and all(
            g[i][j] == g[j][i] and g[i][j] in (0, 1, 2) for i, j in combinations(range(n), 2)
        )
    )


def linear(g, vertices):
    # An ordinary graph of maximum degree at most two is a linear forest
    # precisely when each edge joins two previously distinct components.
    roots = {v: v for v in vertices}
    degrees = {v: 0 for v in vertices}
    for x, y in combinations(vertices, 2):
        if g[x][y] == 0:
            continue
        if g[x][y] != 1:
            return False
        degrees[x] += 1
        degrees[y] += 1
        if max(degrees[x], degrees[y]) > 2:
            return False
        while roots[x] != x:
            x = roots[x]
        while roots[y] != y:
            y = roots[y]
        if x == y:
            return False
        roots[x] = y
    return True


def near_matching(a, subset):
    """All edges single, degree at most two, at most one degree-two vertex."""
    centers = 0
    for u in subset:
        row = [a[u][v] for v in subset]
        if max(row) > 1 or sum(row) > 2:
            return False
        centers += sum(row) == 2
    return centers <= 1


def works(g, blocks, m=4):
    return sorted(v for block in blocks for v in block) == list(range(len(g))) and all(
        len(block) == m and linear(g, block) for block in blocks
    )


def direct(g, m, accept=linear):
    """Exhaustive exact cover, choosing the block of the first unused vertex."""

    def solve(rest):
        if not rest:
            return ()
        for part in combinations(rest[1:], m - 1):
            block = (rest[0],) + part
            if accept(g, block):
                tail = solve(tuple(i for i in rest[1:] if i not in part))
                if tail is not None:
                    return (block,) + tail
        return None

    return solve(tuple(range(len(g))))


# Tournament containment and compulsory directions.


def hypotheses(n, k, arcs):
    if k < 1 or n < 1 or n % k or n // k == 3:
        return False
    if len(arcs) != len(set(arcs)):
        return False
    deg = [0] * n
    for u, v in arcs:
        if not (0 <= u < n and 0 <= v < n and u != v):
            return False
        deg[u] += 1
        deg[v] += 1
    return min(deg) >= 2 * n - 2 * k - 1


def arc(i, j, n):
    return 1 << (n * i + j)


def code(s, n):
    return sum(arc(int(p[0]), int(p[1]), n) for p in s.split())


def arc_mask(n, arcs):
    return sum(arc(u, v, n) for u, v in arcs)


@lru_cache(None)
def tournament_orbits(n):
    seen = set()
    result = []
    ps = pairs(n)
    for t in product(*[(p, p[::-1]) for p in ps]):
        if arc_mask(n, t) not in seen:
            orbit = {arc_mask(n, ((p[u], p[v]) for u, v in t)) for p in permutations(range(n))}
            seen.update(orbit)
            result.append(tuple(sorted(orbit)))
    return tuple(result)


def universal(n, graph):
    return all(any((t & graph) == t for t in orbit) for orbit in tournament_orbits(n))


FORBIDDEN = {
    1: (),
    2: (),
    3: ("01 02", "02 12", "01 12 20"),
    4: (
        "01 02 03",
        "02 03 10",
        "02 03 12 13",
        "03 10 20",
        "01 12 20",
        "03 13 20 21",
        "03 13 23",
        "02 13 21 30",
    ),
    5: (
        "01 02 03",
        "02 03 12 13",
        "02 04 12 13",
        "03 04 10 20",
        "01 12 20",
        "03 04 12 20",
        "03 13 23",
        "03 04 14 23",
        "02 04 10 14 23",
        "04 12 13 20 30",
        "01 14 20 30",
        "02 13 21 30",
        "04 10 13 21 30",
        "04 10 14 23 30",
        "04 12 14 23 30",
        "01 02 14 24 30",
        "02 14 23 31 40",
    ),
}


def orientation_census(n):
    pairs = list(combinations(range(n), 2))
    directions = [(arc(i, j, n), arc(j, i, n)) for i, j in pairs]
    places = list(permutations(range(n)))
    indices = [(i, j) for i in range(n) for j in range(n) if i != j]

    def orbit(w):
        edges = [(i, j) for i, j in indices if w & arc(i, j, n)]
        return {sum(arc(p[i], p[j], n) for i, j in edges) for p in places}

    orbits = tournament_orbits(n)
    tournaments = {t for copies in orbits for t in copies}
    patterns = {sum(x) for x in product(*[(0,) + row for row in directions])}
    require(
        len(tournaments) == sum(map(len, orbits)) == 2 ** len(pairs)
        and len(patterns) == 3 ** len(pairs),
        "orbit coverage or disjointness",
    )
    good = patterns.copy()
    classes = len(orbits)
    for copies in orbits:
        require(orbit(copies[0]) == set(copies), "incomplete tournament orbit")
        subs = {0}
        for w in copies:
            s = w
            while s:
                subs.add(s)
                s = (s - 1) & w
        good.intersection_update(subs)

    minimal = set()
    for w in patterns - good:
        if all((w ^ arc(i, j, n)) in good for i, j in indices if w & arc(i, j, n)):
            minimal.add(w)
    labels = {min(orbit(w)) for w in minimal}
    require(labels == {code(t, n) for t in FORBIDDEN[n]}, "forbidden table")
    # Reconstruct the bad family independently by extending the listed copies.
    excluded = set()
    for t in FORBIDDEN[n]:
        for base in orbit(code(t, n)):
            free = [(0, x, y) for x, y in directions if not (base & (x | y))]
            excluded.update(base | sum(row) for row in product(*free))
    require(excluded == patterns - good, "forbidden patterns give the wrong closure")
    stats = (classes, len(good), len(minimal), len(labels))
    require(
        stats
        == ((1, 1, 0, 0), (1, 3, 0, 0), (2, 13, 8, 3), (4, 217, 64, 8), (12, 4881, 1014, 17))[
            n - 1
        ],
        "census size",
    )
    print(
        "Order", n, "tournament types, permitted masks, minimal obstructions, types:", *stats
    )
    return good


def check_path_table():
    tournaments = (
        "01 02 03 12 13 23",
        "01 02 03 12 23 31",
        "10 20 30 12 23 31",
        "01 12 23 30 02 13",
    )
    rows = (
        "0123 0123 1230 0123",
        "0132 1230 1203 0132",
        "0213 1203 1023 0213",
        "0321 0132 1032 1203",
        "1023 1023 0123 1023",
        "1032 1032 1302 3120",
        "2103 1302 1320 0312",
        "3210 1320 0132 0321",
    )
    for signs, row in zip(product("+-", repeat=3), rows):
        require(len(row.split()) == 4, "path table width")
        for p, edges in zip(row.split(), tournaments):
            require(sorted(p) == list("0123"), "path is not spanning")
            for i, c in enumerate(signs):
                uv = p[i : i + 2]
                require(
                    (uv if c == "+" else uv[::-1]) in edges.split(), "wrong arc in path table"
                )


def criterion_tests(allowed):
    tested = comparisons = 0
    hist = []
    for n in (1, 2, 3, 4):
        arcs = list(permutations(range(n), 2))
        count = 0
        for raw in range(1 << len(arcs)):
            graph = arc_mask(n, (arcs[i] for i in bits(raw)))
            comp = [(u, v) for i, (u, v) in enumerate(arcs) if not raw >> i & 1]
            pat = arc_mask(n, ((v, u) for u, v in comp))
            # Reversal permutes tournament types, so universality alone cannot test it.
            for orbit in tournament_orbits(n):
                host_contains = any((t & graph) == t for t in orbit)
                pattern_fits = any((t & pat) == pat for t in orbit)
                require(host_contains == pattern_fits, "Lemma 6 for a fixed tournament")
                comparisons += 1
            tested += 1
            answer = universal(n, graph)
            contains = all(
                any(t & pat == pat for t in orbit) for orbit in tournament_orbits(n)
            )
            require(
                answer == contains == (pat in allowed[n]),
                "compulsory pattern is not equivalent",
            )
            a = [[0] * n for _ in range(n)]
            for u, v in comp:
                a[u][v] += 1
                a[v][u] += 1
            if n != 3 and near_matching(a, range(n)):
                require(answer, "path and matching")
            if n == 4:
                require(
                    hypotheses(4, 1, [arcs[i] for i in bits(raw)]) == (max(map(sum, a)) <= 1),
                    "complement degree",
                )
            count += answer
        hist.append(count)
    require(hist == [1, 3, 13, 217], "small universal counts")

    require(tested == 4165, "directed coverage")
    require(comparisons == 16517, "fixed tournament coverage")
    print("Labeled digraphs:", tested, "universal counts:", *hist)
    print("Lemma 6 fixed tournament comparisons:", comparisons)


def weighted_tests(allowed):
    for n, expected in ((4, 34), (5, 146)):
        ps = pairs(n)
        count = 0
        for row in product(range(3), repeat=len(ps)):
            g = matrix(n, ((i, j, w) for (i, j), w in zip(ps, row) if w))
            choices = []
            for (i, j), w in zip(ps, row):
                x, y = arc(i, j, n), arc(j, i, n)
                choices.append(((0,), (x, y), (x | y,))[w])
            uniform = all(sum(selected) in allowed[n] for selected in product(*choices))
            require(
                uniform == (linear(g, range(n)) and sum(row) < 4),
                "orientation-independent criterion",
            )
            count += int(uniform)
            if n == 4 and not uniform:
                # Force the necessary multiplicities in the two completion cases.
                dx, dy = g[2][0] + g[2][1], g[3][0] + g[3][1]
                if g[0][1] == 0 and dx <= 1 and dy <= 1:
                    require(g[2][3] >= 2 - dy, "independent prescribed pair")
                if g[0][1] == 1 and dx == 0 and dy <= 1:
                    require(g[2][3] == 2, "single prescribed edge")
        print("Order", n, "weighted sets:", 3 ** len(ps), "robust:", count)
        require(count == expected, "robust forest count")


def triple_tests():
    def transitive(triple, mask):
        i, j, k = triple
        return not (
            bool(mask & arc(i, j, 6)) == bool(mask & arc(j, k, 6)) == bool(mask & arc(k, i, 6))
        )

    splits = [
        ((0,) + t, tuple(i for i in range(1, 6) if i not in t))
        for t in combinations(range(1, 6), 2)
    ]
    choices = [(arc(i, j, 6), arc(j, i, 6)) for i, j in combinations(range(6), 2)]
    for edges in product(*choices):
        m = sum(edges)
        require(
            any(transitive(a, m) and transitive(b, m) for a, b in splits),
            "six-vertex tournament without two transitive triples",
        )
    print("six-vertex tournament split:", 2**15)


# Cuts, completion of the last tile and the recursive algorithm.


def critical_sets(g, side):
    a, r = divmod(len(side), 4)
    high = []
    for v in side:
        d = sum(g[v][w] for w in side)
        require(d <= 2 * a - int(r < 2), "cut degree bound")
        if d == 2 * a:
            high.append(v)
    sets = []
    for size in range(len(high) + 1):
        for t in combinations(high, size):
            if any(g[x][y] for x, y in combinations(t, 2)):
                continue
            if any(v not in t and all(g[v][u] == 0 for u in t) for v in high):
                continue
            require(len(t) <= r, "critical set exceeds remainder")
            sets.append(t)
    require(sets, "no maximal independent set")
    return sets


def mixed_pair(g, x, y, u, v):
    for side, p, q in ((x, u, v), (y, v, u)):
        limit = 4 * (len(side) // 4) + 1
        d = [g[p][z] + g[q][z] for z in side if z != p]
        require(
            sum(d) == sum(g[p][z] + g[q][z] for z in side) - g[p][q],
            "count the crossing edge once on each side",
        )
        require(
            sum(d) <= limit - g[p][q] and min(d) <= 1 - g[p][q],
            "mixed critical pair candidate",
        )


def brute_cuts(g):
    """Evaluate every cut up to interchange. Update crossing weight by one vertex."""
    n = len(g)
    deg = [sum(row) for row in g]
    crossing = [0] * (1 << (n - 1))
    sizes = [0] * len(crossing)
    best = -n * n
    masks = []
    for s in range(1, len(crossing)):
        t = s & (s - 1)
        v = (s ^ t).bit_length() - 1
        weight = crossing[t] + deg[v]
        u = t
        while u:
            b = u & -u
            weight -= 2 * g[v][b.bit_length() - 1]
            u ^= b
        crossing[s] = weight
        sizes[s] = sizes[t] + 1
        score = 2 * weight - sizes[s] * (n - sizes[s])
        if score > best:
            best = score
            masks = []
        if score == best:
            masks.append(s)
    require(best >= 0, "maximizing cut below zero")
    opts = []
    for s in masks:
        x = tuple(v for v in range(n) if (s >> v) & 1)
        y = tuple(v for v in range(n) if not ((s >> v) & 1))
        require(min(len(x), len(y)) >= 2, "singleton maximizing cut")
        if len(x) % 4 == 1:
            x, y = y, x
        opts.append((x, y))
    three = [(x, y) for x, y in opts if len(x) % 4 == 3]
    if three:
        target = min(len(x) for x, y in three)
        return [(x, y) for x, y in three if len(x) == target]
    return opts


def cut_check(g, stats):
    # Check every maximizing cut surviving the tie rule, and every choice
    # of the two maximal critical sets. Search for the finishing block
    # directly, without imposing the proof's particular selection method.
    for x, y in brute_cuts(g):
        a, r = divmod(len(x), 4)
        b, s = divmod(len(y), 4)
        txs, tys = critical_sets(g, x), critical_sets(g, y)
        for tx in txs:
            for ty in tys:
                stats[r] += 1
                prescribed = tx + ty
                if r == 2:
                    require(
                        all(sum(g[v][u] for u in prescribed) <= 1 for v in prescribed),
                        "critical cross matching",
                    )
                    if len(tx) == len(ty) == 1:
                        mixed_pair(g, x, y, tx[0], ty[0])
                if r == 0:
                    require(s == 0 and not prescribed, "exact split")
                    continue
                require(r + s == 4, "remainder arithmetic")
                extra_x = [v for v in x if v not in tx]
                extra_y = [v for v in y if v not in ty]
                block = next(
                    (
                        prescribed + p + q
                        for p in combinations(extra_x, r - len(tx))
                        for q in combinations(extra_y, s - len(ty))
                        if linear(g, prescribed + p + q)
                    ),
                    None,
                )
                require(block is not None, "no admissible last block")
                for side, h in ((x, a), (y, b)):
                    rem = [v for v in side if v not in block]
                    require(
                        len(rem) == 4 * h
                        and all(sum(g[v][w] for w in rem) < 2 * h for v in rem),
                        "residual induction hypothesis",
                    )


def circulants(k, m):
    n = k * m

    def rec(d, budget, row):
        if d > n // 2:
            yield [[row[min((j - i) % n, (i - j) % n)] for j in range(n)] for i in range(n)]
            return
        price = 1 if d * 2 == n else 2
        for w in range(min(2, budget // price) + 1):
            yield from rec(d + 1, budget - price * w, row + [w])

    yield from rec(1, 2 * k - 1, [0])


def saturated_samples(n, bound, count):
    # Fixed integer generator for reproducible pair orderings.
    seed = 1729
    for _ in range(count):
        pairs = list(combinations(range(n), 2)) * 2
        for i in range(len(pairs) - 1, 0, -1):
            seed = (1664525 * seed + 1013904223) % (1 << 32)
            j = seed % (i + 1)
            pairs[i], pairs[j] = pairs[j], pairs[i]
        g = blank(n)
        left = [bound] * n
        for i, j in pairs:
            if left[i] and left[j]:
                g[i][j] += 1
                g[j][i] += 1
                left[i] -= 1
                left[j] -= 1
        yield g


def construct(g, counts):
    """Local improvements for Theorem 1, returning the actual blocks."""
    n = len(g)
    if n == 0:
        return ()
    k = n // 4
    D = 2 * k - 1
    require(n % 4 == 0 and valid(g, k, 4), "invalid recursive input")
    if n == 4:
        return ((0, 1, 2, 3),)
    h = [row[:] for row in g]
    left = [D - sum(row) for row in h]
    for u, v in combinations(range(n), 2):
        q = min(left[u], left[v], 2 - h[u][v])
        left[u] -= q
        left[v] -= q
        h[u][v] += q
        h[v][u] += q
    x = next(
        (i, j) for i, j in combinations(range(n), 2) if left[i] == left[j] == h[i][j] == 0
    )
    prev = (-1, 0)
    while True:
        y = tuple(i for i in range(n) if i not in x)
        if len(x) % 4 == 1:
            x, y = y, x
        score = 2 * sum(h[u][v] for u in x for v in y) - len(x) * len(y)
        key = (score, -len(x) if len(x) % 4 == 3 else 0)
        require(
            key > prev and score >= 0 and min(len(x), len(y)) >= 2,
            "non-increasing cut trajectory",
        )
        prev = key
        sides = (x, y)
        inside = [0] * n
        bad = []
        for i, side in enumerate(sides):
            a, r = divmod(len(side), 4)
            for u in side:
                inside[u] = sum(h[u][v] for v in side)
                if inside[u] > 2 * a - int(r < 2):
                    bad.append((i, u))
        if bad:
            counts[0] += 1
            i, u = bad[0]
            x = tuple(v for v in sides[i] if v != u)
            continue
        if len(x) % 4 == 0:
            block = ()
            break
        fixed = []
        for side in sides:
            a, r = divmod(len(side), 4)
            t = []
            for u in side:
                if inside[u] == 2 * a and all(h[u][v] == 0 for v in t):
                    t.append(u)
            if len(t) > r:
                require(r in (2, 3), "unexpected critical excess")
                counts[r - 1] += 1
                x = tuple(v for v in side if v not in t[: r + 1])
                break
            fixed.append(tuple(t))
        if len(fixed) < 2:
            continue
        tx, ty = fixed
        if len(x) % 4 == 2:
            # Any double edge increases the cut by a swap. For a fork of
            # singles, exchange one leaf with its center, then move the other.
            doubles = [(u, v) for u in tx for v in ty if h[u][v] == 2]
            if doubles:
                counts[3] += 1
                u, v = doubles[0]
                x = tuple(sorted([z for z in x if z != u] + [v]))
                continue
            fork = next(
                (
                    (s, v, u, w)
                    for s, t, f in ((x, tx, ty), (y, ty, tx))
                    for v in f
                    for u, w in combinations(t, 2)
                    if h[u][v] and h[w][v]
                ),
                None,
            )
            if fork is not None:
                counts[4] += 1
                s, v, u, w = fork
                x = tuple(sorted([z for z in s if z != u and z != w] + [v]))
                continue
        t = tx + ty
        px = tuple(v for v in x if v not in tx)
        py = tuple(v for v in y if v not in ty)
        block = next(
            t + p + q
            for p in combinations(px, len(x) % 4 - len(tx))
            for q in combinations(py, len(y) % 4 - len(ty))
            if linear(h, t + p + q)
        )
        break
    result = (block,) if block else ()
    for side in (x, y):
        ids = [v for v in side if v not in block]
        sub = [[h[i][j] for j in ids] for i in ids]
        rec = construct(sub, counts)
        result += tuple(tuple(ids[v] for v in group) for group in rec)
    require(works(g, result), "wrong output of recursive algorithm")
    return result


def algorithm_checks(counts, cases):
    def test(g):
        result = construct(g, counts)
        require(works(g, result), "partition witness")

    for k in range(2, 13):
        n = 4 * k
        # Disconnected doubled cliques and a nearly extremal bipartite support.
        test(matrix(n, [(i, j, 2) for i, j in combinations(range(n), 2) if i // k == j // k]))
        test(
            matrix(
                n, [(i, j, 1) for i in range(2 * k - 1) for j in range(2 * k - 1, 4 * k - 2)]
            )
        )
        cases += 2
        for g in saturated_samples(n, 2 * k - 1, 16):
            test(g)
            cases += 1
    require(cases == 385, "recursive sample size")
    print("recursive construction:", cases, "graphs, move counts:", *counts)
    require(counts == [6161, 25, 1, 14, 11], "local move coverage")
    padded = 0
    for k in range(1, 8):
        for n in range(4 * k + 1):
            original = next(saturated_samples(n, 2 * k - 1, 1))
            g = blank(4 * k)
            for i in range(n):
                g[i][:n] = original[i]
            for i, j in combinations(range(n, 4 * k), 2):
                if (i - n) // k == (j - n) // k:
                    g[i][j] = g[j][i] = 2
            groups = [tuple(v for v in t if v < n) for t in construct(g, counts)]
            sizes = list(map(len, groups))
            require(
                len(groups) == k
                and max(sizes) - min(sizes) <= 1
                and sorted(v for t in groups for v in t) == list(range(n))
                and all(linear(original, t) for t in groups),
                "equitable padding",
            )
            padded += 1
    require(padded == 119, "padding sample size")
    print("equitable padding checks:", padded)


def remainder_tests():
    for a, b in product(range(81), repeat=2):
        k = a + b + 1
        D = 2 * k - 1
        if b:
            require(3 * (2 * b + 1) < 2 * (4 * b + 1), "three prescribed vertices")
            require(2 * b + 1 < 4 * b + 1, "one nonneighbor")
            require(6 * b + 1 > D or 4 * a + 4 > D, "singleton obstruction")
            require(6 * b + 2 < 2 * (4 * b + 1), "prescribed side")
        if b > 2 * a:
            require(2 * D + 2 * b < 2 * (4 * b + 1), "large second side")
        else:
            require(2 * a + D < 2 * (4 * a + 1), "mixed pair")
        if a <= b:
            require(2 * b + D < 2 * (4 * b + 1), "mixed pair reverse")
        for r in range(4):
            N = 4 * a + r
            if N >= 2:
                prohibited = 2 * a + int(r >= 2)
                for u in (1, 2, 3, 4, 5):
                    l = 2 * (2 * prohibited - D) - (2 * N - 4 * k - u)
                    require(
                        l == 4 * (prohibited - 2 * a) + 2 - 2 * r + u and l > 0, "cut algebra"
                    )
    print("remainder inequalities checked for 0 <= a,b <= 80")


def saturated(g, k, m):
    require(valid(g, k, m), "invalid generated graph")
    low = [i for i, r in enumerate(g) if sum(r) < 2 * k - 1]
    require(all(g[x][y] == 2 for x, y in combinations(low, 2)), "graph is not saturated")


# One generator feeds balanced bisections, direct tilings and cut tests.
# At each stage, remaining vertices are grouped by original degree and
# identical columns on all completed rows. Permute within a group to list
# the next weights in order 2,1,0, then refine that group by the new row.
@lru_cache(None)
def extensions(groups, need):
    if not groups:
        return (((), ()),) if need == 0 else ()
    (g, d), rest = groups[0], groups[1:]
    result = []
    for two in range((min(g, need // 2) if d >= 2 else 0) + 1):
        for one in range((min(g - two, need - 2 * two) if d else 0) + 1):
            zero = g - two - one
            split = tuple((q, r) for q, r in ((two, d - 2), (one, d - 1), (zero, d)) if q)
            row = (2,) * two + (1,) * one + (0,) * zero
            for tail, new in extensions(rest, need - 2 * two - one):
                result.append((row + tail, split + new))
    return tuple(result)


def generate(groups, start=0, edges=()):
    if not groups:
        yield edges
        return
    (num, degree), rest = groups[0], groups[1:]
    if num > 1:
        rest = ((num - 1, degree),) + rest
    for row, child in extensions(rest, degree):
        extra = tuple((start, start + j, weight) for j, weight in enumerate(row, 1) if weight)
        yield from generate(child, start + 1, edges + extra)


def maximal_subcubic(n):
    # With no possible edge addition, unsaturated vertices are pairwise
    # doubly adjacent. There are at most two. The deficit is even.
    yield from generate(((n, 3),))
    yield from generate(((1, 1), (n - 1, 3)))
    yield from generate(((n - 2, 3),), 2, ((0, 1, 2),))


def cut_table(n):
    cuts = [1 + sum(1 << x for x in c) for c in combinations(range(1, n), n // 2 - 1)]
    full = (1 << len(cuts)) - 1
    masks = [sum(1 << i for i, c in enumerate(cuts) if c >> j & 1) for j in range(n)]
    same = [[full ^ u ^ v for v in masks] for u in masks]
    return cuts, full, masks, same


def bisections(n, edges, table):
    """Return masks for all legal cuts, cuts without paths and cuts with at most one.

    Each bit represents one bisection up to exchanging the two colors.
    A center has at least two incident single edges inside its own class.
    Forbid internal double edges, degree three and two centers of one color.
    """
    _, full, masks, same = table
    ok = full
    nbr = [[] for _ in range(n)]
    for i, j, w in edges:
        if w == 2:
            ok &= ~same[i][j]
        else:
            nbr[i].append(same[i][j])
            nbr[j].append(same[i][j])
    black = white = 0
    for i, flags in enumerate(nbr):
        if len(flags) < 2:
            continue
        a, b = flags[:2]
        center = a & b
        if len(flags) == 3:
            c = flags[2]
            ok &= ~(center & c)
            center |= (a | b) & c
        new_b, new_w = center & masks[i], center & ~masks[i]
        ok &= ~((black & new_b) | (white & new_w))
        black |= new_b
        white |= new_w
    return ok, ok & ~(black | white), ok & ~(black & white)


def triple_matching(g, t):
    return sum(g[i][j] for i, j in combinations(t, 2)) <= 1


def bisection_tests(stats, counts):
    recursive = 0
    for n, expected in zip((4, 6, 8, 10, 12), (3, 22, 187, 1953, 23675)):
        table = cut_table(n)
        count = need_path = need_two = 0
        for edges in maximal_subcubic(n):
            a = matrix(n, edges)
            degrees = sorted(map(sum, a))
            require(
                degrees in ([3] * n, [1] + [3] * (n - 1), [2, 2] + [3] * (n - 2)),
                "subcubic generator degree",
            )
            if n in (6, 8, 10):
                m = n // 2
                saturated(a, 2, m)
                if n == 8:
                    cut_check(a, stats)
                    require(works(a, construct(a, counts)), "recursive bisection")
                    recursive += 1
                    accept = linear
                elif n == 6:
                    accept = triple_matching
                else:
                    accept = near_matching
                sol = direct(a, m, accept)
                require(
                    sol is not None and works(a, sol, m) and all(accept(a, t) for t in sol),
                    "two-block search",
                )
            ok, strict, single = bisections(n, edges, table)
            require(ok, "missing path bisection")
            # Independent direct check of a witness for every generated graph.
            cut = table[0][(ok & -ok).bit_length() - 1]
            for c in (0, 1):
                side = [v for v in range(n) if cut >> v & 1 == c]
                require(
                    len(side) == n // 2 and near_matching(a, side), "invalid bisection witness"
                )
            if n <= 8:
                brute = 0
                for j, cut in enumerate(table[0]):
                    if all(
                        near_matching(a, [v for v in range(n) if cut >> v & 1 == c])
                        for c in (0, 1)
                    ):
                        brute |= 1 << j
                require(ok == brute, "bit-parallel cut predicate")
            count += 1
            need_path += not strict
            need_two += not single
        require(count == expected, "unexpected generation count")
        print(
            "Subcubic order",
            n,
            "generated",
            count,
            "need a path",
            need_path,
            "need both paths",
            need_two,
        )

    return recursive


def packing_checks():
    stats = [0] * 4
    counts = [0] * 5
    recursive = bisection_tests(stats, counts)
    total = 0
    for k, m in ((3, 4), (4, 4), (5, 4), (3, 5), (4, 5)):
        count = 0
        for g in circulants(k, m):
            require(valid(g, k, m), "circulant degree")
            sol = direct(g, m, linear if m == 4 else near_matching)
            require(sol is not None and works(g, sol, m), "circulant tiling")
            count += 1
        total += count
        print("all admissible circulant weight vectors, k,m =", k, m, ":", count)

    require(total == 2284, "circulant coverage")
    for k, m, number in ((3, 4, 300), (4, 4, 20), (3, 5, 80)):
        for g in saturated_samples(k * m, 2 * k - 1, number):
            saturated(g, k, m)
            if m == 4:
                cut_check(g, stats)
            sol = direct(g, m, linear if m == 4 else near_matching)
            require(sol is not None and works(g, sol, m), "sample partition")
        print("deterministic saturated samples, k,m =", k, m, ":", number)
    require(stats == [823, 0, 2083, 296], "missed a cut type")
    print(
        "cut and critical-set choices, residues 0+0, 2+2, 3+1:", stats[0], stats[2], stats[3]
    )

    algorithm_checks(counts, recursive)


# Local forest colorings, exact growth probabilities and sparse exchanges.


def rooted_tests():
    # If h>0, take every unspecified neighbor pair single. This only
    # strengthens the test, since groups away from the center have size <=2.
    # In the all-single case a single missing pair suffices at size 2k-1.
    for k in (3, 4):
        count = 0
        for h in range(k):
            for l in range(2 * k - 2 * h):
                r = h + l
                ps = pairs(r)
                all_pairs = (1 << len(ps)) - 1
                if not h:
                    cases = (
                        [all_pairs ^ (1 << i) for i in range(len(ps))]
                        if r == 2 * k - 1
                        else [all_pairs]
                    )
                else:
                    cases = range(1 << len(ps))
                for mask in cases:
                    adj = [0] * r
                    for t in bits(mask):
                        u, v = ps[t]
                        adj[u] |= 1 << v
                        adj[v] |= 1 << u
                    if h:
                        cap = h if h >= k - 2 else k - 3
                        if any(pop(adj[i]) + int(i < h) > cap for i in range(r)):
                            continue
                        if h == k - 1 and all(
                            pop(adj[i] & ((1 << h) - 1)) == h - 1 for i in range(h)
                        ):
                            continue
                    # Enumerate legal groups and solve the two local packing
                    # questions by subset dynamic programming.
                    groups = []
                    for q in range(1 << r):
                        if pop(q) > (2 if h else 3):
                            continue
                        e = sum(pop(adj[i] & q) for i in bits(q)) // 2
                        if (h and e) or (not h and e >= 3):
                            continue
                        groups.append(q)
                    can = [
                        q
                        for q in groups
                        if not q & ((1 << h) - 1)
                        and (
                            pop(q) <= 1
                            or (not h and pop(q) == 2 and not any(adj[i] & q for i in bits(q)))
                        )
                    ]
                    goal = (1 << r) - 1
                    reachable = {0}
                    for _ in range(k - 2):
                        reachable = {x | y for x in reachable for y in groups if not x & y}
                    require(any((goal ^ g) in reachable for g in groups), "no isolated center")
                    require(
                        any(
                            not u & v and (goal ^ u ^ v) in reachable for u in can for v in can
                        ),
                        "no switch",
                    )
                    count += 1
        require(count == {3: 28, 4: 236}[k], "neighborhood count")
        print("Local neighborhood cases for k", k, count)


def layer_order(a):
    # Optimize the selection objective on each residual support.
    n = len(a)
    adj = [sum(1 << j for j in range(n) if row[j]) for row in a]
    left = (1 << n) - 1
    order = []
    while left:
        deg = [pop(x & left) for x in adj]
        best = None
        g = left
        while g:
            score = sum(2 * deg[i] - 3 * pop(adj[i] & g) for i in bits(g))
            best = max(best, (score, pop(g), g)) if best else (score, pop(g), g)
            g = (g - 1) & left
        block = best[2]
        for v in bits(left):
            val = 3 * pop(adj[v] & block)
            require(val <= deg[v] if block >> v & 1 else val >= deg[v], "invalid layer")
        for v in bits(block):
            order.append(v)
            left ^= 1 << v
            require(
                3 * pop(adj[v] & left & block) <= pop(adj[v] & left), "same-layer fraction"
            )
    return order


def exponential_step(theta, L):
    x = theta * (2 * L - 1)
    return 0 <= x <= Fraction(1, 2) and x + x * x <= 2 * theta * L


def greedy_distribution(g, k):
    """Traverse all random choices with their exact integer masses."""
    n, d, leaves = len(g), 2 * k, 0
    order = layer_order(g)
    a = [[g[u][v] for v in order] for u in order]
    succ = [[v for v in range(i + 1, n) if a[i][v]] for i in range(n)]
    p = [min(Fraction(1), Fraction(2, 1 + len(row))) for row in succ]
    L = [Fraction(1)] * n
    for i in reversed(range(n)):
        L[i] += sum(p[v] * L[v] for v in succ[i])
    M = max(L)
    require(M <= d**6, "influence")
    theta = Fraction(1, 4 * M * M)
    for x in L:
        require(exponential_step(theta, x), "exponential increment")
    sizes = [0] * k
    sum_sq = [0] * k
    desc = [0] * n
    total = 0
    denom = 6**n  # every branching factor divides 6

    def visit(colors, parent, mass):
        nonlocal total, leaves
        j = len(colors)
        if j == n:
            total += mass
            leaves += 1
            for i in range(k):
                nr = colors.count(i)
                sizes[i] += mass * nr
                sum_sq[i] += mass * nr * nr
            subtree = [1] * n
            for u in reversed(range(n)):
                if parent[u] != -1:
                    subtree[parent[u]] += subtree[u]
                desc[u] += mass * subtree[u]
            return
        tally, last = [0] * k, [-1] * k
        for i, c in enumerate(colors):
            if a[i][j]:
                tally[c] += a[i][j]
                last[c] = i
        options = [c for c in range(k) if tally[c] <= 1]
        require(options and 2 * len(options) >= 1 + len(succ[j]), "available colors")
        require(mass % len(options) == 0, "exact probability")
        for c in options:
            visit(colors + (c,), parent + (last[c],), mass // len(options))

    visit((), (), denom)
    require(total == denom, "total probability")
    require(all(x * k == n * denom for x in sizes), "color symmetry")
    require(
        all(
            Fraction(x, denom) - Fraction(n * n, k * k) <= sum(t * t for t in L)
            for x in sum_sq
        ),
        "variance",
    )
    require(all(desc[u] <= denom * L[u] for u in range(n)), "expected descendants")
    return leaves


def growth_tests():
    n, k, d = 4, 3, 6
    ps = pairs(n)
    count = leaves = 0
    for ws in product(range(3), repeat=len(ps)):
        g = matrix(n, [(i, j, w) for (i, j), w in zip(ps, ws) if w])
        if max(map(sum, g)) >= d:
            continue
        leaves += greedy_distribution(g, k)
        count += 1
    require((count, leaves) == (636, 25110), "growth coverage")
    print("Four-vertex greedy distributions", count, "outcomes", leaves)


def arithmetic_tests():
    require(3**7 >= 16 * 2**7, "layer exponent")
    for k in range(3, 513):
        d = 2 * k
        require((d**6 - 1) ** 2 >= 64 * d**9, "initial influence bound")
        require(d**4 >= 4 * (46 * d + 4), "logarithmic tail")
        require(18 <= d**3, "tree reserve")
        require(1 + d**13 < d**26 // 2, "variance tail margin")
        require(d**3 >= 6 * k * (k - 1), "reserve expectation")
        require(exponential_step(Fraction(1, 4 * d**12), d**6), "largest L")
        for f in range(d):
            allowed = k - (d - 1 - f) // 2
            require(2 * allowed >= f + 1, "available set bound")
            # For B=1, the worst permitted successor fraction is floor(f/3).
            early = f // 3
            require(1 + 2 * (4 * early + f - early) <= 4 * (1 + f), "averaging bound")
    # Check couplings by the exact common mass of two uniform distributions.
    for k in range(1, 8):
        for a in range(1, 1 << k):
            for b in range(1, 1 << k):
                j = max(pop(a & ~b), pop(b & ~a))
                q = 1 - Fraction(pop(a & b), max(pop(a), pop(b)))
                require(q <= Fraction(j, min(pop(a), pop(b))), "uniform coupling")
    for a in range(2, 81):
        base = (2 * a) ** 3
        for h in range(1, 8):
            T = base**h
            s = T // (2 * a) ** 2
            require(s >= 2 * a and (s - a + 1) >= s // 2, "candidate loss")
            require(s // (2 * a) >= T // base and s // 2 >= T // base, "half recursion")
            require(
                Fraction(1, 2 * a) + Fraction(1, s) <= Fraction(1, a), "possible self-pair"
            )
    print("Integer and rational estimates through k=512, uniform couplings through k=7")


def admissible(rows, omit=0):
    # Delete any eligible last vertex. Admissibility passes to subsets.
    left = ((1 << len(rows)) - 1) & ~omit
    while left:
        for v in bits(left):
            out = pop(rows[v] & left)
            inc = sum((rows[w] >> v) & 1 for w in bits(left))
            if not (out and inc) and out + inc <= 2:
                left ^= 1 << v
                break
        else:
            return False
    return True


def by_order(rows):
    for order in permutations(range(len(rows))):
        for t, v in enumerate(order):
            out = sum((rows[v] >> w) & 1 for w in order[:t])
            inc = sum((rows[w] >> v) & 1 for w in order[:t])
            if (out and inc) or out + inc > 2:
                break
        else:
            return True
    return False


def attach(rows, column):
    # At vertex i a 1-bit gives i -> new and a 2-bit gives new -> i.
    new = 1 << len(rows)
    return tuple(r | (new if c & 1 else 0) for r, c in zip(rows, column)) + (
        sum(1 << i for i, c in enumerate(column) if c & 2),
    )


def marks(column):
    arcs = [(j, b) for j, c in enumerate(column) for b in (1, 2) if c & b]
    if len(arcs) == 2:
        return {v for v, b in arcs}
    if len(arcs) == 3:
        return {
            v
            for i, (v, b) in enumerate(arcs)
            if len({d for j, (_, d) in enumerate(arcs) if j != i}) == 1
        }
    return set()


def mark_estimate(h, s, u1, u2, u3):
    return u1 * (h + s + 1) + (2 * u2 + u3) * (h + 1) >= (h + 1) * (h + s + 1)


def exchange_tests():
    patterns = blocked = collisions = numbers = 0
    for n in (3, 4):
        slots = tuple(permutations(range(n), 2))
        for mask in range(1 << len(slots)):
            rows = [0] * n
            for i in bits(mask):
                a, b = slots[i]
                rows[a] |= 1 << b
            good = admissible(rows)
            require(good == by_order(rows), "order test")
            if not good:
                continue
            isolated = [not rows[j] and not any(r >> j & 1 for r in rows) for j in range(n)]
            sites = [[] for _ in rows]
            for col in product(range(4), repeat=n):
                patterns += 1
                enlarged = attach(rows, col)
                if n == 3:
                    for v in marks(col):
                        require(admissible(enlarged, 1 << v), "mark removal")
                        sites[v].append((col, col[v] == 3 and sum(col) == 3))
                if admissible(enlarged):
                    continue
                blocked += 1
                rem = tuple(0 if isolated[j] and c != 3 else c for j, c in enumerate(col))
                require(sum(map(pop, rem)) >= 2, "insufficient retained arcs")
                removable = {j for j in range(n) if admissible(enlarged, 1 << j)}
                require(marks(rem) <= removable, "isolate rule with deletion")
                # Even if only removable vertices have weight one, the
                # sum over retained arcs is at least two.
                weight2 = sum(pop(c) * (1 + (j in removable)) for j, c in enumerate(rem))
                require(weight2 >= 4, "exchange weights")
            for v, candidates in enumerate(sites):
                for (x, dx), (y, dy) in product(candidates, repeat=2):
                    for pair in (0, 1, 2) if dx or dy else (0,):
                        both = attach(attach(rows, x), y + (pair,))
                        require(admissible(both, 1 << v), "two marks collide")
                        collisions += 1

    # The four unlisted parameters (b, k, a, r) do not enter the
    # expectation inequality. Restrict u1+u2+u3 and 2h+s in this test.
    for h in range(13):
        for s in range(25 - 2 * h):
            for u1 in range(14):
                for u2 in range(14 - u1):
                    for u3 in range(14 - u1 - u2):
                        if 2 * u1 + 2 * u2 + u3 >= 2 * h + s + 1:
                            require(mark_estimate(h, s, u1, u2, u3), "priority estimate")
                            numbers += 1
    require(
        (patterns, blocked, collisions, numbers) == (131392, 109594, 26625, 45654),
        "exchange coverage",
    )
    print(
        "Admissible extensions",
        patterns,
        "blocked",
        blocked,
        "two-mark checks",
        collisions,
        "priority tuples",
        numbers,
    )


def min_violations(forbidden):
    # A simple exact assignment DP. The sentinel k means unrestricted.
    k = len(forbidden)
    possible = {0: 0}
    for ban in forbidden:
        nxt = {}
        for used, cost in possible.items():
            for c in range(k):
                if not (used >> c & 1):
                    dest = used | (1 << c)
                    nxt[dest] = min(nxt.get(dest, k + 1), cost + (c == ban))
        possible = nxt
    return possible[(1 << k) - 1]


def restoration_tests():
    patterns = 0
    for k in range(3, 6):
        for banned in product(range(k + 1), repeat=k):
            forced = banned[0] != k and len(set(banned)) == 1
            require(min_violations(banned) == int(forced), "permutation cost")
            patterns += 1
    for k in range(3, 130):
        d = 2 * k
        A = 2 * d**45
        require(A * k == d**46 and 13 * A == 26 * d**45, "parameter reduction")
        for r in range(1, 300):
            leaves = (2 * k - 1) * r // k
            require(r + leaves < 3 * r, "too many leaves")
            require(13 * r - 2 * (6 * r - 1) >= (4 if r == 3 else r), "semidegree reserve")
            require(
                r == 1 or 2 ** ((r - 1).bit_length() - 1) < r <= 2 ** (r - 1).bit_length(),
                "binary recursion height",
            )
    require(patterns == 8465, "restoration coverage")
    print("Restored-block prohibition patterns", patterns)


def tree_tests():
    # For every orientation of each increasing rooted tree on four
    # vertices, use the bottom-up sets, then actually build a copy.
    size, n = 4, 32
    cases = 0
    for typ in range(3):
        win = [0] * n
        for i, j in pairs(n):
            if typ == 0:
                forward = True
            elif typ == 1:
                forward = j - i <= n // 2
            else:
                forward = (i * 19 + j * 31 + i * j) % 17 < 8
            u, v = (i, j) if forward else (j, i)
            win[u] |= 1 << v
        full = (1 << n) - 1
        lose = [full ^ (1 << i) ^ win[i] for i in range(n)]
        for parents in product(*[range(i) for i in range(1, size)]):
            for mask in range(1 << (size - 1)):
                direction = [win if mask >> i & 1 else lose for i in range(size - 1)]
                good = [full] * size
                for i in reversed(range(1, size)):
                    allowed = sum(
                        1 << u for u in range(n) if pop(direction[i - 1][u] & good[i]) >= size
                    )
                    good[parents[i - 1]] &= allowed
                require(good[0], "tree root excluded")
                img, used = [], 0
                for i in range(size):
                    avail = good[i] & ~used
                    if i:
                        avail &= direction[i - 1][img[parents[i - 1]]]
                    require(avail, "tree child unavailable")
                    v = next(bits(avail))
                    img.append(v)
                    used |= 1 << v
                require(
                    pop(used) == size
                    and all(
                        direction[i - 1][img[parents[i - 1]]] >> img[i] & 1
                        for i in range(1, size)
                    ),
                    "bad tree map",
                )
                cases += 1
    require(cases == 144, "tree coverage")
    print("Constructed oriented tree embeddings", cases)


# Sharpness and tests that deliberately violate individual conditions.


def sharpness_tests():
    for k in range(1, 8):
        for m in (2, 4, 5, 6):
            n = k * m
            g = [(u, v) for u, v in permutations(range(n), 2) if max(u, v) > k]
            require(not hypotheses(n, k, g), "double clique passed the bound")
            require(sum(0 in e for e in g) == 2 * n - 2 * k - 2, "sharpness degree")
    print("Sharpness examples:", 28)


def negative_controls(allowed):
    rejected = []

    def reject(name, accepted):
        require(not accepted, "negative control passed: " + name)
        rejected.append(name)

    all4 = list(permutations(range(4), 2))
    require(hypotheses(4, 1, all4), "complete graph sanity")
    reject("loop", hypotheses(4, 1, all4 + [(0, 0)]))
    reject("repeated ordered arc", hypotheses(4, 1, all4 + [(0, 1)]))
    reject("nondivisible order", hypotheses(4, 3, all4))
    bad = [(u, v) for u, v in all4 if {u, v} != {0, 1}]
    reject("one below degree bound", hypotheses(4, 1, bad))
    reject("missing pair", universal(4, arc_mask(4, bad)))

    # G = T = S, with source 0 and directed triangle 1 -> 2 -> 3 -> 1.
    source = code("01 02 03 12 23 31", 4)
    target = next(orbit for orbit in tournament_orbits(4) if source in orbit)
    missing = [(u, v) for u, v in all4 if not (source & arc(u, v, 4))]
    correct = arc_mask(4, ((v, u) for u, v in missing))
    unreversed = arc_mask(4, missing)
    require(
        correct == source and any((t & correct) == correct for t in target),
        "reversed missing arcs must embed in S",
    )
    reject(
        "unreversed missing arcs for G = T = S",
        any((t & unreversed) == unreversed for t in target),
    )

    path3 = [(0, 1), (1, 2), (0, 2), (2, 0)]
    require(universal(3, arc_mask(3, path3)), "four-arc path")
    reject("four-arc fork", universal(3, arc_mask(3, [(0, 1), (2, 1), (0, 2), (2, 0)])))
    star5 = [(u, v) for u, v in permutations(range(5), 2) if not (v == 0 and 1 <= u <= 3)]
    reject("three forced outgoing arcs", universal(5, arc_mask(5, star5)))
    reject("double counted as a single edge", near_matching(matrix(2, [(0, 1, 2)]), range(2)))
    reject(
        "paying for only one center in a four-path",
        near_matching(matrix(4, [(0, 1, 1), (1, 2, 1), (2, 3, 1)]), range(4)),
    )
    reject("overlarge step in exponential estimate", exponential_step(Fraction(1, 4), 2))

    # Wang's 4+5 graph meets the numeric threshold. Test every triple.
    wang = {(i, j) for i, j in permutations(range(9), 2) if not (i >= 4 and j < 4)}
    require(min(sum(i in e for e in wang) for i in range(9)) == 11, "Wang degree")
    mixed = []
    for tr in combinations(range(9), 3):
        if tr[0] < 4 <= tr[2]:
            mixed.append(
                any(
                    (x, y) in wang and (y, z) in wang and (z, x) in wang
                    for x, y, z in permutations(tr)
                )
            )
    require(len(mixed) == 70, "mixed triples")
    reject("crossing cyclic triple", any(mixed))
    reject("including the excluded tile size", hypotheses(9, 3, wang))

    # Outer pentagon, spokes, inner pentagram.
    e = {(i, (i + 1) % 5) for i in range(5)}
    e |= {(i, i + 5) for i in range(5)}
    e |= {(i + 5, (i + 2) % 5 + 5) for i in range(5)}
    edge_list = tuple((min(i, j), max(i, j), 1) for i, j in e)
    ok, strict, _ = bisections(10, edge_list, cut_table(10))
    require(ok, "Petersen path bisection")
    reject("matching-only bisection of Petersen", strict)
    reject("all prohibitions avoidable in a forced block", min_violations((1, 1, 1)) == 0)
    reject("transitive four-clique is too dense", admissible((14, 12, 8, 0)))
    reject("isolated double ignored", admissible(attach((0, 0, 0), (3, 0, 0))))
    reject("priority bound without enough marks", mark_estimate(0, 1, 0, 0, 1))

    require(len(rejected) == 18, "directed control count")

    # Obstructions in the compulsory pattern and failures of the cut conditions.
    reject("both arcs missing", code("01 10", 4) in allowed[4])
    reject("out-star", code("01 02 03", 4) in allowed[4])
    reject("directed cycle", code("01 12 20", 5) in allowed[5])
    reject("order-three fork", code("01 02", 3) in allowed[3])
    reject("alternating spanning path", code("01 21 23 43", 5) in allowed[5])
    require(code("01 12 02", 4) in allowed[4], "transitive triangle plus isolate")
    reject("ignored multiplicity", linear(matrix(4, [(0, 1, 2)]), range(4)))
    reject(
        "degree-two cycle",
        linear(matrix(4, [(i, (i + 1) % 4, 1) for i in range(4)]), range(4)),
    )
    reject("overlap and uncovered vertex", works(blank(8), ((0, 1, 2, 3), (3, 5, 6, 7))))
    reject("unequal sizes", works(blank(8), ((0, 1, 2), (3, 4, 5, 6, 7))))
    # Each critical vertex has internal degree two and external degree three.
    # On either fixed side the mutual edge is counted only once.
    tight = matrix(
        12, [(0, j, 1) for j in (1, 2, 6, 9, 10)] + [(6, j, 1) for j in (7, 8, 3, 4)]
    )
    require(valid(tight, 3, 4), "mixed pair example")
    mixed_pair(tight, range(6), range(6, 12), 0, 6)
    reject(
        "subtracting the mutual edge twice on one side",
        sum(tight[0][j] + tight[6][j] for j in range(1, 6)) <= 5 - 2 * tight[0][6],
    )
    for k in range(1, 5):
        heavy = matrix(4 * k, [(i, j, 2) for i, j in combinations(range(k + 1), 2)])
        require(max(map(sum, heavy)) == 2 * k, "sharp construction")
        reject("degree bound relaxed by one", valid(heavy, k, 4))
        # Search even for blocks satisfying only the necessary no-double condition.
        reject(
            "overfull independent set in the original digraph",
            direct(heavy, 4, lambda g, t: all(g[i][j] < 2 for i, j in combinations(t, 2)))
            is not None,
        )
    missing = matrix(
        9, [(j, i, 1) for i, j in permutations(range(9), 2) if (i, j) not in wang]
    )
    require(valid(missing, 3, 3) and max(map(sum, missing)) == 5, "Wang degree")

    def directed_three(g, t):
        w = arc_mask(
            3,
            (
                (i, j)
                for i, j in permutations(range(3), 2)
                if g[t[i]][t[j]] and (t[i], t[j]) in wang
            ),
        )
        return w in allowed[3]

    reject("order-three exception", direct(missing, 3, directed_three) is not None)
    require(len(set(rejected)) == 31 and len(rejected) == 37, "negative control coverage")
    print(
        "Negative controls rejected:", len(set(rejected)), "types,", len(rejected), "instances"
    )


def main():
    allowed = {n: orientation_census(n) for n in range(1, 6)}
    criterion_tests(allowed)
    check_path_table()
    weighted_tests(allowed)
    triple_tests()
    remainder_tests()
    packing_checks()
    rooted_tests()
    growth_tests()
    arithmetic_tests()
    exchange_tests()
    restoration_tests()
    tree_tests()
    sharpness_tests()
    negative_controls(allowed)
    print("PASS")


if __name__ == "__main__":
    main()
