"""Exact checks of the two-block colouring and the one-factorizations."""

# Standard Library
from collections import Counter
from itertools import combinations, permutations, product
from math import comb

# First Party
from ouropen_emit import Emitter

VERTICES = range(8)
TWIST = (0, 3, 1, 2)


def colour(i, j, twist):
    a, x = divmod(i, 4)
    b, y = divmod(j, 4)
    s = x ^ y
    if i == j:
        return 0
    if a != b:
        return 3 + s
    return (twist[s] if a else s) - 1


def matrix(twist):
    return [[colour(i, j, twist) for j in VERTICES] for i in VERTICES]


def listed_program(c):
    pairs = list(combinations(range(8), 2))
    def group(k):
        return [e for e in pairs
                if c[e[0]][e[1]] == k]
    def good(f):
        d = map(sum(f, ()).count, range(8))
        return sorted(d) == [0] + [2]*7
    sets = product(*map(group, range(7)))
    return sum(map(good, sets))


def classes(c):
    return [[(i, j) for i, j in combinations(VERTICES, 2) if c[i][j] == k]
            for k in range(7)]


def inspect_matrix(e, c):
    groups = classes(c)
    edges = set(combinations(VERTICES, 2))
    e.check('symmetric', c == list(map(list, zip(*c))))
    e.check('padding', all(c[i][i] == 0 for i in VERTICES))
    e.check('rows', all(sorted(r[:i] + r[i+1:]) == list(range(7))
                        for i, r in enumerate(c)))
    e.check('partition', set(sum(groups, [])) == edges)
    e.check('blocks', all((i // 4 == j // 4) == (c[i][j] < 3)
                          for i, j in edges))
    e.check('perfect', all(len(g) == 4 and sorted(sum(g, ())) ==
                           list(VERTICES) for g in groups))
    x = 1
    cycle = []
    while x not in cycle:
        cycle.append(x)
        x = TWIST[x]
    e.check('orbit', x == 1 and set(cycle) == {1, 2, 3} and TWIST[0] == 0)
    e.emit('orbit', ' '.join(map(str, cycle + [x])), auxiliary=True)
    e.emit('edges', len(edges))
    e.emit('order', len(c), auxiliary=True)
    e.emit('half', len(groups[0]), auxiliary=True)
    rows = [' & '.join(map(str, r)) for r in c]
    rows[len(c) // 2] = r'\hline ' + rows[len(c) // 2]
    e.emit_table('matrix', r' \\ '.join(rows))
    return groups


def offsets(e, groups):
    # For each block choice recover the vector from actual edges.
    def vectors(g):
        return {(int(i < 4) + int(j < 4), (i ^ j) % 4) for i, j in g}

    options = [sorted(vectors(g)) for g in groups]
    e.check('weights', options[:3] == [
        [(0, TWIST.index(k)), (2, k)] for k in range(1, 4)
    ] and options[3:] == [[(1, k)] for k in range(4)])
    target = 2 * sum(i < 4 for i in VERTICES) % 3
    hist = Counter()
    for choice in product(*options):
        h, x = 0, 0
        for a, b in choice:
            h += a
            x ^= b
        for j in VERTICES:
            r = (h + 2 * (j < 4) - target) % 3
            hist[r, x] += 1
            if r == 0:
                e.check(f'split_{h}_{x}_{j}', h == 2 * (4 - (j < 4)))
    cases = sum(hist.values())
    survivors = sum(hist[0, x] for x in range(4))
    e.check('mismatch', cases == 2**3 * len(VERTICES) and not hist[0, 0])
    e.emit('cases', cases)
    e.emit('reject', cases - survivors)
    e.emit('survive', survivors)
    e.emit('matches', hist[0, 0])
    for r, x in product(range(3), range(4)):
        e.emit(f'offset_{r}_{x}', hist[r, x], auxiliary=True)


def factor_count(groups):
    return sum(all(v == 2 for v in Counter(sum(f, ())).values())
               for f in product(*groups))


def matchings(vertices):
    if not vertices:
        yield ()
        return
    u = min(vertices)
    for v in sorted(vertices - {u}):
        for tail in matchings(vertices - {u, v}):
            yield ((u, v),) + tail


def factorizations(vertices, fixed=()):
    # Exactly one remaining matching must cover the least unused edge.
    edges = set(combinations(vertices, 2))
    by_edge = {edge: [] for edge in edges}
    for matching in matchings(set(vertices)):
        for edge in matching:
            by_edge[edge].append(matching)

    def complete(unused):
        if not unused:
            yield ()
            return
        for matching in by_edge[min(unused)]:
            if unused.issuperset(matching):
                for tail in complete(unused.difference(matching)):
                    yield (matching,) + tail

    for rest in complete(edges.difference(fixed)):
        yield tuple(sorted((fixed,) + rest)) if fixed else rest


def component_size(edges):
    reached = {edges[0][0]}
    while True:
        size = len(reached)
        for u, v in edges:
            if u in reached or v in reached:
                reached.update((u, v))
        if len(reached) == size:
            return size


def split_pairs(groups):
    return sum(component_size(a + b) == 4 for a, b in combinations(groups, 2))


def fixed_images(groups, fixed):
    """All images containing fixed, allowing its preimage to vary."""
    images = set()
    for source in groups:
        for targets in permutations(fixed):
            for flips in product((0, 1), repeat=len(fixed)):
                p = [None] * len(VERTICES)
                for (i, j), pair, flip in zip(source, targets, flips):
                    p[i], p[j] = pair[flip], pair[1 - flip]

                def image(matching):
                    return tuple(sorted((min(p[i], p[j]), max(p[i], p[j]))
                                        for i, j in matching))

                images.add(tuple(sorted(map(image, groups))))
    return images


def cycle_counts(groups):
    counts = Counter()
    for edges in product(*groups):
        if sorted(Counter(sum(edges, ())).values()) == [2] * 7:
            counts[component_size(edges) == 7] += 1
    return counts[True], counts[False]


def transversals(square):
    return sum(len({square[i][j] for i, j in enumerate(p)}) == len(p)
               for p in permutations(VERTICES))


def census(e, twisted, plain):
    fixed = tuple((i, i + 4) for i in range(4))
    buckets = {}
    for groups in factorizations(VERTICES, fixed):
        buckets.setdefault(split_pairs(groups), []).append(groups)

    def canonical(groups):
        return tuple(sorted(map(tuple, groups)))

    twist, identity = canonical(twisted), canonical(plain)
    a, b = split_pairs(twist), split_pairs(identity)
    e.check('witnesses', twist in buckets[a] and identity in buckets[b])
    rows = []
    empty = []
    for pairs, members in sorted(buckets.items()):
        rep = members[0]
        images = fixed_images(rep, fixed)
        e.check(f'orbit_{pairs}', len(images) == len(members)
                and images == set(members))
        square = [[0] * len(VERTICES) for _ in VERTICES]
        for symbol, matching in enumerate(rep, 1):
            for i, j in matching:
                square[i][j] = square[j][i] = symbol
        e.check(f'latin_{pairs}', all(sorted(row) == list(VERTICES)
                                      for row in square))
        single, double = cycle_counts(rep)
        e.check(f'connected_{pairs}', double == 0)
        total = single + double
        t = transversals(square)
        e.check(f'orientations_{pairs}', t == 2 * single + 4 * double)
        if not total:
            empty.append(pairs)
        rows.append((pairs, len(members), single, double, total, t))
    e.check('unique', empty == [a] and b == comb(len(plain), 2))
    e.check('class_count', len(rows) == 6)
    e.emit_table('census', r' \\ '.join(' & '.join(map(str, row))
                                        for row in rows))
    labelled = sum(map(len, buckets.values()))
    all_matchings = sum(1 for _ in matchings(set(VERTICES)))
    full, rem = divmod(labelled * all_matchings, len(twisted))
    e.check('incidences', rem == 0)
    e.emit('fixed', labelled)
    e.emit('matchings', all_matchings)
    e.emit('full', full)
    e.emit('types', len(rows))
    e.emit('positive', len(rows) - len(empty))
    size, rem = divmod(len(buckets[a]) * all_matchings, len(twisted))
    e.check('twist_incidences', rem == 0)
    e.emit('twist_labelled', size)
    e.emit('twisted_pairs', a)
    e.emit('all_pairs', b)
    # The first edge meets vertex zero, so its partner identifies the block.
    internal = [g for g in twist if g[0][1] < len(fixed)]
    crossing = [g for g in twist if g not in internal]
    mixed = sum(component_size(u + v) == len(VERTICES)
                for u, v in product(internal, crossing))
    e.check('pair_split', mixed == len(internal) * len(crossing) == b - a)
    e.emit('mixed', mixed)
    e.emit('internal', split_pairs(internal))
    e.emit('crossing', split_pairs(crossing))


def check_catalogue(e, c):
    # Wanless, LS8notrans, third entry. Symbols a through h start at zero.
    rows = ('adgfehbc', 'bgdefcah', 'cfedgbha', 'dcabhfeg',
            'fbhcadge', 'ehbacgdf', 'gachbefd', 'hefgdacb')
    p = (0, 5, 6, 7, 1, 3, 4, 2)
    q = (7, 0, 2, 1, 4, 6, 3, 5)
    s = (7, 0, 2, 1, 5, 6, 3, 4)
    e.check('permutations', all(sorted(t) == list(VERTICES)
                                for t in (p, q, s)))
    for i, j in product(VERTICES, repeat=2):
        z = c[i][j] + 1 if i != j else 0
        e.check(f'catalogue_{i}_{j}', rows[s[z]][p[i]] == 'abcdefgh'[q[j]])
    e.check('catalogue_transversals', transversals(rows) == 0)
    for key, t in zip(('pmap', 'qmap', 'smap'), (p, q, s)):
        e.emit(key, ','.join(map(str, t)))


def main():
    e = Emitter()
    c = matrix(TWIST)
    groups = inspect_matrix(e, c)
    offsets(e, groups)
    check_catalogue(e, c)
    counts = Counter(tuple(sorted(Counter(sum(f, ())).values()))
                     for f in product(*groups))
    e.emit('choices', sum(counts.values()))
    e.emit('hits', counts[(2,) * 7])
    e.check('exhaustion', sum(counts.values()) == 4**7 and
            listed_program(c) == counts[(2,) * 7] == 0)
    plain = matrix(tuple(range(4)))
    n = factor_count(classes(plain))
    e.check('control', listed_program(plain) == n > 0)
    e.emit('plain', n)
    census(e, groups, classes(plain))
    for size in (4, 6):
        edges = set(combinations(range(size), 2))
        totals = [factor_count(g) for g in factorizations(range(size))]
        e.check(f'small_{size}', len(edges) == comb(size, 2) and
                len(set(totals)) == 1 and min(totals) > 0)
        e.emit(f'classes_{size}', len(totals))
        e.emit(f'factors_{size}', totals[0])
    e.save()


if __name__ == '__main__':
    main()
