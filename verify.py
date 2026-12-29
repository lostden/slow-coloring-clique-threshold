"""Independent finite checks for Threshold.tex. Standard library only.

A tuple gives one neighborhood bit mask per vertex. The first solver enumerates
all legal replies. The second solver identifies equivalent universal vertices
and takes subset minima by dynamic programming. Neither is part of the proof.
"""

from functools import lru_cache
from itertools import combinations


def tri(n):
    return n * (n + 1) // 2


def nonempty(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def bits(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask -= x


def attach(graph, face):
    x = len(graph)
    return tuple(a | (((face >> i) & 1) << x) for i, a in enumerate(graph)) + (face,)


def clique(h):
    return tuple(((1 << h) - 1) ^ (1 << v) for v in range(h))


def histories(h, t):
    """All construction histories with fixed introduction order and initial labels."""
    start = clique(h)
    initial = ((1 << h) - 1,)

    def walk(graph, bags, colors):
        if len(graph) == h + t:
            yield graph, colors
            return
        faces = {}
        for bag in bags:
            for x in bits(bag):
                face = bag ^ (1 << x)
                if face in faces:
                    assert faces[face] == colors[x]
                faces[face] = colors[x]
        for face, color in faces.items():
            yield from walk(attach(graph, face), bags + (face | (1 << len(graph)),),
                            colors + (color,))

    return walk(start, initial, tuple(range(h)))


def direct(graph):
    @lru_cache(None)
    def independent(m):
        return all(not (graph[x] & m) for x in bits(m))

    @lru_cache(None)
    def solve(s):
        if not s:
            return 0
        return max(m.bit_count() + min(solve(s ^ i) for i in nonempty(m) if independent(i))
                   for m in nonempty(s))

    return solve((1 << len(graph)) - 1)


def cone(graph, extra):
    """Score on the join of graph and a clique of size extra.

    j is the number of remaining universal vertices. For each fixed base
    mark, marking more universal vertices increases the price without
    introducing a new kind of reply after the first such vertex. We also
    include the case of no marked universal vertex.
    """
    size = 1 << len(graph)
    ok = [True] * size
    for s in range(1, size):
        v = s & -s
        ok[s] = ok[s ^ v] and not (graph[v.bit_length() - 1] & s)
    old = [0] * size
    inf = tri(len(graph) + extra) + 1
    reply = [inf] * size
    for j in range(extra + 1):
        now = [tri(j)] + [0] * (size - 1)
        for s in range(1, size):
            val = j + old[s] if j else 0
            m = s & -s
            while m:
                best = now[s ^ m] if ok[m] else inf
                a = m
                while a:
                    best = min(best, reply[m ^ (a & -a)])
                    a &= a - 1
                reply[m] = best
                val = max(val, m.bit_count() + best)
                if j:
                    val = max(val, m.bit_count() + j + min(best, old[s]))
                m = (m - s) & s
            now[s] = val
        old = now
    return old[-1]


def fan(h, omissions):
    g = clique(h)
    for v in omissions:
        g = attach(g, ((1 << h) - 1) ^ (1 << v))
    return g


def core_check():
    """Recover the ordinary tree from every eligible small core.

    Two bags are joined when they share all but one vertex. The canonical
    code below is the minimum parenthesis encoding over all choices of root.
    Vertex labels are immaterial. The reconstruction uses the components
    on either side of each edge, as in Section 5.
    """
    graphs = {}
    c = 5
    for graph, colors in histories(c, c):
        if max(colors.count(i) for i in range(c)) > 2:
            continue
        assert all(a.bit_count() < 2*c-1 for a in graph)
        bags = [set(range(c))]
        for v in range(c, 2*c):
            bags.append({v} | set(bits(graph[v] & ((1 << v) - 1))))
        tree = [{j for j, q in enumerate(bags) if len(p & q) == c-1} for p in bags]
        assert sum(map(len,tree)) == 2*c

        def code(x, parent=None):
            return '(' + ''.join(sorted(code(y, x) for y in tree[x] if y != parent)) + ')'

        key = min(code(x) for x in range(c+1))
        if key not in graphs:
            parts = {}
            for x, neighbors in enumerate(tree):
                for y in neighbors:
                    component = {x}
                    pending = [x]
                    while pending:
                        a = pending.pop()
                        for b in tree[a] - component - {y}:
                            component.add(b)
                            pending.append(b)
                    v, = bags[x] - bags[y]
                    assert v not in parts
                    parts[v] = component
            assert len(parts) == 2*c
            rebuilt = tuple(sum(1 << y for y in parts if y != v and parts[y] & parts[v])
                            for v in range(2*c))
            assert rebuilt == graph
            graphs[key] = graph
    assert len(graphs) == 6
    assert all(cone(g, 6) == 81 for g in graphs.values())
    print("Recovered all six tree shapes at c=5. All six joins at h=11 score 81.")


def check():
    count = 0
    for n in range(2, 8):
        for h in range(2, n + 1):
            t = n - h
            values = []
            boundary = tri(h) + tri(t)
            for graph, colors in histories(h, t):
                count += 1
                value = direct(graph)
                values.append(value)
                paired = max(colors.count(i) for i in range(h)) <= 2
                universal = sum(a.bit_count() == n-1 for a in graph)
                assert universal + t >= h
                assert paired == (universal + t == h)
                if paired:
                    assert tri(h) + t + min(h, tri(t - 1)) <= value <= boundary
                else:
                    assert value >= tri(h) + t + h - 1 + (t >= 5)
                if (h - 1 > tri(t - 1)) or (t >= 5 and h > tri(t - 1)):
                    assert (value == boundary) == paired
            expected = tri(h) + t + min(h - 1 + (t == 5), tri(t - 1))
            assert min(values) == expected
    print(f"Direct minimax on {count} construction histories through seven vertices passed.")

    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            graph = [0] * n
            for i, j in (edges[b] for b in bits(mask)):
                graph[i] |= 1 << j
                graph[j] |= 1 << i
            for extra in range(4):
                joined = tuple(graph)
                for _ in range(extra):
                    joined = attach(joined, (1 << len(joined)) - 1)
                assert cone(graph, extra) == direct(joined)
    print("The two solvers agree on 300 labelled base graph and clique combinations.")

    for h in (8, 9, 10, 11):
        distinct = cone(fan(5, range(5)), h - 5)
        repeated = cone(fan(2, [0, 0, 0, 0, 1]), h - 2)
        goal = tri(h) + 5 + min(h, 10)
        assert repeated == tri(h) + 5 + h
        assert distinct >= goal
        assert (distinct == tri(h) + 15) == (h >= 10)
        print(f"h={h:2}, c=5, distinct={distinct}, repeated={repeated}, minimum={goal}")


if __name__ == "__main__":
    check()
    core_check()
