"""Graphs, line graphs, P3-decompositions and an exact decider.

Shared by the finite checks and the figure scripts.  A graph is
a list of edges (u, v) with u < v on integer vertices.  A perfect matching
of the line graph L(G) is held, as Abreu et al. (EJC 28(1) P1.7) read it,
as a P3-decomposition of G: a list of pairs (e, f) of edges sharing one
vertex, every edge in exactly one pair.

A Hamiltonian cycle of L(G) containing such a matching is a cyclic order
of the edges of G in which consecutive edges share a vertex and the two
edges of every pair are consecutive.  `extends` decides by exact search
whether one exists and returns it; `check_cycle` rechecks a returned
cycle from scratch, so a wrong search cannot pass off a false witness.
"""
# Standard Library
import itertools
from collections import deque
from math import prod


def norm(edges):
    return [tuple(sorted(e)) for e in edges]


def vertices(edges):
    return sorted({x for e in edges for x in e})


def degrees(edges):
    out = {}
    for e in edges:
        for x in e:
            out[x] = out.get(x, 0) + 1
    return out


def is_simple(edges):
    return (all(u != v for u, v in edges)
            and len(set(norm(edges))) == len(edges))


def connected(edges, drop_vertices=(), drop_edges=()):
    """Is the graph connected after deleting these vertices or edges?"""
    gone, cut = set(drop_vertices), set(drop_edges)
    keep = [e for i, e in enumerate(edges)
            if i not in cut and not set(e) & gone]
    pts = [p for p in vertices(edges) if p not in gone]
    adj = {p: [] for p in pts}
    for u, v in keep:
        adj[u].append(v)
        adj[v].append(u)
    seen, todo = {pts[0]}, deque([pts[0]])
    while todo:
        for w in adj[todo.popleft()]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen) == len(pts)


def small_edge_cuts(edges, most):
    """(sets tried, sets that disconnect) over all edge sets of size
    1 .. most."""
    tried = cuts = 0
    for size in range(1, most + 1):
        for c in itertools.combinations(range(len(edges)), size):
            tried += 1
            cuts += not connected(edges, drop_edges=c)
    return tried, cuts


def vertex_cuts(edges, size):
    return [c for c in itertools.combinations(vertices(edges), size)
            if not connected(edges, drop_vertices=c)]


def cycle_edges(order):
    n = len(order)
    return {tuple(sorted((order[i], order[(i + 1) % n]))) for i in range(n)}


def is_ham_cycle(edges, order):
    return (sorted(order) == vertices(edges)
            and cycle_edges(order) <= set(norm(edges)))


def line_graph(edges):
    """The edges of L(G), on the edge indices of G."""
    return [(i, j) for i, j in itertools.combinations(range(len(edges)), 2)
            if set(edges[i]) & set(edges[j])]


def is_p3_decomposition(edges, pairs):
    used = sorted(x for p in pairs for x in p)
    return (used == list(range(len(edges)))
            and all(len(set(edges[i]) & set(edges[j])) == 1
                    for i, j in pairs))


def index_pairs(edges, named):
    """Pairs given by edge names ((u, v), (w, x)), turned into indices."""
    index = {e: i for i, e in enumerate(norm(edges))}
    return [(index[tuple(sorted(a))], index[tuple(sorted(b))])
            for a, b in named]


def check_cycle(edges, pairs, cycle):
    """Is `cycle` a Hamiltonian cycle of L(G) keeping every pair whole?"""
    m = len(edges)
    if sorted(cycle) != list(range(m)):
        return False
    pos = {e: i for i, e in enumerate(cycle)}
    return (all(set(edges[cycle[i]]) & set(edges[cycle[(i + 1) % m]])
                for i in range(m))
            and all((pos[a] - pos[b]) % m in (1, m - 1) for a, b in pairs))


class Decider:
    """Exact search for a Hamiltonian cycle of L(G) through a matching.

    Pair 0 comes first, entered at its first edge.  Each step appends an
    unused pair, entered at an edge touching the current last edge and
    left by its partner.  The cycle closes when every pair is used and
    the last edge touches the first.  A state (pairs used, last edge)
    that cannot be completed is remembered and never tried again, so the
    search is exhaustive.
    """

    def __init__(self, edges, pairs):
        self.edges, self.pairs = edges, pairs
        self.touch = [set() for _ in edges]
        for i, j in line_graph(edges):
            self.touch[i].add(j)
            self.touch[j].add(i)
        self.pair_of = {}
        for k, (a, b) in enumerate(pairs):
            self.pair_of[a] = (k, b)
            self.pair_of[b] = (k, a)
        self.full = (1 << len(pairs)) - 1
        self.dead = set()
        self.nodes = 0

    def __call__(self):
        a, b = self.pairs[0]
        seq = [a, b]
        return seq if self.search(1, b, seq, a) else None

    def search(self, used, last, seq, first):
        self.nodes += 1
        if used == self.full:
            return first in self.touch[last]
        if (used, last) in self.dead:
            return False
        for x in self.touch[last]:
            k, y = self.pair_of[x]
            if used >> k & 1:
                continue
            seq += [x, y]
            if self.search(used | 1 << k, y, seq, first):
                return True
            del seq[-2:]
        self.dead.add((used, last))
        return False


def extends(edges, named):
    """A checked Hamiltonian cycle of L(G) through the named pairs, or
    None when none exists."""
    pairs = index_pairs(edges, named)
    assert is_p3_decomposition(edges, pairs)
    out = Decider(edges, pairs)()
    if out is not None:
        assert check_cycle(edges, pairs, out)
    return out


def spanning_tree(edges):
    """(vertices from the root outward, parent edge of each non-root)."""
    pts = vertices(edges)
    at = {p: [] for p in pts}
    for i, (u, v) in enumerate(edges):
        at[u].append((i, v))
        at[v].append((i, u))
    root = pts[0]
    order, up, todo = [root], {}, deque([root])
    while todo:
        u = todo.popleft()
        for i, w in at[u]:
            if w != root and w not in up:
                up[w] = i
                order.append(w)
                todo.append(w)
    assert len(order) == len(pts), 'graph not connected'
    return order, up


def even_assignments(edges):
    """Every choice of an end (a centre) for each edge leaving an even
    number of edges at each vertex.  Edges off a spanning tree are free;
    tree edges are then forced from the leaves up (the proof of
    Lemma 2.1 of the paper)."""
    order, up = spanning_tree(edges)
    tree = set(up.values())
    free = [i for i in range(len(edges)) if i not in tree]
    for bits in itertools.product((0, 1), repeat=len(free)):
        cen, count = {}, {p: 0 for p in order}
        for i, b in zip(free, bits):
            cen[i] = edges[i][b]
            count[cen[i]] += 1
        for v in reversed(order[1:]):
            i = up[v]
            w = edges[i][0] if edges[i][1] == v else edges[i][1]
            cen[i] = v if count[v] % 2 else w
            count[cen[i]] += 1
        if count[order[0]] % 2 == 0:
            yield cen


def double_factorial(c):
    """(c - 1)!!: the number of ways to pair c objects, c even."""
    return prod(range(c - 1, 0, -2))


def count_p3(edges):
    """The number of P3-decompositions of G: over the even assignments,
    the product of the pairings at each vertex."""
    total = 0
    for cen in even_assignments(edges):
        at = {}
        for c in cen.values():
            at[c] = at.get(c, 0) + 1
        total += prod(double_factorial(c) for c in at.values())
    return total


def pairings(items):
    """Every split of an even list into unordered pairs."""
    if not items:
        yield []
        return
    a, rest = items[0], items[1:]
    for k in range(len(rest)):
        for more in pairings(rest[:k] + rest[k + 1:]):
            yield [(a, rest[k])] + more


def p3_decompositions(edges):
    """Every P3-decomposition of G, as index pairs."""
    for cen in even_assignments(edges):
        at = {}
        for i, c in cen.items():
            at.setdefault(c, []).append(i)
        groups = [list(pairings(sorted(v))) for v in at.values()]
        for parts in itertools.product(*groups):
            yield [p for part in parts for p in part]


def first_p3(edges):
    return next(p3_decompositions(edges))


# The family F(k_L, k_R) of Section 2.  Vertices 4, 5 are the left
# ports, 6, 7 the middle vertices, 8, 9 the right ports.  The left inner
# vertices a_0 .. a_{k_L - 1} are 0, 1, 2, 3 and then 10 + k_R onward; the
# right inner vertices b_i are 10 + i.  So F(4, 4) is F_14 as labelled in
# the paper.
LEFT_PORTS, MIDDLE, RIGHT_PORTS = (4, 5), (6, 7), (8, 9)
CROSSED = (((4, 6), (6, 9)), ((5, 6), (6, 8)), ((4, 7), (7, 8)),
           ((5, 7), (7, 9)))
MIRROR = (((4, 6), (6, 8)), ((5, 6), (6, 9)), ((4, 7), (7, 9)),
          ((5, 7), (7, 8)))
CONTROL = (((4, 6), (5, 6)), ((6, 8), (6, 9)), ((4, 7), (5, 7)),
           ((7, 8), (7, 9)))


def block_inner(k):
    """K_4 for k = 4, else the circulant C_k(1, 2) minus {0, 1}, {2, 3}."""
    if k == 4:
        return list(itertools.combinations(range(4), 2))
    out = {tuple(sorted((i, (i + d) % k))) for i in range(k) for d in (1, 2)}
    return sorted(out - {(0, 1), (2, 3)})


def labels(k_l, k_r):
    a = [i if i < 4 else 10 + k_r + i - 4 for i in range(k_l)]
    b = [10 + i for i in range(k_r)]
    return a, b


def middle_edges():
    return [(p, c) for p in LEFT_PORTS for c in MIDDLE] + \
        [(c, p) for c in MIDDLE for p in RIGHT_PORTS]


def family_parts(k_l, k_r):
    """(edges, port pairs, left inner edges, right inner edges)."""
    a, b = labels(k_l, k_r)
    left = [tuple(sorted((a[i], a[j]))) for i, j in block_inner(k_l)]
    right = [tuple(sorted((b[i], b[j]))) for i, j in block_inner(k_r)]
    ports = [((4, a[0]), (4, a[1])), ((5, a[2]), (5, a[3])),
             ((8, b[0]), (8, b[1])), ((9, b[2]), (9, b[3]))]
    edges = left + right + middle_edges() + [e for p in ports for e in p]
    return norm(edges), ports, left, right


def family(k_l, k_r):
    return family_parts(k_l, k_r)[0]


def matching(k_l, k_r, middle=CROSSED):
    """Port pairs, the given middle pairs, and the first P3-decomposition
    found of each block, as named edge pairs."""
    edges, ports, left, right = family_parts(k_l, k_r)
    inner = [(part[i], part[j]) for part in (left, right)
             for i, j in first_p3(part)]
    return ports + list(middle) + inner


def block_paths(k):
    """Two edge-disjoint Hamiltonian paths of the block's inner graph
    covering all its edges (Lemma 3.1 of the paper)."""
    if k == 4:
        return [1, 0, 2, 3], [0, 3, 1, 2]
    if k % 2:
        return ([1, 2, 0] + list(range(k - 1, 2, -1)),
                list(range(2, k, 2)) + list(range(1, k, 2)) + [0])
    return ([0, k - 1, 1, 2] + list(range(4, k - 1, 2))
            + list(range(k - 3, 2, -2)),
            [1] + list(range(3, k - 2)) + [k - 1, k - 2, 0, 2])


def oriented(path):
    """The path read from its {0, 1} end to its {2, 3} end."""
    return path if path[0] in (0, 1) else path[::-1]


def two_cycles(k_l, k_r):
    """The two edge-disjoint Hamiltonian cycles H1, H2 of F(k_L, k_R)."""
    a, b = labels(k_l, k_r)
    p1, p2 = [oriented(p) for p in block_paths(k_l)]
    q1, q2 = [oriented(p) for p in block_paths(k_r)]
    h1 = [4] + [a[i] for i in p1] + [5, 6, 8] + [b[i] for i in q1] + [9, 7]
    h2 = ([5] + [a[i] for i in p2[::-1]] + [4, 6, 9]
          + [b[i] for i in q2[::-1]] + [8, 7])
    return h1, h2


# The ring of blocks R_r of Section 2.
def hub_graph(r):
    """(k, edges) of the hub graph H on the hubs 0 .. k-1."""
    if r % 4 in (1, 2):
        k = r - 1
        return k, list(itertools.combinations(range(k), 2))
    k = r + 1
    cyc = cycle_edges(list(range(k)))
    return k, [e for e in itertools.combinations(range(k), 2)
               if e not in cyc]


def ring_block(r):
    """(b, edges, p, q) of the block B on 0 .. b-1."""
    if r % 4 in (1, 2):
        b = r + 1
        return b, [e for e in itertools.combinations(range(b), 2)
                   if e != (0, 1)], 0, 1
    b = r + 3
    gone = cycle_edges(list(range(b))) | {(0, 2)}
    return b, [e for e in itertools.combinations(range(b), 2)
               if e not in gone], 0, 2


def ring_block_path(r):
    """The Hamiltonian p-q path of the block given in Section 3."""
    b, _, p, q = ring_block(r)
    if r % 4 in (1, 2):
        return [p] + list(range(2, b)) + [q]
    return [0] + list(range(4, b - 1, 2)) + list(range(1, b, 2)) + [2]


def ring(r):
    """(edges, hub pairs, H edges, block edge lists, (k, b)).

    Hub i is vertex i; block i occupies k + i*b .. k + i*b + b - 1.  The
    cut edges are u_i p_i and q_i u_{i+1}; the hub pair at u_i is
    (q_{i-1} u_i, u_i p_i).
    """
    k, h = hub_graph(r)
    b, be, p, q = ring_block(r)
    edges, blocks, cuts = list(h), [], []
    for i in range(k):
        off = k + i * b
        blocks.append([(off + x, off + y) for x, y in be])
        cuts.append(((i, off + p), (off + q, (i + 1) % k)))
        edges += blocks[-1] + list(cuts[-1])
    hubs = [(cuts[i - 1][1], cuts[i][0]) for i in range(k)]
    return norm(edges), hubs, h, blocks, (k, b)


def ring_order(r):
    """A Hamiltonian cycle of R_r: u_0, B_0 from p to q, u_1, ..."""
    k, b = ring(r)[4]
    path = ring_block_path(r)
    return [x for i in range(k) for x in [i] + [k + i * b + y for y in path]]


def ring_sizes(r):
    """(k, b, vertices, edges) of R_r from the parts, without building
    it: k(b + 1) vertices and |E(H)| + k(|E(B)| + 2) edges."""
    k, h = hub_graph(r)
    b, be, _, _ = ring_block(r)
    return k, b, k * (b + 1), len(h) + k * (len(be) + 2)


def ham_cycles(edges):
    """Every Hamiltonian cycle of G, each once, as a cyclic vertex order."""
    pts = vertices(edges)
    adj = {p: set() for p in pts}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    start, n, out = pts[0], len(pts), {}
    path, seen = [start], {start}

    def grow():
        u = path[-1]
        if len(path) == n:
            if start in adj[u]:
                out.setdefault(frozenset(cycle_edges(path)), list(path))
            return
        for w in sorted(adj[u] - seen):
            path.append(w)
            seen.add(w)
            grow()
            path.pop()
            seen.discard(w)

    grow()
    return list(out.values())


def cycle_witness(edges, pairs, order):
    """A Hamiltonian cycle of L(G) through the pairs, built along the
    Hamiltonian cycle `order` of G, or None.

    Between the cycle edges h_{i-1} and h_i at v_i, list the other pairs
    centred at v_i: the partner of h_{i-1} first, the partner of h_i
    last, pairs of two non-cycle edges between.  This fails only when
    h_{i-1} and h_i are paired with each other and v_i centres another
    pair.  The caller rechecks the result with check_cycle.
    """
    n = len(order)
    index = {e: i for i, e in enumerate(norm(edges))}
    h = [index[tuple(sorted((order[i], order[(i + 1) % n])))]
         for i in range(n)]
    on_h = set(h)
    partner = {}
    for a, b in pairs:
        partner[a], partner[b] = b, a
    at = {v: [] for v in order}
    for a, b in pairs:
        if a not in on_h or b not in on_h:
            at[(set(edges[a]) & set(edges[b])).pop()].append((a, b))
    out = []
    for i in range(n):
        before, after = h[i - 1], h[i]
        first, middle, last = [], [], []
        for a, b in at[order[i]]:
            if a in on_h or b in on_h:
                x, hx = (b, a) if a in on_h else (a, b)
                (first if hx == before else last).append(x)
            else:
                middle += [a, b]
        if partner[before] == after and (first or middle or last):
            return None
        out += first + middle + last + [after]
    return out


def decide_all(edges):
    """(matchings, by witness, by exact search, failing matchings) over
    every P3-decomposition of G; every witness is rechecked."""
    cycles = ham_cycles(edges)
    total = witnessed = searched = 0
    failing = []
    for pairs in p3_decompositions(edges):
        total += 1
        for order in cycles:
            cyc = cycle_witness(edges, pairs, order)
            if cyc is not None:
                assert check_cycle(edges, pairs, cyc)
                witnessed += 1
                break
        else:
            searched += 1
            found = Decider(edges, pairs)()
            if found is None:
                failing.append(pairs)
            else:
                assert check_cycle(edges, pairs, found)
    return total, witnessed, searched, failing
