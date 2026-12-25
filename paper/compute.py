"""Reproduce the finite graph checks and emit their exact values."""

# Standard Library
from functools import lru_cache
from itertools import product
from math import comb

# First Party
import pmhgraphs as graph
from ouropen_emit import Emitter


def instant_witness():
    from pmhgraphs import CONTROL, CROSSED, MIRROR
    from pmhgraphs import extends, family, matching
    G = family(4, 4)
    for middle in (CROSSED, MIRROR):
        assert extends(G, matching(4, 4, middle)) is None
    cycle = extends(G, matching(4, 4, CONTROL))
    assert cycle is not None


def matching_count(edges):
    """Pair the least remaining vertex and memoize the residual vertex set."""
    neighbors = [0] * len(graph.vertices(edges))
    for left, right in edges:
        neighbors[left] |= 1 << right
        neighbors[right] |= 1 << left

    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        first = mask & -mask
        rest = mask ^ first
        choices = neighbors[first.bit_length() - 1] & rest
        total = 0
        while choices:
            partner = choices & -choices
            total += count(rest ^ partner)
            choices ^= partner
        return total

    return count((1 << len(neighbors)) - 1)


def check_host(e, edges):
    order = len(graph.vertices(edges))
    size = len(edges)
    line = graph.line_graph(edges)
    e.emit('f14_vertices', order)
    e.emit('f14_edges', size)
    e.emit('line_vertices', len(graph.vertices(line)))
    e.emit('line_edges', len(line))
    e.check('host_and_line_sizes',
            graph.is_simple(edges) and set(graph.degrees(edges).values()) == {4}
            and size == order * 2 and size == len(graph.vertices(line))
            and len(line) == sum(comb(d, 2)
                                 for d in graph.degrees(edges).values()))
    tested, disconnected = graph.small_edge_cuts(edges, 3)
    e.emit('deletions', tested)
    e.check('survives_deletions', not disconnected and
            tested == sum(comb(size, k) for k in range(1, 4)))
    cycles = graph.ham_cycles(edges)
    e.emit('host_cycles', len(cycles))
    e.check('distinct_host_cycles',
            all(graph.is_ham_cycle(edges, cycle) for cycle in cycles) and
            len({frozenset(graph.cycle_edges(c)) for c in cycles}) ==
            len(cycles))
    total = matching_count(line)
    e.emit('f14_total', total, tex=f'{total:,}')
    e.check('independent_matching_counts', total == graph.count_p3(edges))


def form_key(pairs):
    return frozenset(frozenset(tuple(sorted(edge)) for edge in pair)
                     for pair in pairs)


def check_middle(e):
    edges, ports, left, right = graph.family_parts(4, 4)
    options = [list(graph.pairings([edge for edge in graph.middle_edges()
                                    if v in edge])) for v in (6, 7)]
    e.emit('local_pairings', len(options[0]))
    joint = list(product(*options))
    e.emit('joint_pairings', len(joint))
    bad = {form_key(a + b) for a, b in joint
           if graph.extends(edges, graph.matching(4, 4, a + b)) is None}
    e.emit('bad_pairings', len(bad))
    e.check('joint_middle_classification',
            len(options[0]) == len(options[1]) == 3 and
            bad == {form_key(graph.CROSSED), form_key(graph.MIRROR)})

    def decompositions(block):
        return [[(block[i], block[j]) for i, j in decomp]
                for decomp in graph.p3_decompositions(block)]

    blocks = list(product(decompositions(left), decompositions(right)))
    seen = set()
    for key, middle in [('crossed', graph.CROSSED), ('mirror', graph.MIRROR)]:
        failed = 0
        for a, b in blocks:
            pairs = ports + list(middle) + a + b
            seen.add(form_key(pairs))
            failed += graph.extends(edges, pairs) is None
        e.check(f'all_{key}_fail', failed == len(blocks))
        e.emit(key, failed)
    e.emit('f14_fail', len(seen))
    e.check('distinct_forms',
            len(seen) == len(bad) * graph.count_p3(left) * graph.count_p3(right))


def check_families(e):
    base = len(graph.vertices(graph.family(4, 4)))
    orders = range(base, base + 5)
    checked = 0
    for n in orders:
        for left in range(4, n - 6 - 3):
            right = n - 6 - left
            edges = graph.family(left, right)
            cycles = graph.two_cycles(left, right)
            a, b = map(graph.cycle_edges, cycles)
            e.check(f'family_{left}_{right}',
                    len(graph.vertices(edges)) == n and
                    graph.is_simple(edges) and
                    set(graph.degrees(edges).values()) == {4} and
                    all(graph.is_ham_cycle(edges, c) for c in cycles) and
                    a.isdisjoint(b) and a | b == set(edges) and
                    all(graph.extends(edges, graph.matching(left, right, form))
                        is None for form in (graph.CROSSED, graph.MIRROR)) and
                    graph.extends(edges, graph.matching(left, right,
                                                        graph.CONTROL))
                    is not None)
            checked += 1
    e.emit('family_splits', checked)
    e.emit('first_order', min(orders))
    e.emit('last_order', max(orders))
    e.check('every_ordered_split', checked == comb(len(orders) + 1, 2))
    for k in range(4, 8):
        edges = graph.block_inner(k)
        count = graph.count_p3(edges)
        e.emit(f'block{k}', count)
        e.check(f'block_count_{k}',
                count == matching_count(graph.line_graph(edges)))


def check_ring(r, sizes):
    edges, hubs, hub_edges, blocks, (h, b) = graph.ring(r)
    if (h, b, len(graph.vertices(edges)), len(edges)) != sizes:
        return False
    named = list(hubs)
    for part in [hub_edges] + blocks:
        named += [(part[i], part[j]) for i, j in graph.first_p3(part)]
    for i, block in enumerate(blocks):
        inside = set(graph.vertices(block))
        boundary = {edge for edge in edges if len(inside.intersection(edge)) == 1}
        cuts = {tuple(sorted(hubs[i][1])), tuple(sorted(hubs[(i + 1) % h][0]))}
        if boundary != cuts or not graph.connected(block):
            return False
        if not graph.connected(edges, drop_vertices=inside):
            return False
    return (graph.is_simple(edges) and set(graph.degrees(edges).values()) == {r}
            and graph.is_ham_cycle(edges, graph.ring_order(r))
            and graph.is_p3_decomposition(edges, graph.index_pairs(edges, named)))


def check_rings(e):
    built = 0
    for r in (k for k in range(5, 15) if k % 4):
        sizes = graph.ring_sizes(r)
        h, b, vertices, edges = sizes
        e.check(f'ring_size_{r}', vertices == h * (b + 1)
                and r * vertices == 2 * edges and edges % 2 == 0)
        for label, value in zip(('degree', 'h', 'b', 'v', 'e'), (r,) + sizes):
            e.emit(f'ring{r}_{label}', value)
        if r <= 11:
            e.check(f'ring_structure_{r}', check_ring(r, sizes))
            built += 1
    e.emit('rings_built', built)


def main():
    e = Emitter()
    instant_witness()
    e.check('instant_witness', True)  # All three assertions returned.
    check_host(e, graph.family(4, 4))
    check_middle(e)
    check_families(e)
    check_rings(e)
    e.save()


if __name__ == '__main__':
    main()
