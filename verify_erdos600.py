#!/usr/bin/env python3
"""Verify M_k(13) = 30, 39, 45, 53, 56 for k = 1..5 (Erdos #600).

M_k(n) = largest number of edges in an n-vertex graph in which every
edge lies in at least 1 and at most k triangles (the "book size" of
every edge is between 1 and k).  In the notation e(n, r) = M_{r-1}(n)+1
used on erdosproblemaday.com, these are e(13, r) = 31, 40, 46, 54, 57
for r = 2..6.

Claim: M_1(13) = 30, M_2(13) = 39, M_3(13) = 45, M_4(13) = 53,
M_5(13) = 56.
- Lower bounds: the explicit witnesses below (for k = 5 the complete
  3-partite graph K_{4,4,5}); every edge is checked directly.
- Upper bounds: SAT.  For each k, no graph on 13 vertices with one
  edge more than the claimed value has all book sizes in [1, k].
  Split by the maximum degree D (bounded below by the average degree):
  by relabelling, vertex 0 has degree D with neighbours exactly 1..D,
  every degree is <= D, and degrees are nonincreasing inside the
  neighbour group {1..D} and inside the non-neighbour group
  {D+1..12} (permute within each group).  The hardest cases are split
  further by e(N), the edges inside N = {1..D} (each neighbour v of 0
  has between 1 and k neighbours inside N, the book size of edge 0v,
  so D/2 <= e(N) <= kD/2), and by e(R), the edges inside the remaining
  vertices.  Every case listed in main() is UNSAT; together the cases
  cover every possible maximum degree.

Encoding: edge variables x_uv; triangle variables t_uvw equivalent to
the three edges; for each edge uv, at least one incident triangle
variable if x_uv, and no k+1 incident triangle variables together
with x_uv (book size <= k); total edges >= target; degree caps and
the degree orderings above (sequential-counter cardinality encodings).

Controls: the same encoding with >= 39 edges, k = 2, D = 7 is SAT and
the model graph is rechecked directly (encoding is not vacuous);
adding edge (0, 8) to the k = 2 witness creates edges in 3 and 4
triangles, caught by the direct checker, which also flags a 2-edge
path (book size 0).

Requires python-sat (pip install python-sat).  Uses Kissat if
available, else CaDiCaL.  Runtime with Kissat about 7 minutes.
"""
import itertools
import sys
import time

N, K = 13, 2
WITNESS = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
           (1, 3), (1, 7), (1, 9), (1, 10), (1, 12),
           (2, 4), (2, 5), (2, 8), (2, 9), (2, 10),
           (3, 4), (3, 8), (3, 10), (3, 11),
           (4, 9), (4, 11), (4, 12),
           (5, 6), (5, 10), (5, 12),
           (6, 7), (6, 8), (6, 11), (6, 12),
           (7, 8), (7, 9), (8, 9), (8, 10), (8, 11),
           (9, 12), (10, 12), (11, 12)]
WITNESSES = {
    1: [(0, 2), (0, 5), (0, 6), (0, 7), (0, 9), (0, 11), (1, 3), (1, 5),
        (1, 6), (1, 9), (1, 10), (1, 12), (2, 4), (2, 8), (2, 9),
        (2, 10), (2, 12), (3, 4), (3, 7), (3, 8), (3, 9), (3, 11),
        (4, 7), (4, 10), (5, 7), (5, 12), (6, 10), (6, 11), (8, 11),
        (8, 12)],
    2: WITNESS,
    3: [(0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (0, 11), (0, 12),
        (1, 3), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 12),
        (2, 3), (2, 5), (2, 6), (2, 7), (2, 10), (2, 11), (2, 12),
        (3, 4), (3, 6), (3, 7), (3, 10), (4, 5), (4, 6), (4, 8),
        (4, 9), (4, 10), (5, 7), (5, 9), (5, 10), (5, 11), (6, 8),
        (6, 9), (6, 11), (7, 8), (7, 9), (8, 10), (8, 11), (9, 11),
        (9, 12), (10, 12), (11, 12)],
    4: [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
        (0, 9), (1, 3), (1, 6), (1, 7), (1, 8), (1, 10), (1, 11),
        (1, 12), (2, 3), (2, 6), (2, 7), (2, 8), (2, 10), (2, 11),
        (2, 12), (3, 4), (3, 9), (3, 10), (3, 11), (3, 12), (4, 6),
        (4, 7), (4, 8), (4, 10), (4, 11), (4, 12), (5, 6), (5, 7),
        (5, 8), (5, 9), (5, 10), (5, 11), (5, 12), (6, 10), (6, 11),
        (6, 12), (7, 10), (7, 11), (7, 12), (8, 10), (8, 11),
        (8, 12), (9, 10), (9, 11), (9, 12)],
    # complete 3-partite K_{4,4,5}: book size of an edge = size of the
    # third part, so 4 or 5
    5: [(u, v) for u in range(13) for v in range(u + 1, 13)
        if (u < 4) != (v < 4) or (4 <= u < 8) != (4 <= v < 8)],
}
VALUES = {1: 30, 2: 39, 3: 45, 4: 53, 5: 56}


def bad_edges(edges, n=N, k=K):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return [(u, v, len(adj[u] & adj[v])) for u, v in edges
            if not 1 <= len(adj[u] & adj[v]) <= k]


def check_witness():
    for k, wit in sorted(WITNESSES.items()):
        assert len(wit) == VALUES[k], (k, len(wit))
        assert len(set(wit)) == VALUES[k]
        bad = bad_edges(wit, N, k)
        assert not bad, f"k={k} witness has bad edges {bad}"
        print(f"witness k={k}: {VALUES[k]} edges, every book size "
              f"in [1,{k}]")
    # sensitivity controls
    assert bad_edges(WITNESS + [(0, 8)]), "adding (0,8) not caught"
    assert bad_edges([(0, 1), (1, 2)]), "book-size-0 path not caught"
    print("sensitivity controls caught")


def build_cnf(n, k, target, D, eN=None, eR=None):
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF, IDPool
    pool = IDPool()
    cnf = CNF()

    def X(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('x', u, v))

    def T(tri):
        return pool.id(('t',) + tri)

    for tri in itertools.combinations(range(n), 3):
        tv = T(tri)
        es = [X(*e) for e in itertools.combinations(tri, 2)]
        for e in es:
            cnf.append([-tv, e])
        cnf.append([-e for e in es] + [tv])
    for u, v in itertools.combinations(range(n), 2):
        ts = [T(tuple(sorted((u, v, w)))) for w in range(n)
              if w not in (u, v)]
        cnf.append([-X(u, v)] + ts)                    # book size >= 1
        for sub in itertools.combinations(ts, k + 1):  # book size <= k
            cnf.append([-t for t in sub] + [-X(u, v)])
    edges = [X(u, v) for u, v in itertools.combinations(range(n), 2)]
    cnf.extend(CardEnc.atleast(lits=edges, bound=target, vpool=pool,
                               encoding=EncType.seqcounter).clauses)
    # vertex 0: degree exactly D, neighbours 1..D; D is the max degree
    for v in range(1, n):
        cnf.append([X(0, v)] if v <= D else [-X(0, v)])
    for v in range(1, n):
        deg = [X(v, u) for u in range(n) if u != v]
        cnf.extend(CardEnc.atmost(lits=deg, bound=D, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    # degrees nonincreasing inside each group
    for group in (list(range(1, D + 1)), list(range(D + 1, n))):
        for a, b in zip(group, group[1:]):
            da = [X(a, u) for u in range(n) if u != a]
            db = [X(b, u) for u in range(n) if u != b]
            # deg(a) >= deg(b)  <=>  sum(da) + sum(not db) >= n-1
            cnf.extend(CardEnc.atleast(
                lits=da + [-x for x in db], bound=n - 1, vpool=pool,
                encoding=EncType.seqcounter).clauses)
    if eN is not None:
        inner = [X(u, v) for u, v in itertools.combinations(
            range(1, D + 1), 2)]
        cnf.extend(CardEnc.equals(lits=inner, bound=eN, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    if eR is not None:
        inner = [X(u, v) for u, v in itertools.combinations(
            range(D + 1, n), 2)]
        cnf.extend(CardEnc.equals(lits=inner, bound=eR, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    return cnf, X


def solve_case(Solver, n, k, target, D, eN=None, eR=None):
    cnf, X = build_cnf(n, k, target, D, eN, eR)
    t0 = time.time()
    with Solver(bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve()
        model = set(solver.get_model()) if sat else None
    dt = time.time() - t0
    label = f"D={D}" + ("" if eN is None else f" e(N)={eN}") + \
        ("" if eR is None else f" e(R)={eR}")
    print(f"  target>={target} {label}: "
          f"{'SAT' if sat else 'UNSAT'} ({dt:.1f}s)", flush=True)
    if sat:
        sel = [e for e in itertools.combinations(range(n), 2)
               if X(*e) in model]
        assert len(sel) >= target and not bad_edges(sel, n, k), sel
    return sat


def main():
    check_witness()
    import pysat.solvers as solvers
    Solver = getattr(solvers, "Kissat404", None) or solvers.Cadical195
    print(f"solver: {Solver.__name__}")
    # positive control: 39 edges, k = 2, D = 7 must be SAT
    assert solve_case(Solver, N, K, 39, 7), "control case unexpectedly UNSAT"
    # upper bounds: one edge more than each value is impossible.
    # Cases are (k, D, e(N), e(R)); D ranges over every maximum degree
    # compatible with the average degree at the target.
    cases = []
    for D in range(5, 13):                       # k=1, target 31
        cases.append((1, D, None, None))
    for D in range(8, 13):                       # k=2, target 40
        cases.append((2, D, None, None))
    for eN in (4, 5):
        cases.append((2, 7, eN, None))
    for eN in (6, 7):
        for eR in range(0, 11):
            cases.append((2, 7, eN, eR))
    for D in range(9, 13):                       # k=3, target 46
        cases.append((3, D, None, None))
    for eN in range(4, 13):
        for eR in range(0, 7):
            cases.append((3, 8, eN, eR))
    for D in range(8, 13):                       # k=4, target 54
        cases.append((4, D, None, None))
    for D in range(10, 13):                      # k=5, target 57
        cases.append((5, D, None, None))
    for eN in range(4, 21):
        for eR in range(0, 4):
            cases.append((5, 9, eN, eR))
    for k, D, eN, eR in cases:
        target = VALUES[k] + 1
        print(f"k={k} target>={target}:", flush=True)
        assert not solve_case(Solver, N, k, target, D, eN, eR), \
            f"{target}-edge graph found for k={k} D={D} e(N)={eN} e(R)={eR}"
    print("PASS: M_k(13) = 30, 39, 45, 53, 56 for k = 1..5 "
          "(equivalently e(13,r) = 31, 40, 46, 54, 57 for r = 2..6)")


if __name__ == "__main__":
    main()
