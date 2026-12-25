# Erdős #600 — M_k(13) = 30, 39, 45, 53, 56 for k = 1..5

Let M_k(n) be the largest number of edges in an n-vertex graph in which
every edge lies in at least 1 and at most k triangles (Erdős problem
#600; the same function appears in #80). In the notation
e(n, r) = M_{r-1}(n) + 1 used on erdosproblemaday.com, the claim below
is e(13, r) = 31, 40, 46, 54, 57 for r = 2..6.

## Claim

**M_1(13) = 30, M_2(13) = 39, M_3(13) = 45, M_4(13) = 53,
M_5(13) = 56.**

Context located on 25 Dec 2026: exact rows up to n = 10 in the site's
#600 report, the n = 11 row in submission cuy75w
(21, 30, 36, 40, 42, 45, 48, 50, 55 for k = 1..9) and the n = 12 row
in submission me24gk (27, 36, 40, 48, 48, 54, 55, 60, 60, 66 for
k = 1..10, VERIFIED 24 Dec 2026; that row was already in Alp
Albayrak's public repository erdos-kucuk-degerler). No n = 13 value
was located on 25 Dec 2026 (web search, including a code search of
Albayrak's repository that day; a search miss is not proof of
novelty, and that repository should be re-checked before submitting,
since it contained the n = 11 and n = 12 rows before the site
submissions claiming them). The k = 1 column is OEIS A400028
(M_1(n) = 3a(n)); M_1(13) = 30 may already be recorded there and is
included as part of the row, not claimed as new on its own.

## Proof outline

- Lower bounds: explicit witnesses in `verify_erdos600.py` (for k = 5
  the complete 3-partite graph K_{4,4,5}, whose edges lie in 4 or 5
  triangles), each checked directly: every edge lies in between 1
  and k triangles.
- Upper bounds: SAT. For each k, suppose a graph on 13 vertices has
  at least one edge more than the claimed value with every book size
  in [1, k]. Its maximum degree D is at least the average degree.
  Relabel so vertex 0 has degree D with neighbours exactly 1..D, cap
  all degrees at D, and order degrees nonincreasingly inside the
  neighbour group and inside the non-neighbour group (permuting
  within each group). The hardest cases (k = 2, D = 7; k = 3, D = 8;
  k = 5, D = 9) are split further by e(N), the edges inside the
  neighbour set N — each neighbour v of 0 has between 1 and k
  neighbours inside N, that count being the book size of edge 0v —
  and by e(R), the edges inside the remaining vertices. Encoding:
  edge variables, triangle variables equivalent to their three
  edges, book-size constraints per edge, total edges at least the
  target, and the symmetry breaking above. All 180 cases are UNSAT
  (Kissat; CaDiCaL fallback).

Scope: five exact finite values (the first five cells of the n = 13
row); the asymptotic questions of #600 are untouched, and cells
k ≥ 6 at n = 13 are not determined here.

## Verification

```
pip install python-sat
python3 verify_erdos600.py
```

About 7 minutes with Kissat. It checks the five witnesses and
sensitivity controls directly, runs a positive SAT control
(k = 2, ≥ 39 edges, D = 7 is satisfiable and the model is rechecked),
then the 180 UNSAT cases.

## Disclosure

Search, proof encoding and text were produced with AI assistance
(Muse Spark, Meta), authorised by Aleznox, who did not personally
check the mathematics. No peer review. MIT licence.
