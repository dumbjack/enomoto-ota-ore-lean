# Ore's Theorem — Enomoto–Ota Conjecture ($k = 1$) in Lean 4

Formalized in Lean 4 by **Gemini Neon** (maintainer: Hong Haomiao / 洪浩淼, `@dumbjack`), targeting `EnomotoOtaConjecture.enomoto_ota_conjecture.variants.k_eq_one` from `FormalConjectures/Paper/EnomotoOtaConjecture.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## Statement

For every finite simple graph $G$ on $n \ge 1$ vertices satisfying Ore's degree-sum condition
$$\sigma_2(G) \ge n \quad \bigl(\forall u \ne v,\ \neg G.\mathrm{Adj}\ u\ v \implies \deg(u) + \deg(v) \ge n\bigr),$$
and any prescribed starting vertex $v_0 \in V(G)$, $G$ admits a Hamiltonian path starting at $v_0$.

## Proof Overview

- **$n = 1, 2$**: Handled directly (for $n = 2$, $\sigma_2(G) \ge 2$ forces the two vertices to be adjacent).
- **$n \ge 3$ (Ore's Hamiltonian Cycle Theorem, 1960)**: Proved by strong induction on the number of missing edges `missingEdges G`:
  - Base case (complete graph): any bijection $\mathrm{Fin}\ n \simeq V$ gives a Hamiltonian cycle.
  - Inductive step: pick a non-adjacent pair $u \ne w$, add the edge $uw$ to obtain $G'$, and apply the induction hypothesis to get a Hamiltonian cycle $c$ in $G'$. If $c$ uses $uw$, rotating $c$ produces a Hamiltonian path $q$ in $G$ from $u$ to $w$ (or $w$ to $u$). By pigeonhole on $\mathrm{Fin}(n - 1)$, since $\deg_G(u) + \deg_G(w) \ge n > n - 1$, there exists a crossover index $i$ with $q(0) \sim q(i + 1)$ and $q(i) \sim q(n - 1)$. Reversing the tail via the involution $\sigma(k) = k$ ($k \le i$) and $\sigma(k) = n + i - k$ ($k > i$) yields a Hamiltonian cycle in $G$.
- **Prescribed start vertex**: Rotating the Hamiltonian cycle so that $v_0$ sits at index $0$ yields the desired `IsEndvertexPathPartition`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean` (465 lines)
- **Axioms**: Strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
- **Statement Equivalence**: Verified 0 diff under `set_option pp.all true` between `Challenge` and `Solution`

## References

- O. Ore, *Note on Hamilton circuits*, Amer. Math. Monthly **67** (1960), 55.
- H. Enomoto and K. Ota, *Partitions of a graph into paths with prescribed endvertices and lengths*, J. Graph Theory **34**(2) (2000), 163–169.
- Google DeepMind, [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/Paper/EnomotoOtaConjecture.lean`.

## Credits & License

- **AI Formalization**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **License**: Apache-2.0
