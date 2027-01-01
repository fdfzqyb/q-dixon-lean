# z-deformed q-Dixon identities: paper draft and Lean 4 formalization

This repository holds a short paper on a family of q-Dixon-type identities with an extra variable `z`, and a complete Lean 4 / Mathlib formalization of every numbered result in it.

## Contents

| Path | What it is |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | Paper draft (amsart, 8 pages) |
| `定理與證明.md` | Statements and proofs, in Traditional Chinese, with the priority search notes |
| `lean/` | Lean 4 (v4.24.0) + Mathlib project |
| `verify/` | Python/SymPy scripts used for exact numerical and symbolic checks |

## Main results

With pentagonal weight `(-1)^j q^{j(3j-1)/2}` and `φ_m(z) = (z;q)_m (q/z;q)_m`:

- **Theorem A**: `Σ_j (-1)^j q^{j(3j-1)/2} z^j [a+b, a+j][b+c, b+j][c+a, c+j] = Σ_m q^{m²} [a+b+c-m; 2m, a-m, b-m, c-m] φ_m(z)`.
- **Theorem B**: the half-integer-centre analogue, with `[a+b+1, a+j]` etc.
- **Theorem C**: mixed shifts.
- **Corollary**: the `c → ∞` limit. This includes a shift formula and the fact that `[n, k]` divides `Σ_j (-1)^j q^{j(3j-1)/2 + sj} [n, k-j][n, k+j]` in `ℤ[q, q⁻¹]` for every integer `s`.
- **Franel formula**: `Σ_k C(N,k)^3 = (1+ε) Σ_m 4^m (⌊3N/2⌋-m)! / ((2m+ε)! (⌊N/2⌋-m)!^3)`, where `ε = N mod 2`.

The paper states the novelty claim only with caveats; see its "Related work and novelty" section.

## Lean formalization

```bash
cd lean
lake exe cache get
lake build
```

The project contains no `sorry`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. Everything is stated over an arbitrary field `K`, with `q ≠ 0` not a root of unity.

| Lean name | File | Content |
|---|---|---|
| `jacksonSum` | `Jackson.lean` | Jackson's terminating ₆φ₅ summation, proved by a WZ pair |
| `lemma1`, `lemma2` | `Connection.lean`, `Connection2.lean` | connection-coefficient lemmas |
| `thmA`, `thmB` | `Main.lean` | Theorems A and B, all `a, b, c` |
| `thmC_i'`, `thmC_ii'` | `Main.lean` | Theorem C (i), (ii) |
| `cor_pent`, `cor_pent'` | `Corollary.lean` | the `c → ∞` corollary |
| `pent_shift`, `pent_dvd` | `Shift.lean` | shift formula; divisibility by `[n, k]` |
| `franel` | `Franel.lean` | Franel formula, all `N` |
| `qbinPoly` and lemmas | `QPoly.lean` | Gaussian polynomials in `ℤ[X]` (q-Pascal) |

The side remarks of §7 of the paper are not formalized: the `q → 1` identities for general `z`, and the `C(2n, 2k)` formula.

## Verification scripts

The scripts in `verify/` need Python 3 and SymPy, and run from inside that directory (`python3 thm.py`, etc.). They include:

- `jcheck.py`: Jackson statement, 264 instances;
- `wzj.py`: WZ certificate, 757 checks;
- `proofcheck*.py`: corollary and inner-sum identities.

The other scripts are exploratory.

## Use of AI

This research was directed by the author, Gerard Ni. The proofs and the Lean formalization were produced by Claude, an AI model developed by Anthropic. Claude also wrote the text of the paper and carried out the literature search and the checking of references. The author has reviewed the proofs and the definitions used in the Lean formalization, but has not reviewed the Lean proofs themselves. Those proofs are checked by the Lean kernel: there is no `sorry`, and only the standard axioms are used.

## License

- **Paper and documents:** `paper/main.tex`, `paper/main.pdf` and `定理與證明.md` are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); see `LICENSE-CC-BY-4.0`.
- **Code:** everything else, including `lean/` and `verify/`, is licensed under the [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0); see `LICENSE`.
- **Mathlib:** the Lean project depends on Mathlib, which is also Apache-2.0. Mathlib is not included in this repository.

## Citation

See `CITATION.cff`, or use "Cite this repository" on GitHub.
