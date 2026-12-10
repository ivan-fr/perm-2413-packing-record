# World-Record Pure-Kernel Lean 4.36.0 Upper Bound on the Packing Density of `2413`

[![CI](https://github.com/ivan-fr/perm-2413-packing-record/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/perm-2413-packing-record/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25036809.svg)](https://doi.org/10.5281/zenodo.25036809)
[![HexagonMath](https://img.shields.io/badge/HexagonMath-2612.01059-purple.svg)](https://hexagonmath.org/2612.01059)
[![Preprint PDF](https://img.shields.io/badge/Preprint-PDF-blue.svg)](paper/main.pdf)

**Author:** Ivan Besevic (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Zenodo Archive:** [10.5281/zenodo.25036809](https://doi.org/10.5281/zenodo.25036809) (Concept DOI: [10.5281/zenodo.25036808](https://doi.org/10.5281/zenodo.25036808)) | **HexagonMath:** [`hexagon:2612.01059`](https://hexagonmath.org/2612.01059) | [paper/main.pdf](paper/main.pdf)

## Main Result

We establish an unconditional, finite-combinatorics, **100% pure-kernel Lean 4.36.0** (zero Mathlib, zero `sorry`, zero `native_decide`, zero custom axioms) upper bound on the packing density $p(2413)$ of the simple 4-point permutation pattern `2413`:

$$p(2413) \;\le\; \frac{13097}{125000} \;=\; \mathbf{0.104776} \;<\; 0.10478046,$$

strictly improving the 2018 upper bound $p(2413) \le 0.10478046$ of Sliačan and Stromquist (*DMTCS* 2018, `arXiv:1704.02959`) by $4.46 \times 10^{-6}$, while closing over $7.9\%$ of the remaining gap to the Presutti–Stromquist (2010) lower bound $p(2413) \ge 0.1047242275767\dots$.

### Exact Finite-Combinatorics Theorems Proved in Lean 4.36.0

Our proof uses **zero permutons**, **zero Regularity Lemma**, and **zero Mathlib dependencies** — only elementary finite double-counting and exact integer arithmetic in pure Lean 4.36.0 core (`leanprover/lean4:v4.36.0`):

1. **`Perm2413Record.count2413_finite_bound`**: For every $n \ge 7$ and every permutation $\sigma \in S_n$:
   $$125{,}000 \cdot \mathrm{count}_{2413}(\sigma) \cdot \binom{n - 4}{3} \;\le\; 13{,}097 \cdot \binom{n}{4} \cdot \binom{n - 4}{3} + 1{,}500{,}000{,}000 \cdot n^6.$$
2. **`Perm2413Record.count2413_density_bound`**: For every $n \ge 12$ and every permutation $\sigma \in S_n$:
   $$125{,}000 \cdot \mathrm{count}_{2413}(\sigma) \;\le\; 13{,}097 \cdot \binom{n}{4} + 72{,}000{,}000{,}000 \cdot n^3.$$
3. **`Perm2413Record.packing_density_2413_beats_2018_record`**:
   $$\exists\, N_0 \in \mathbb{N},\;\forall\, n \ge N_0,\;\forall\, \sigma \in S_n,\quad 10^8 \cdot \mathrm{count}_{2413}(\sigma) \;<\; 10{,}478{,}046 \cdot \binom{n}{4}$$
   (proved explicitly with $N_0 = 3 \times 10^{13}$).
4. **`Perm2413Record.packing_density_2413_exact_rational_bound`**:
   For every rational $\varepsilon = p/q > 0$, there exists $N_0$ such that for all $n \ge N_0$ and all $\sigma \in S_n$,
   $$\frac{\mathrm{count}_{2413}(\sigma)}{\binom{n}{4}} \;\le\; \frac{13097}{125000} + \frac{p}{q}.$$

## Key Mathematical Ingredient: Finite Delete-and-Duplicate Vertex-Stationarity

At Order 7 ($5{,}040$ host permutations compressed to $1{,}272$ orbits under $C_4 = \mathrm{Stab}_{D_4}(2413)$), pure Order-7 flag algebras reach $0.10478046$ (Sliačan–Stromquist 2018). To surpass this barrier cleanly at Order 7 without relying on permuton limits, we formalize the **elementary finite delete-and-duplicate lemma** (`Perm2413Record.deg2413_diff_le`):

- On any finite maximizer $\sigma \in S_n$ of $\mathrm{count}_{2413}$, deleting any point $v$ and duplicating any point $u$ into an adjacent `12`-block changes $\mathrm{count}_{2413}$ by at least $d_u(\sigma) - d_v(\sigma) - 6 n^2$.
- Maximality therefore forces $|n \cdot d_v(\sigma) - 4 \cdot \mathrm{count}_{2413}(\sigma)| \le 6 n^3$ pointwise for **every** $v \in \{0,\dots,n-1\}$.
- Consequently, every $C_4$-averaged 1-rooted Razborov differential vertex-stationarity functional $\llbracket d_v(2413) \cdot (F_{\tau, p} - F_{\tau, 0}) \rrbracket$ ($15$ linearly independent columns, compressed into a single 96-entry zero-sum weight table `statWeightTree`) vanishes up to an explicit $O(n^6)$ error when summed over all $\binom{n}{7}$ 7-subsets of $\sigma$.
- Combining these 15 stationarity equalities with 33 active Order-7 flag-algebra SOS blocks (tiers $(1,4)$, $(3,5)$, $(5,6)$; total rank 204; scale $D = 500{,}000$; minimum integer host slack $+35{,}484{,}404 > 0$) yields $p(2413) \le 13097/125000 = 0.104776$.

## Repository Structure

| Path | Description |
|---|---|
| `lean/lean-toolchain` | `leanprover/lean4:v4.36.0` (zero Mathlib) |
| `lean/Perm2413Record/Defs.lean` | `Perm n`, computable `invPerm`, `rot90`, `count2413`, `deg2413`, finite sums |
| `lean/Perm2413Record/DoubleCount.lean` | Universal 7-tuple sorting bijection `sumDistinct7_eq_sumInc7` |
| `lean/Perm2413Record/RotationAndBinom.lean` | `C_4` rotation invariance, Order-7 averaging of `count2413`, exact Pascal identities |
| `lean/Perm2413Record/Stationarity.lean` | Finite delete-and-duplicate lemma `delDup` and Order-7 stationarity bound |
| `lean/Perm2413Record/FlagAlgebra.lean` | Finite SOS overlap bounds for tiers `(1,4)`, `(3,5)`, and `(5,6)` |
| `lean/Perm2413Record/Cert/` | `BTree.lean`, `Tables.lean`, `OrbitCover.lean`, `HostShard01..24.lean`, `AllHosts.lean` |
| `lean/Perm2413Record/Main.lean` | Main finite and asymptotic theorems |
| `lean/CheckAxioms.lean` | Strict kernel axiom audit |
| `certs/cert_2413_ord7.json` | Exact integer certificate (1,272 $C_4$-orbits, 33 active blocks, rank 204, 15 stat multipliers) |
| `certs/SHA256SUMS` | SHA-256 integrity manifest |
| `verifier/verify_cert.py` | Zero-float Python standard-library verifier (`fractions.Fraction`) |
| `paper/main.tex`, `paper/main.pdf` | Self-contained mathematical manuscript |

## Independent Verification

Run the independent zero-float Python standard-library verifier (requires only Python 3.10+, zero third-party packages):

```bash
python3 verifier/verify_cert.py
```

Verify the Lean 4.36.0 proof and axiom audit (automatically executed on GitHub Actions CI):

```bash
cd lean
lake build
lake env lean CheckAxioms.lean
```

## Acknowledgments

Parts of the formalization workflow, certificate compression, and proof engineering were assisted by **Google Gemini Neon**. All mathematical claims are independently verified by the Lean 4.36.0 kernel and by the zero-float Python rational verifier.

## References

- A. Price (1997), *Packing densities of layered patterns*, PhD thesis, University of Pennsylvania.
- M. H. Albert, M. D. Atkinson, C. C. Handley, D. A. Holton, and W. Stromquist (2002), *On packing densities of permutations*, Electron. J. Combin. 9(1), R5.
- A. A. Razborov (2007), *Flag algebras*, J. Symbolic Logic 72(4), 1239–1282.
- A. A. Razborov (2010), *On 3-hypergraphs with forbidden 4-vertex configurations*, SIAM J. Discrete Math. 24(3), 946–963.
- C. B. Presutti and W. Stromquist (2010), *Packing rates of measures and a conjecture for the packing density of 2413*, in *Permutation Patterns*, LMS Lecture Note Ser. 376, Cambridge Univ. Press, 3–40.
- Y. Vargas (2014), *Packing densities of 4-point patterns*, computational flag-algebra notes.
- J. Sliačan and W. Stromquist (2018), *Improving bounds on packing densities of 4-point permutations*, Discrete Math. Theor. Comput. Sci. 19(2), #3 (`arXiv:1704.02959`).
