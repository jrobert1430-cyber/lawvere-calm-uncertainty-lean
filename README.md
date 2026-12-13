# A Quantitative Lawvere-Metric Refinement of CALM

[![Live GitHub Pages](https://img.shields.io/badge/GitHub%20Pages-Live%20Overview-38bdf8?style=flat-square)](https://jrobert1430-cyber.github.io/lawvere-calm-uncertainty-lean/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-4ade80?style=flat-square)](#assumptions-verification--how-to-challenge--reproduce)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only%20(0%20sorry)-a78bfa?style=flat-square)](#assumptions-verification--how-to-challenge--reproduce)

**Author:** Josh Roberts  
**Repository:** `https://github.com/jrobert1430-cyber/lawvere-calm-uncertainty-lean`  
**Live Site:** `https://jrobert1430-cyber.github.io/lawvere-calm-uncertainty-lean/`

Machine-checked **Lean 4.36.0** formalization (`73` named theorems + `5` instance blocks, `0 sorry`, standard axioms only), numerical sanity-check suite, and standalone arXiv-ready manuscript ([`paper/main.pdf`](paper/main.pdf)) for:

> **A Quantitative Lawvere-Metric Refinement of CALM:** Retraction Moduli, Interpolation-Splitting, and a $2\times 2$ Monotone/Antitone Composition Calculus

> [!IMPORTANT]
> **Plain-English Bottom Line:** Classical CALM splits distributed queries into a binary cliff: monotone queries run without coordination, while *every* non-monotone query is treated as needing global barriers. By enriching posets with directed Lawvere distances, this work replaces that cliff with an exact uncertainty law $\varepsilon \cdot f_{\text{coord}} \ge \kappa_\Delta(Q) \cdot r$ and a lax $2\times 2$ matrix calculus across pipelines—showing when paired antitone stages cancel retraction ($\kappa = 0$), avoiding up to $10\times$ over-synchronization on saturating queries, and proving via a $10\times$ diamond counterexample that interpolation-splitting is essential.

![Overview](figures/overview.svg)

## Why This Matters ("So What?")

The classical CALM theorem gives distributed-systems engineers a binary cliff: monotone queries need zero coordination, while *every* non-monotone query is lumped together as requiring global synchronization. This work replaces that cliff with an operational engineering calculus:
- **Exact SLA sizing:** Given aggregate write rate $r$ and acceptable speculative retraction $\varepsilon$, size the minimum barrier frequency via the exact implicit feasibility criterion $f_{\text{coord}} \ge \kappa_{r/f_{\text{coord}}}(Q)\,r/\varepsilon$ (reducing to the explicit closed form $f_{\text{coord}} = \kappa(Q)\,r/\varepsilon$ for positively homogeneous queries, and avoiding up to $10\times$ over-synchronization on saturating queries where $\kappa_\Delta \ll \kappa$).
- **Automated pipeline compilation:** Static analyzers can multiply $2\times 2$ matrices across multi-stage dataflows to automatically prove when paired antitone stages cancel retraction (restoring coordination-free execution)—and know precisely when non-splitting state abstractions invalidate compositional guarantees by $10\times$.

## Main Results (All Formally Verified in Lean 4)

1. **Scale-Aware Lawvere–CALM Uncertainty Principle (`LawvereCalm/CoordinationLaw.lean`):**
   - `speculative_retraction_le_scale` & `speculative_retraction_le_global`: $\varepsilon_{\text{retract}} \le \kappa_\Delta(Q) (r / f_{\text{coord}}) \le \kappa(Q) (r / f_{\text{coord}})$ for every valid grow-only speculative step under concurrent unmerged mass budget $\Delta = r / f_{\text{coord}}$.
   - `adversarial_two_partition_lower_bound`, `uncertainty_product_lower_bound`, `coordination_frequency_lower_bound`: matching adversarial two-partition schedule forcing $\varepsilon \cdot f_{\text{coord}} \ge \kappa_\Delta(Q) \cdot r$.
   - `boolean_calm_zero_retraction` & `boolean_calm_nonmonotone_obstruction`: exact recovery of Boolean CALM at $\kappa(Q) = 0$.
   - `positive_homogeneous_scale_invariance`: $\kappa_\Delta(Q) = \kappa(Q)$ for all $\Delta > 0$ on positively homogeneous queries.
2. **Lax $2\times 2$ Monus-Retraction Matrix Semiring Calculus (`LawvereCalm/MatrixCalculus.lean`):**
   - `comp_isMatrixBound` & `matrixModulus_comp_le`: $\mathcal{M}(Q_2 \circ Q_1) \le \mathcal{M}(Q_2)\mathcal{M}(Q_1)$ entrywise whenever the intermediate `LawverePoset` satisfies `InterpSplitting` (subsuming both `MeetSplitting` and `JoinSplitting`).
   - `double_negation_cancellation` & `negC_double_negation_exact`: exact retraction cancellation ($\kappa(g \circ f) = 0$) on antitone compositions.
   - `pow_fwd_closed`, `pow_ret_closed`, `iterate_isMatrixBound`, `composeList_isMatrixBound`: exact spectral closed form for $k$-stage pipelines.
3. **Canonical Splitting Spaces (`LawvereCalm/Instances.lean`, `LawvereCalm/LPMonus.lean`):**
   - Formal `LawverePoset` + `MeetSplitting` + `JoinSplitting` instances for $\mathbb{R}_{\ge 0}$, $\ell_1$-monus, $\ell_\infty$-monus, general $\ell_p$-monus ($p \ge 1$, via Minkowski's inequality), $\mathbb{N}$, and the Łukasiewicz MV-chain $[0, 1]$.
4. **Sharp Formal Boundary Counterexamples (`LawvereCalm/Counterexamples.lean`):**
   - **CX-A (`diamond_tenfold_violation`):** 4-element diamond Lawvere poset violating `InterpSplitting` produces a **10× violation** ($\kappa(Q_2 \circ Q_1) = 20$ vs. predicted bound $2$).
   - **CX-B (`strict_submultiplicativity`):** $\mathcal{M}(Q_2 \circ Q_1) = [[1,0],[0,1]] < [[1,1],[1,1]] = \mathcal{M}(Q_2)\mathcal{M}(Q_1)$ strictly.
   - **CX-C (`Q_sat_scale_gap`):** saturating query $Q_{\text{sat}}(x) = \max(0, 1 - 10x)$ has $\kappa = 10$ vs. $\kappa_1 = 1$.

## Assumptions, Verification & How to Challenge / Reproduce

### Model Scope & Structural Assumptions
- **State-pair execution model (`SpeculativeStep`):** Models grow-only replicas emitting local outputs $Q(x_{\text{loc}})$ directly under a deterministic concurrent unmerged mass budget $\Delta = r / f_{\text{coord}}$ between global barriers. Full asynchronous relational transducers that buffer or emit conservative lower envelopes trade response latency for lower retraction (see Remark in [`paper/main.tex`](paper/main.tex)).
- **Splitting hypothesis (`InterpSplitting`):** Required on intermediate spaces for the lax $2\times 2$ chain rule; dropping it permits a $10\times$ bound failure (`LawvereCalm.Counterexamples.DiamondPoset.diamond_tenfold_violation`).
- **Kernel & axiom audit:** Every theorem in [`scripts/AxCheck.lean`](scripts/AxCheck.lean) (`73 / 73`) depends solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with `0 sorry` and `0` custom axioms against `Mathlib` rev `fc4f59e5`.

### Reproducibility

```bash
# 1. Build all 7 Lean 4.36.0 modules (Mathlib rev fc4f59e5)
lake build

# 2. Run exhaustive #print axioms audit (73/73 theorems, 0 sorry, standard axioms only)
lake env lean scripts/AxCheck.lean

# 3. Run Python multi-metric numerical verification suite (requires numpy)
python3 verify/verify_lawvere_calm.py
```

- **Audit hooks:** Inspect [`scripts/AxCheck.lean`](scripts/AxCheck.lean) to verify all 73 `#print axioms` targets, inspect [`LawvereCalm/Counterexamples.lean`](LawvereCalm/Counterexamples.lean) to stress-test the boundary obstructions (`CX-A`, `CX-B`, `CX-C`), and compare outputs of `verify/verify_lawvere_calm.py` against [`verify/verification_receipt.json`](verify/verification_receipt.json) (20,000 random ordered pairs per $\ell_p$ metric).

## Repository Layout

- `LawvereCalm/` — 7 Lean 4 formalization modules (`2,044` total LOC incl. `AxCheck.lean`)
- `scripts/AxCheck.lean` — exhaustive axiom & zero-`sorry` audit script
- `verify/verify_lawvere_calm.py` — standalone NumPy stress-test suite + `verification_receipt.json`
- `paper/main.tex`, `paper/references.bib`, `paper/main.bbl`, `paper/main.pdf` — standalone arXiv-ready LaTeX manuscript and compiled PDF
- `figures/overview.svg`, `docs/index.html` — visual overview figure and GitHub Pages summary site
- `LICENSE`, `CITATION.cff` — dual license (`Apache-2.0` code/Lean, `CC-BY-4.0` prose) and citation metadata

## AI-Assistance and Formal Verification Disclosure

Portions of the proof exploration, Lean 4 formalization, numerical stress-testing, and manuscript preparation were assisted by custom locally trained reasoning models and an automated formal-verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude). All 73 mathematical definitions, theorems, canonical instances, and counterexamples in this repository are independently machine-checked by the Lean 4.36.0 kernel against Mathlib using only the standard axioms `[propext, Classical.choice, Quot.sound]`; none of these models or tools are required to verify any result in the paper.
