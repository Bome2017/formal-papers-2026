# On Constructive Connectedness Properties (`arXiv:2606.08455v1`)

Lean 4 formalization of *On Constructive Connectedness Properties* by Douglas S. Bridges
(`arXiv:2606.08455v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Paper: Douglas S. Bridges, *On Constructive Connectedness Properties* (`arXiv:2606.08455v1`,
`On_constructive_connectedness_properties.tex`).

### 1. Statement and Proof Hypotheses of Lemma 

1. **Exact source location**:
   `On_constructive_connectedness_properties.tex` (`arXiv:2606.08455v1`),
   Lemma , lines 138–143 and proof line 178 (together with its invocation in
   Theorem  at lines 222–225):
   > Let $S$ be a located subset of $\mathbb{R}$, let $a,b$ be points of $S$ with $a<b$ such that
   > $S\cap\left[ a,b\right] $ is dense in $S$, and let $x\in\left[ a,b\right] $. Then
   > $S\cap(-\infty,x]$ and $S\cap\lbrack x,\infty)$ are totally bounded.

   Proof line 178 states:
   > In the first case, since $S\cap\left[ a,b\right] $ is dense in $\left[ a,b\right] $, we can
   > pick $\xi_{k}^{\prime}\in S$ with $a<\xi_{k}^{\prime}<x$ and $x-\xi_{k}^{\prime}<\varepsilon/3$

2. **Mathematical explanation of the discrepancy**:
   There are two linked discrepancies between the stated lemma and its proof and application:

   - **(a) "dense in $S$" versus "dense in $[a, b]$"**: The stated hypothesis asks for
     $S \cap [a, b]$ to be dense in $S$ ($S \subseteq \overline{S \cap [a, b]}$), whereas proof
     line 178 asserts that $S \cap [a, b]$ is dense in $[a, b]$ ($[a, b] \subseteq
     \overline{S \cap [a, b]}$) and uses this to choose $\xi'_k \in S \cap (a, x)$ when $a < x$.
     For the located two-point subset $S = \{0, 1\} \subseteq \mathbb{R}$ with $a = 0$, $b = 1$, and
     $x = 1/2 \in [0, 1]$, we have $S \cap [0, 1] = S$, so $S \cap [0, 1]$ is trivially dense in
     $S$; however, $[0, 1] \not\subseteq \overline{S \cap [0, 1]} = \{0, 1\}$, and there is no
     $\xi' \in S$ with $0 < \xi' < 1/2$.

   - **(b) Total boundedness versus local total boundedness (and Theorem 1 invocation)**: When
     Theorem  (lines 222–225) invokes Lemma , Lemma
      provides density of $S \cap [a, b]$ in $[a, b]$ rather than in $S$. For
     the located C-connected set $S = \mathbb{R}$ with $a = 0$, $b = 1$, and $x = 1/2$, the
     intended hypothesis $[0, 1] \subseteq \overline{S \cap [0, 1]}$ holds, while both the stated
     hypothesis $S \subseteq \overline{S \cap [a, b]}$ and the stated conclusion that
     $S \cap (-\infty, x] = (-\infty, 1/2]$ and $S \cap [x, \infty) = [1/2, \infty)$ are totally
     bounded fail. Indeed, the lemma's proof establishes total boundedness of the bounded cuts
     $S \cap (-\infty, x] \cap [a - r, a + r]$ for arbitrarily large $r > b - a$, which yields
     *local total boundedness* of $S \cap (-\infty, x]$ and $S \cap [x, \infty)$—precisely the
     conclusion used in Theorem  at lines 224–225.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2606_08455/ErrataCounterexamples.lean`,
   namespace `Papers.arxiv_2606_08455`):
   - Part (a): `isLocated_two_points` (in `Connectedness.lean`) and
     `two_points_subset_closure_inter_Icc` show `({0, 1} : Set ℝ)` satisfies the stated hypotheses
     of Lemma , while `not_Icc_subset_closure_two_points` and
     `not_exists_mem_two_points_between_zero_half` refute line 178–179.
   - Part (b): `Icc_zero_one_subset_closure_univ_inter` shows `Set.univ : Set ℝ` satisfies the
     intended Theorem 1 hypothesis, while `not_univ_subset_closure_univ_inter_Icc`,
     `not_totallyBounded_univ_inter_Iic_half`, and `not_totallyBounded_univ_inter_Ici_half` refute
     the stated hypothesis and global total boundedness conclusion.

4. **Sharp amended theorems** (`Papers/arxiv_2606_08455/HalfLineBounds.lean`,
   namespace `Papers.arxiv_2606_08455`):
   - Under the proof's intended hypothesis $[a, b] \subseteq \overline{S \cap [a, b]}$, the
     bounded cuts are totally bounded (`totallyBounded_inter_Iic_inter_Icc_of_dense_Icc`,
     `totallyBounded_inter_Ici_inter_Icc_of_dense_Icc`), and $S \cap (-\infty, x]$ and
     $S \cap [x, \infty)$ are locally totally bounded and located
     (`isLocallyTotallyBounded_inter_Iic_of_dense_Icc`,
     `isLocallyTotallyBounded_inter_Ici_of_dense_Icc`, `isLocated_inter_Iic_of_dense_Icc`,
     `isLocated_inter_Ici_of_dense_Icc`).
   - Under the literal hypothesis $S \subseteq \overline{S \cap [a, b]}$, total boundedness of
     $S \cap (-\infty, x]$ and $S \cap [x, \infty)$ holds without the density-in-$[a, b]$ step
     (`totallyBounded_inter_Iic_and_Ici_of_dense_self`).

### 2. Subspace Openness in the Proof of Theorem 

1. **Exact source location**:
   `On_constructive_connectedness_properties.tex` (`arXiv:2606.08455v1`),
   proof of Theorem , line 322:
   > For each $x\in A$ there exists $r>0$ such that $(x-r,x+r)\subset A$.

2. **Mathematical explanation of the discrepancy**:
   Here $A$ is a located subset of $S$ that is open *in the subspace topology of $S$* (lines
   317–318), not necessarily open in the ambient real line $\mathbb{R}$. Consequently, an open
   ambient interval $(x - r, x + r)$ centered at a boundary point of $S$ need not be contained in
   $S$, hence need not be contained in $A$. For example, take the located O-connected interval
   $S = [0, 1] \subseteq \mathbb{R}$ and the located open subset $A = S \cap (-\infty, 1/2) =
   [0, 1/2)$ (with $a = 0 \in A$ and $b = 1 \in S - A$). Then all standing and local hypotheses of
   Theorem  hold, yet for $x = 0 \in A$ and every $r > 0$, $-r/2 \in (0 - r, 0 + r)
   \setminus S$, so $(0 - r, 0 + r) \not\subseteq A$.

3. **Compiling Lean counterexample** (`Papers/arxiv_2606_08455/ErrataCounterexamples.lean`,
   namespace `Papers.arxiv_2606_08455`):
   - `oConnected_Icc_and_open_located_left_half_witness` verifies that `S := Set.Icc (0 : ℝ) 1`
     and `A := Subtype.val ⁻¹' Set.Iio (1 / 2)` satisfy every hypothesis of Theorem 
     and lines 317–321.
   - `not_exists_Ioo_subset_image_Icc_Iio` refutes `(0 - r, 0 + r) ⊆ Subtype.val '' A` for every
     `r > 0`.

4. **Sharp amended theorem**:
   Subspace openness of $A$ in $S$ gives $r > 0$ such that $(x - r, x + r) \cap S \subseteq A$
   (`exists_Ioo_inter_subset_image_of_isOpen_subtype` in
   `Papers/arxiv_2606_08455/ErrataCounterexamples.lean`), which suffices for the contradiction
   argument at lines 322–325 since $y \in S - A \subseteq S$ (formalized in
   `isOConnected_of_forall_Ioo_subset` in `Papers/arxiv_2606_08455/RealIntervals.lean`).

### 3. Prose Formulation of `LLPO` ("at most one term equal to $0$")

1. **Exact source location**:
   `On_constructive_connectedness_properties.tex` (`arXiv:2606.08455v1`),
   `\subsection{Concluding remarks}`, lines 371–373:
   > LLPO: If $\left( a_{n}\right) $ is a binary sequence with at most one term equal to $0$ (that
   > is, with $a_{m}a_{n}=0$ for all distinct $m$ and $n$), then either $a_{n}=0$ for all even $n$
   > or else $a_{n}=0$ for all odd $n$.

2. **Mathematical explanation of the discrepancy**:
   For a binary sequence $(a_n)_{n \ge 0}$ with values in $\{0, 1\}$, the parenthetical equation
   $a_m a_n = 0$ for all distinct $m, n$ expresses that at most one term equals **$1$**, not that at
   most one term equals **$0$**. Under the literal prose phrasing ("at most one term equal to
   $0$"), the constant-$1$ sequence $a_n = 1$ (zero terms equal to $0$) and the sequence
   $a_0 = 0,\ a_n = 1$ for $n \ge 1$ (uniquely one term equal to $0$) are both binary sequences with
   at most one term equal to $0$, yet neither satisfies $a_m a_n = 0$ for all $m \neq n$, and
   neither satisfies $(\forall k,\ a_{2k} = 0) \lor (\forall k,\ a_{2k+1} = 0)$.

3. **Compiling Lean counterexamples** (`Papers/arxiv_2606_08455/ErrataCounterexamples.lean`,
   namespace `Papers.arxiv_2606_08455`):
   - `isBinarySeq_and_atMostOneZero_constOneSeq` and
     `isBinarySeq_and_unique_zero_singleZeroSeq` verify the binary and at-most-one-`0` conditions
     for `constOneSeq` and `singleZeroSeq`.
   - `not_atMostOneOne_constOneSeq`, `not_atMostOneOne_singleZeroSeq`,
     `not_llpo_concl_constOneSeq`, and `not_llpo_concl_singleZeroSeq` refute both the
     parenthetical equivalence and the `LLPO` conclusion for both sequences.

4. **Sharp amended statement**:
   Replacing "at most one term equal to $0$" by "at most one term equal to $1$" (`AtMostOneOne`,
   characterized in `atMostOneOne_iff_unique_one` in
   `Papers/arxiv_2606_08455/ErrataCounterexamples.lean`) matches $a_m a_n = 0$ for all $m \neq n$
   and yields the standard omniscience principle `LLPO` (used throughout
   `Papers/arxiv_2606_08455/BrouwerianCounterexample.lean` and verified classically in
   `llpo_classical`).

## Source & Attribution

- **Title**: *On Constructive Connectedness Properties*
- **Author**: Douglas S. Bridges (School of Mathematics & Statistics, University of Canterbury,
  Christchurch 8140, New Zealand)
- **Source**: `arXiv:2606.08455v1` (7 June 2026), https://arxiv.org/abs/2606.08455
- **Copyright**: Copyright © 2026 Douglas S. Bridges, retained under the source license below.
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/
  (Legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed on an "as-is" and "as-available" basis
  without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation
  of Liability) of CC BY 4.0.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_08455/`,
  `Papers/arxiv_2606_08455.lean`, and the accompanying `README.md` files are an
  AI-generated formalization adapted from the source preprint `arXiv:2606.08455v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies an endorsement by
  Douglas S. Bridges or any licensor.

## Mathematical Scope

Given a metric space $(X, \rho)$ and a subset $A \subseteq X$ with metric complement
$$X - A := \{x \in X : \exists \alpha > 0,\ \forall y \in A,\ \alpha \le \rho(x, y)\}$$
(`Metric.metricCompl`), Bridges studies four constructive notions of connectedness—*C-connectedness*
(`IsCConnected`), *D-connectedness* (`IsDConnected`), *O-connectedness* (`IsOConnected`), and
*constructive connectedness* (`IsConstructiveConnected`), all defined inside namespace
`Papers.arxiv_2606_08455`—and proves real-line characterizations filling two gaps in
Bridges (1979), followed by a Brouwerian reduction showing that deducing O-connectedness or
C-connectedness from constructive connectedness entails Bishop's omniscience principle `LLPO`.

Every formalizable definition, lemma, theorem, and Brouwerian reduction of `arXiv:2606.08455v1` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external axioms or unproved hypotheses:

- **Classical vs. constructive real-line hypotheses**: Under standard Lean axioms, conditional
  completeness of $\mathbb{R}$ implies `Metric.IsLocated S ↔ S.Nonempty`
  (`Metric.isLocated_iff_nonempty`). Consequently, the main real-line characterizations
  (`isCConnected_real_iff_forall_Icc_subset`, `isOConnected_real_iff_forall_Ioo_subset`) hold on
  arbitrary subsets $S \subseteq \mathbb{R}$ without requiring an explicit `IsLocated S` hypothesis,
  strictly generalizing the constructive statements while retaining the constructive
  $\varepsilon/3$-approximation (`totallyBounded_inter_Iic_inter_Icc_of_dense_Icc`) and
  $3/4$-ratio nested-bisection arguments (`isCConnected_of_forall_Icc_subset`,
  `isOConnected_of_forall_Ioo_subset`). In `IsDConnected.Icc_subset` and Lemma 1
  (`IsDConnected.Icc_subset_closure_inter`), `[a, b] ⊆ S` (hence density of `S ∩ [a, b]` in
  `[a, b]`) is proved directly without an extra `a ≤ b` assumption (`[a, b] = ∅` when `b < a`).
- **Constructive metamathematical content (`LLPO` and topological obstructions)**: Classically,
  `LLPO` holds (`llpo_classical`), so both the direct implications
  `llpo_of_isConstructiveConnected_implies_isOConnected` /
  `llpo_of_isConstructiveConnected_implies_isCConnected` and Bishop's family of uniformly
  continuous maps `bishopCounterexampleMap` are formalized directly alongside non-constructivity
  obstructions (`not_exists_continuous_preimage_zero_bishopCounterexampleFn`,
  `not_continuousAt_llpo_selector`, `not_continuousAt_root_selector_on_llpoSeqSpace`) showing that
  no continuous root selector or continuous `LLPO` decision procedure exists.
- **Discrepancy counterexamples and adjusted formulations**: Three mathematical discrepancies in
  `arXiv:2606.08455v1` are documented with compiling counterexamples and amended theorems in
  `## Formalization Notes` and `Papers/arxiv_2606_08455/ErrataCounterexamples.lean`.

## Module Structure & Source Correspondence

| Module | Contents & Source Results (`arXiv:2606.08455v1`) |
|:--- |:--- |
| `PaperLib/Topology/MetricSpace/Located.lean` | General pseudometric infrastructure for `Metric.IsLocated` and `Metric.IsLocallyTotallyBounded`: finite $\varepsilon$-approximations (`Metric.totallyBounded_iff_exists_finset_approx`), locatedness of nonempty locally totally bounded sets (`Metric.IsLocallyTotallyBounded.isLocated`), proper-space and real-line characterizations (`Metric.isLocallyTotallyBounded_real`), and infinite-dimensional sharpness in $\ell^2(\mathbb{N}, \mathbb{R})$ (`Metric.not_isLocallyTotallyBounded_univ_lp_two`). |
| `Papers/arxiv_2606_08455/Connectedness.lean` | Definitions `IsCConnected`, `IsDConnected`, `IsConstructiveConnected`, `IsOConnected` (and `isOConnected_iff_ne`); constructive implications (`IsCConnected.isDConnected`, `IsOConnected.isDConnected`); preservation under continuous maps (`IsConstructiveConnected.image`, `IsConstructiveConnected.range`); five-way classical equivalence (`isCConnected_tfae`); subspace bridges on `↥S`; and real-line / `{0, 1}` witnesses. |
| `Papers/arxiv_2606_08455/HalfLineBounds.lean` | **Lemma 1** (: `IsDConnected.Icc_subset`, `IsDConnected.Icc_subset_closure_inter`, `IsDConnected.dense_inter_Icc`, `IsDConnected.exists_mem_inter_Icc_dist_lt`) and **Lemma 2** (: `totallyBounded_inter_Iic_inter_Icc_of_dense_Icc`, `totallyBounded_inter_Ici_inter_Icc_of_dense_Icc`, `isLocallyTotallyBounded_inter_Iic_of_dense_Icc`, `isLocallyTotallyBounded_inter_Ici_of_dense_Icc`, `isLocallyTotallyBounded_inter_Iic_and_Ici_of_dense_Icc`, `isLocated_inter_Iic_of_dense_Icc`, `isLocated_inter_Ici_of_dense_Icc`, `totallyBounded_inter_Iic_and_Ici_of_dense_self`). |
| `Papers/arxiv_2606_08455/RealIntervals.lean` | **Theorem 1** (: `IsCConnected.Icc_subset_direct`, `isCConnected_of_forall_Icc_subset`, `isCConnected_real_iff_forall_Icc_subset`), **Theorem 2** (: `IsOConnected.Ioo_subset_direct`, `isOConnected_of_forall_Ioo_subset`, `isOConnected_real_iff_forall_Ioo_subset`), equivalence `isOConnected_real_iff_isCConnected`, and open-interval / punctured-line witnesses. |
| `Papers/arxiv_2606_08455/BrouwerianCounterexample.lean` | **Lemma 3** (: `IsConstructiveConnected.exists_mem_inter_Ioo_dist_lt`, `IsConstructiveConnected.Icc_subset_closure_inter_Ioo`, `IsConstructiveConnected.dense_inter_Ioo`), `LLPO`, Bishop's signed fleeing real `bishopSignedReal`, uniformly continuous piecewise linear map `bishopCounterexampleMap`, and Brouwerian reductions (`llpo_of_forall_range_uniformContinuous_Ioo_subset`, `llpo_of_forall_range_uniformContinuous_Icc_subset`, `llpo_of_isConstructiveConnected_implies_isOConnected`, `llpo_of_isConstructiveConnected_implies_isCConnected`). |
| `Papers/arxiv_2606_08455/TopologicalObstructions.lean` | Classical continuity obstructions (`not_exists_continuous_preimage_zero_bishopCounterexampleFn`, `not_continuousAt_llpo_selector`, `not_continuousAt_root_selector_on_llpoSeqSpace`) on `LLPOSeqSpace`. |
| `Papers/arxiv_2606_08455/ErrataCounterexamples.lean` | Compiling counterexamples on genuine real-line and sequence carriers and sharp amended statements for the three mathematical discrepancies recorded in `## Formalization Notes`. |
| `Papers/arxiv_2606_08455.lean` | Umbrella module re-exporting all six paper modules (`Papers.arxiv_2606_08455.*`). |

All paper-specific identifiers in the table above live in `namespace Papers.arxiv_2606_08455`.

## Verification

From the repository root, build and verify with:

```bash
lake build --no-ansi -q PaperLib.Topology.MetricSpace.Located 'Papers.arxiv_2606_08455'
lake exe runLinter --no-build PaperLib.Topology.MetricSpace.Located 'Papers.arxiv_2606_08455'
lake exe module-system PaperLib.Topology.MetricSpace.Located 'Papers.arxiv_2606_08455'
lake exe axioms --module PaperLib.Topology.MetricSpace.Located
lake exe axioms --module 'Papers.arxiv_2606_08455'
```
