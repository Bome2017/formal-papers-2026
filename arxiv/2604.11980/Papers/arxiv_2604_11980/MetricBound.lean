module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington Cordeiro, Maria José Pacifico,
   Xuan Zhang, "Mean dimension of general iterated function systems", arXiv:2604.11980,
   https://arxiv.org/abs/2604.11980. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.11980/README.md.
-/

public import PaperLib.Topology.Dimension.EuclideanDimension
public import Papers.arxiv_2604_11980.Defs
public import Papers.arxiv_2604_11980.MeanDimension
public import Papers.arxiv_2604_11980.MeanDimensionDynamics

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Zorn

/-!
# Orbit Metric Mean Dimension and Theorem A

This module formalizes Section 3 (`MeanIFS_Submeter.tex`, lines 294–434) of `arXiv:2604.11980`
under standard Lean axioms, proving Theorem A:
$$\mathrm{mdim}(X, \mathfrak{V}) \le \underline{\mathrm{mdim}}_M(X, \mathfrak{V}) \le
\overline{\mathrm{mdim}}_M(X, \mathfrak{V})$$
for every generalized iterated function system $(X, \mathfrak{V})$ on a compact metric space $X$.

## Main declarations

- `Papers.«arxiv-2604.11980».pathDynDist`, `Papers.«arxiv-2604.11980».IsPathSpanningSet`,
  `Papers.«arxiv-2604.11980».pathMinSpanCard`, `Papers.«arxiv-2604.11980».IsPathSeparatedSet`,
  `Papers.«arxiv-2604.11980».pathMaxSepCard`,
  `Papers.«arxiv-2604.11980».pathMinSpanCard_le_pathMaxSepCard`:
  pathwise dynamical pseudometric $d^\sigma_n$, $(\sigma, n, \varepsilon)$-spanning/separated sets
  on $\Sigma_\sigma$, and Zorn's-lemma covering-separation comparison.
- `Papers.«arxiv-2604.11980».orbitPathScaleEntropySep`,
  `Papers.«arxiv-2604.11980».orbitPathMetricMeanDim`,
  `Papers.«arxiv-2604.11980».orbitMetricMeanDim`,
  `Papers.«arxiv-2604.11980».orbitMetricMeanDim_le_lowerMetricMeanDim`:
  pathwise and system orbit metric mean dimensions $\mathrm{omdim}(X, \mathfrak{V}, \sigma)$ and
  $\mathrm{omdim}(X, \mathfrak{V})$, and Lemma 3.1 ($\mathrm{omdim}(X, \mathfrak{V}) \le
  \underline{\mathrm{mdim}}_M(X, \mathfrak{V})$).
- `Papers.«arxiv-2604.11980».pairJoinCover`,
  `Papers.«arxiv-2604.11980».exists_pairJoin_refinesOn`, `Papers.«arxiv-2604.11980».pairWeight`,
  `Papers.«arxiv-2604.11980».exists_lipschitzWith_pairWeight`,
  `Papers.«arxiv-2604.11980».orbitCubeMap`,
  `Papers.«arxiv-2604.11980».isMapCoverCompatible_comp_orbitCubeMap`:
  two-element open-cover refinement, Lipschitz partition weights, orbit cube evaluation
  $F_\sigma(N, \cdot)$, and Lemma 3.4 ($\alpha_0^{N-1}(\sigma)$-compatibility under boundary-fixing
  maps).
- `Papers.«arxiv-2604.11980».exists_avoiding_center_orbitCubeMap`:
  Lemma 3.3 (Lebesgue-volume avoidance of coordinate projections of $F_\sigma(N, \Sigma_\sigma)$
  in $(0, 1)^{rN}$).
- `Papers.«arxiv-2604.11980».cubeSkeleton`,
  `Papers.«arxiv-2604.11980».hasCoveringDimLE_cubeSkeleton`, `Papers.«arxiv-2604.11980».rayScale`,
  `Papers.«arxiv-2604.11980».kthRayScale`, `Papers.«arxiv-2604.11980».skeletonRetract`,
  `Papers.«arxiv-2604.11980».pathMeanDim_le_orbitPathMetricMeanDim`:
  cube skeleton $J_m$ of covering dimension $M - m$, radial skeleton retraction, and Lemma 3.2
  ($\mathrm{mdim}(X, \mathfrak{V}, \sigma) \le \mathrm{omdim}(X, \mathfrak{V}, \sigma)$).
- `Papers.«arxiv-2604.11980».meanDim_le_orbitMetricMeanDim`,
  `Papers.«arxiv-2604.11980».meanDim_le_lowerMetricMeanDim_le_upperMetricMeanDim`,
  `Papers.«arxiv-2604.11980».exists_nonvacuous_theoremA_witness`:
  Lemma 3.5, Theorem A, and a non-degenerate realization on the two-sided shift on
  $[0, 1]^{\mathbb{Z}}$.

## Source correspondence

Corresponds to Section 3 (`MeanIFS_Submeter.tex`, lines 294–434) of `arXiv:2604.11980`:
- Lines 304–316 (`IsPathSeparatedSet`, `pathMaxSepCard`, `orbitPathScaleEntropySep`,
  `orbitPathMetricMeanDim`, `orbitMetricMeanDim`).
- Lemma 3.1 (`\label{l2}`, lines 318–328): `orbitMetricMeanDim_le_lowerMetricMeanDim`.
- Lemma 3.3 (`\label{4.3}`, lines 361–383): `exists_avoiding_center_orbitCubeMap`.
- Lemma 3.4 (`\label{4.4}`, lines 386–398): `isMapCoverCompatible_comp_orbitCubeMap`.
- Lemma 3.2 (`\label{131}`, lines 332–417): `pathMeanDim_le_orbitPathMetricMeanDim`.
- Lemma 3.5 (`\label{l3}`, lines 421–429): `meanDim_le_orbitMetricMeanDim`.
- Theorem A (`\label{T1}`, lines 295–298 and 431–433):
  `meanDim_le_lowerMetricMeanDim_le_upperMetricMeanDim`.
-/

@[expose] public section

namespace Papers.arxiv_2604_11980

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-! ## Section 1: Pathwise Dynamical Pseudometric and Orbit Metric Mean Dimension -/

section OrbitMetricMeanDimension
variable {X : Type*} [PseudoMetricSpace X]

/-- Pathwise dynamical pseudometric $d^\sigma_n(x, y) = \max_{0 \le i < n}
d(v^{\sigma(i)}(x), v^{\sigma(i)}(y))$ at horizon `n` (`0` when `n = 0`). -/
noncomputable def pathDynDist {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) (x y : X) : ℝ :=
  orbitDynDist n (x, σ) (y, σ)

/-- Definitional formula for `pathDynDist`. -/
theorem pathDynDist_def {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) (x y : X) :
    pathDynDist σ n x y = orbitDynDist n (x, σ) (y, σ) := rfl

/-- At horizon `0`, `pathDynDist σ 0 x y = 0`. -/
@[simp, grind =] theorem pathDynDist_zero {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (x y : X) :
    pathDynDist σ 0 x y = 0 := rfl

/-- At horizon `m + 1`, `pathDynDist σ (m + 1) x y` is the maximum distance over `0 ≤ i ≤ m`. -/
@[simp, grind =] theorem pathDynDist_succ {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (m : ℕ)
    (x y : X) :
    pathDynDist σ (m + 1) x y = (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one
      fun i ↦ dist (pathComp σ i x) (pathComp σ i y) := rfl

/-- At horizon `1`, `pathDynDist σ 1 x y = dist x y`. -/
theorem pathDynDist_one {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (x y : X) :
    pathDynDist σ 1 x y = dist x y := orbitDynDist_one (x, σ) (y, σ)

/-- Self-distance vanishes: `pathDynDist σ n x x = 0`. -/
@[simp, grind =] theorem pathDynDist_self {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) (x : X) :
    pathDynDist σ n x x = 0 := orbitDynDist_self n (x, σ)

/-- Symmetry of `pathDynDist`. -/
theorem pathDynDist_comm {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) (x y : X) :
    pathDynDist σ n x y = pathDynDist σ n y x := orbitDynDist_comm n (x, σ) (y, σ)

/-- Nonnegativity of `pathDynDist`. -/
theorem pathDynDist_nonneg {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) (x y : X) :
    0 ≤ pathDynDist σ n x y := orbitDynDist_nonneg n (x, σ) (y, σ)

/-- Triangle inequality for `pathDynDist`. -/
theorem pathDynDist_triangle {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (n : ℕ) (x y z : X) :
    pathDynDist σ n x z ≤ pathDynDist σ n x y + pathDynDist σ n y z :=
  orbitDynDist_triangle n (x, σ) (y, σ) (z, σ)

/-- Each coordinate distance at `i < n` is bounded above by `pathDynDist σ n x y`. -/
theorem dist_pathComp_le_pathDynDist {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {i n : ℕ} (hi : i < n)
    (x y : X) : dist (pathComp σ i x) (pathComp σ i y) ≤ pathDynDist σ n x y :=
  dist_pathComp_le_orbitDynDist hi (x, σ) (y, σ)

/-- Strict upper-bound characterization of `pathDynDist σ n x y < r` for `0 < n`. -/
theorem pathDynDist_lt_iff {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {n : ℕ} (hn : 0 < n) {x y : X}
    {r : ℝ} :
    pathDynDist σ n x y < r ↔ ∀ i < n, dist (pathComp σ i x) (pathComp σ i y) < r :=
  orbitDynDist_lt_iff hn

/-- Predicate that `R ⊆ admissibleDomain 𝔙 σ` is a `(σ, n, ε)`-spanning subset of
`admissibleDomain 𝔙 σ`. -/
def IsPathSpanningSet (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) (R : Set X) :
    Prop :=
  R ⊆ admissibleDomain 𝔙 σ ∧
    ∀ x ∈ admissibleDomain 𝔙 σ, ∃ y ∈ R, ∀ i < n, dist (pathComp σ i x) (pathComp σ i y) < ε

/-- Definitional unfolding of `IsPathSpanningSet`. -/
theorem isPathSpanningSet_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ)
    (R : Set X) :
    IsPathSpanningSet 𝔙 σ n ε R = (R ⊆ admissibleDomain 𝔙 σ ∧
      ∀ x ∈ admissibleDomain 𝔙 σ, ∃ y ∈ R,
        ∀ i < n, dist (pathComp σ i x) (pathComp σ i y) < ε) := rfl

/-- Unfolding equivalence for `IsPathSpanningSet`. -/
@[simp, grind =] theorem isPathSpanningSet_iff {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {n : ℕ}
    {ε : ℝ} {R : Set X} :
    IsPathSpanningSet 𝔙 σ n ε R ↔ R ⊆ admissibleDomain 𝔙 σ ∧
      ∀ x ∈ admissibleDomain 𝔙 σ, ∃ y ∈ R,
        ∀ i < n, dist (pathComp σ i x) (pathComp σ i y) < ε := Iff.rfl

/-- Minimum cardinality in `ℕ∞` of a `(σ, n, ε)`-spanning subset of `admissibleDomain 𝔙 σ`. -/
noncomputable def pathMinSpanCard (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨅ (R : Set X) (_ : IsPathSpanningSet 𝔙 σ n ε R), R.encard

/-- Definitional unfolding of `pathMinSpanCard`. -/
theorem pathMinSpanCard_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) :
    pathMinSpanCard 𝔙 σ n ε = ⨅ (R : Set X) (_ : IsPathSpanningSet 𝔙 σ n ε R), R.encard := rfl

/-- Every `(σ, n, ε)`-spanning set `R` bounds `pathMinSpanCard 𝔙 σ n ε` above by `R.encard`. -/
theorem IsPathSpanningSet.pathMinSpanCard_le {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {n : ℕ}
    {ε : ℝ} {R : Set X} (hR : IsPathSpanningSet 𝔙 σ n ε R) :
    pathMinSpanCard 𝔙 σ n ε ≤ R.encard := iInf₂_le R hR

/-- Predicate that `S ⊆ admissibleDomain 𝔙 σ` is a `(σ, n, ε)`-separated set. -/
def IsPathSeparatedSet (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) (S : Set X) :
    Prop :=
  S ⊆ admissibleDomain 𝔙 σ ∧
    S.Pairwise fun x y ↦ ∃ i < n, ε ≤ dist (pathComp σ i x) (pathComp σ i y)

/-- Definitional unfolding of `IsPathSeparatedSet`. -/
theorem isPathSeparatedSet_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ)
    (S : Set X) :
    IsPathSeparatedSet 𝔙 σ n ε S = (S ⊆ admissibleDomain 𝔙 σ ∧
      S.Pairwise fun x y ↦ ∃ i < n, ε ≤ dist (pathComp σ i x) (pathComp σ i y)) := rfl

/-- Unfolding equivalence for `IsPathSeparatedSet`. -/
@[simp, grind =] theorem isPathSeparatedSet_iff {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {n : ℕ}
    {ε : ℝ} {S : Set X} :
    IsPathSeparatedSet 𝔙 σ n ε S ↔ S ⊆ admissibleDomain 𝔙 σ ∧
      S.Pairwise fun x y ↦ ∃ i < n, ε ≤ dist (pathComp σ i x) (pathComp σ i y) := Iff.rfl

/-- Maximum cardinality $s(\sigma, n, \varepsilon)$ in `ℕ∞` of a `(σ, n, ε)`-separated subset of
`admissibleDomain 𝔙 σ`. -/
noncomputable def pathMaxSepCard (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) : ℕ∞ :=
  ⨆ (S : Set X) (_ : IsPathSeparatedSet 𝔙 σ n ε S), S.encard

/-- Definitional unfolding of `pathMaxSepCard`. -/
theorem pathMaxSepCard_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) :
    pathMaxSepCard 𝔙 σ n ε = ⨆ (S : Set X) (_ : IsPathSeparatedSet 𝔙 σ n ε S), S.encard := rfl

/-- Every `(σ, n, ε)`-separated set `S` bounds `pathMaxSepCard 𝔙 σ n ε` below by `S.encard`. -/
theorem IsPathSeparatedSet.le_pathMaxSepCard {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {n : ℕ}
    {ε : ℝ} {S : Set X} (hS : IsPathSeparatedSet 𝔙 σ n ε S) :
    S.encard ≤ pathMaxSepCard 𝔙 σ n ε :=
  le_iSup₂ (f := fun (S : Set X) (_ : IsPathSeparatedSet 𝔙 σ n ε S) ↦ S.encard) S hS

/-- Embedding a `(σ, n, ε)`-separated subset `S ⊆ Σ_σ` into `Ψ(X)` via `x ↦ (x, σ)` yields an
`(n, ε)`-separated subset of `orbitSpace 𝔙`. -/
theorem IsPathSeparatedSet.isSeparatedSet_image {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙} {n : ℕ}
    {ε : ℝ} {S : Set X} (hS : IsPathSeparatedSet 𝔙 σ n ε S) :
    IsSeparatedSet 𝔙 n ε (S.image fun x ↦ (x, σ)) :=
  ⟨by rintro _ ⟨x, hxS, rfl⟩; exact mem_admissiblePaths_iff_mem_admissibleDomain.mpr (hS.1 hxS),
   by rintro _ ⟨x, hxS, rfl⟩ _ ⟨y, hyS, rfl⟩ hne
      exact hS.2 hxS hyS fun h ↦ hne (congrArg (fun z ↦ (z, σ)) h)⟩

/-- Pathwise separation count never exceeds global separation count:
`pathMaxSepCard 𝔙 σ n ε ≤ maxSepCard 𝔙 n ε`. -/
theorem pathMaxSepCard_le_maxSepCard (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) (ε : ℝ) :
    pathMaxSepCard 𝔙 σ n ε ≤ maxSepCard 𝔙 n ε := by
  refine iSup₂_le fun S hS ↦ ?_
  have hinj : Function.Injective fun x : X ↦ (x, σ) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.encard_image]; exact hS.isSeparatedSet_image.le_maxSepCard

/-- Existence of an inclusion-maximal `(σ, n, ε)`-separated subset of `admissibleDomain 𝔙 σ` via
Zorn's lemma. -/
theorem exists_maximal_isPathSeparatedSet (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ)
    (ε : ℝ) : ∃ S : Set X, Maximal (IsPathSeparatedSet 𝔙 σ n ε) S := by
  refine zorn_subset {S | IsPathSeparatedSet 𝔙 σ n ε S} fun c hc hchain ↦ ⟨⋃₀ c, ⟨?_, ?_⟩, ?_⟩
  · rintro x ⟨S, hSc, hxS⟩; exact (hc hSc).1 hxS
  · rintro x ⟨S₁, hS₁c, hx₁⟩ y ⟨S₂, hS₂c, hy₂⟩ hne
    rcases hchain.total hS₁c hS₂c with h12 | h21
    · exact (hc hS₂c).2 (h12 hx₁) hy₂ hne
    · exact (hc hS₁c).2 hx₁ (h21 hy₂) hne
  · exact fun S hSc ↦ subset_sUnion_of_mem hSc

/-- Every inclusion-maximal `(σ, n, ε)`-separated set is `(σ, n, ε)`-spanning when `0 < ε`. -/
theorem isPathSpanningSet_of_maximal_isPathSeparatedSet {𝔙 : FunctionSystem X} {σ : IFSPath 𝔙}
    {n : ℕ} {ε : ℝ} (hε : 0 < ε) {S : Set X} (hS : Maximal (IsPathSeparatedSet 𝔙 σ n ε) S) :
    IsPathSpanningSet 𝔙 σ n ε S := by
  refine ⟨hS.prop.1, fun x hx ↦ ?_⟩
  by_contra! hfar
  have hx_notMem : x ∉ S := fun hxS ↦ by
    obtain ⟨i, _, hge⟩ := hfar x hxS; rw [dist_self] at hge; exact hge.not_gt hε
  have hins : IsPathSeparatedSet 𝔙 σ n ε (insert x S) := by
    refine ⟨insert_subset hx hS.prop.1, fun a ha b hb hab ↦ ?_⟩
    rcases mem_insert_iff.mp ha with rfl | haS <;> rcases mem_insert_iff.mp hb with rfl | hbS
    · exact absurd rfl hab
    · exact hfar b hbS
    · obtain ⟨i, hi, hge⟩ := hfar a haS; exact ⟨i, hi, by rwa [dist_comm]⟩
    · exact hS.prop.2 haS hbS hab
  exact hx_notMem (hS.le_of_ge hins (subset_insert x S) (mem_insert x S))

/-- Pathwise spanning-vs-separated cardinality bound `pathMinSpanCard ≤ pathMaxSepCard`. -/
theorem pathMinSpanCard_le_pathMaxSepCard (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) : pathMinSpanCard 𝔙 σ n ε ≤ pathMaxSepCard 𝔙 σ n ε := by
  obtain ⟨S, hS⟩ := exists_maximal_isPathSeparatedSet 𝔙 σ n ε
  exact (isPathSpanningSet_of_maximal_isPathSeparatedSet hε hS).pathMinSpanCard_le.trans
    hS.prop.le_pathMaxSepCard

/-- Pathwise scale separated entropy $\limsup_{n \to \infty} \frac{1}{n} \log s(\sigma, n,
\varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def orbitPathScaleEntropySep (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (ε : ℝ) :
    ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ enatLog (pathMaxSepCard 𝔙 σ n ε) / (n : ℝ≥0∞)) atTop

/-- Definitional formula for `orbitPathScaleEntropySep`. -/
theorem orbitPathScaleEntropySep_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (ε : ℝ) :
    orbitPathScaleEntropySep 𝔙 σ ε =
      limsup (fun n : ℕ ↦ enatLog (pathMaxSepCard 𝔙 σ n ε) / (n : ℝ≥0∞)) atTop := rfl

/-- Pathwise orbit metric mean dimension $\mathrm{omdim}(X, \mathfrak{V}, \sigma) =
\liminf_{\varepsilon \to 0^+} \frac{1}{|\log \varepsilon|} \limsup_{n \to \infty} \frac{1}{n}
\log s(\sigma, n, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def orbitPathMetricMeanDim (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) : ℝ≥0∞ :=
  liminf (fun ε : ℝ ↦ orbitPathScaleEntropySep 𝔙 σ ε / ENNReal.ofReal |Real.log ε|) (𝓝[>] 0)

/-- Definitional formula for `orbitPathMetricMeanDim`. -/
theorem orbitPathMetricMeanDim_def (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    orbitPathMetricMeanDim 𝔙 σ =
      liminf (fun ε : ℝ ↦ orbitPathScaleEntropySep 𝔙 σ ε / ENNReal.ofReal |Real.log ε|)
        (𝓝[>] 0) := rfl

/-- System orbit metric mean dimension $\mathrm{omdim}(X, \mathfrak{V}) = \sup_{\sigma \in \Sigma}
\mathrm{omdim}(X, \mathfrak{V}, \sigma)$ in `ℝ≥0∞`. -/
noncomputable def orbitMetricMeanDim (𝔙 : FunctionSystem X) : ℝ≥0∞ :=
  ⨆ σ : IFSPath 𝔙, orbitPathMetricMeanDim 𝔙 σ

/-- Definitional formula for `orbitMetricMeanDim`. -/
theorem orbitMetricMeanDim_def (𝔙 : FunctionSystem X) :
    orbitMetricMeanDim 𝔙 = ⨆ σ : IFSPath 𝔙, orbitPathMetricMeanDim 𝔙 σ := rfl

/-- Pathwise orbit metric mean dimension bounds `orbitMetricMeanDim 𝔙` from below. -/
theorem orbitPathMetricMeanDim_le_orbitMetricMeanDim (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    orbitPathMetricMeanDim 𝔙 σ ≤ orbitMetricMeanDim 𝔙 := le_iSup (orbitPathMetricMeanDim 𝔙) σ

/-- Pathwise orbit metric mean dimension is bounded above by `lowerMetricMeanDim 𝔙`. -/
theorem orbitPathMetricMeanDim_le_lowerMetricMeanDim (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    orbitPathMetricMeanDim 𝔙 σ ≤ lowerMetricMeanDim 𝔙 := by
  rw [orbitPathMetricMeanDim_def, lowerMetricMeanDim_eq_liminf_sep]
  refine liminf_le_liminf (Eventually.of_forall fun ε ↦ ENNReal.div_le_div_right ?_ _)
  exact limsup_le_limsup (Eventually.of_forall fun n ↦
    ENNReal.div_le_div_right (enatLog_mono (pathMaxSepCard_le_maxSepCard 𝔙 σ n ε)) _)

/-- **Lemma 3.1 (`\label{l2}`)**: $\mathrm{omdim}(X, \mathfrak{V}) \le
\underline{\mathrm{mdim}}_M(X, \mathfrak{V})$. -/
theorem orbitMetricMeanDim_le_lowerMetricMeanDim (𝔙 : FunctionSystem X) :
    orbitMetricMeanDim 𝔙 ≤ lowerMetricMeanDim 𝔙 :=
  iSup_le (orbitPathMetricMeanDim_le_lowerMetricMeanDim 𝔙)

end OrbitMetricMeanDimension

/-! ## Section 2: Pair-Cover Decomposition and Lipschitz Partition Weights -/

section PairCoverAndWeights

/-- Common join $\bigvee_{i=0}^{r-1} \{U_i, V_i\}$ of `r` two-element covers `{U_i, V_i}` of `X`. -/
noncomputable def pairJoinCover {X : Type*} {r : ℕ} (U V : Fin r → Set X) : Finset (Set X) :=
  let := Classical.decEq (Set X)
  (Finset.univ : Finset (Fin r → Bool)).image fun b ↦ ⋂ i : Fin r, if b i then V i else U i

/-- Definitional formula for `pairJoinCover`. -/
theorem pairJoinCover_def {X : Type*} {r : ℕ} (U V : Fin r → Set X) :
    pairJoinCover U V =
      let := Classical.decEq (Set X)
      (Finset.univ : Finset (Fin r → Bool)).image fun b ↦
        ⋂ i : Fin r, if b i then V i else U i := rfl

/-- Membership characterization for `pairJoinCover U V`. -/
@[simp, grind =] theorem mem_pairJoinCover_iff {X : Type*} {r : ℕ} {U V : Fin r → Set X}
    {W : Set X} :
    W ∈ pairJoinCover U V ↔ ∃ b : Fin r → Bool, (⋂ i : Fin r, if b i then V i else U i) = W := by
  classical simp [pairJoinCover_def]

/-- Every member of `pairJoinCover U V` is open when all `U i` and `V i` are open. -/
theorem isOpen_mem_pairJoinCover {X : Type*} [TopologicalSpace X] {r : ℕ} {U V : Fin r → Set X}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) {W : Set X} (hW : W ∈ pairJoinCover U V) :
    IsOpen W := by
  obtain ⟨b, rfl⟩ := mem_pairJoinCover_iff.mp hW
  refine isOpen_iInter_of_finite fun i ↦ ?_
  cases b i <;> [exact hU i; exact hV i]

/-- `pairJoinCover U V` covers `Set.univ` whenever `U i ∪ V i = Set.univ` for all `i : Fin r`. -/
theorem isOpenCoverOn_pairJoinCover {X : Type*} [TopologicalSpace X] {r : ℕ} {U V : Fin r → Set X}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hcov : ∀ i, U i ∪ V i = Set.univ) :
    IsOpenCoverOn Set.univ (pairJoinCover U V) := by
  classical
  refine ⟨fun W hW ↦ isOpen_mem_pairJoinCover hU hV hW, fun x _ ↦ ?_⟩
  let b : Fin r → Bool := fun i ↦ decide (x ∈ V i)
  refine mem_iUnion₂.mpr ⟨⋂ i : Fin r, if b i then V i else U i,
    mem_pairJoinCover_iff.mpr ⟨b, rfl⟩, mem_iInter.mpr fun i ↦ ?_⟩
  by_cases hxV : x ∈ V i
  · simp [b, hxV]
  · have hxU : x ∈ U i := ((Set.ext_iff.mp (hcov i) x).mpr (mem_univ x)).resolve_right hxV
    simp [b, hxV, hxU]

/-- **Two-element open-cover decomposition**: on a nonempty compact metric space `X`, any finite
open cover `α` of `Set.univ` is refined on `Set.univ` by a finite join `pairJoinCover U V` of
proper two-element open covers `{U i, V i}` (`U i ≠ univ`, `V i ≠ univ`, `U i ∪ V i = univ`). -/
theorem exists_pairJoin_refinesOn {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {α : Finset (Set X)} (hα : IsOpenCoverOn Set.univ α) :
    ∃ (r : ℕ) (U V : Fin r → Set X),
      (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, U i ≠ Set.univ) ∧ (∀ i, V i ≠ Set.univ) ∧
      (∀ i, U i ∪ V i = Set.univ) ∧ RefinesOn Set.univ (pairJoinCover U V) α := by
  classical
  by_cases huniv : ∃ A ∈ α, A = Set.univ
  · obtain ⟨A, hA, rfl⟩ := huniv
    exact ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun _ _ ↦ ⟨Set.univ, hA, fun _ hx ↦ ⟨trivial, hx.2⟩⟩⟩
  · push Not at huniv
    let e := α.equivFin
    let A : Fin α.card → Set X := fun i ↦ (e.symm i).1
    have hA_mem : ∀ i, A i ∈ α := fun i ↦ (e.symm i).2
    have hA_open : ∀ i, IsOpen (A i) := fun i ↦ hα.1 (A i) (hA_mem i)
    have hA_cov : (⋃ i, A i) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_univ, iff_true]
      obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp (hα.2 (mem_univ x))
      exact ⟨e ⟨W, hW⟩, by simpa [A] using hxW⟩
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hA_open
      (hA_cov ▸ Subset.rfl)
    have hA_ne : ∀ i, A i ≠ Set.univ := fun i ↦ huniv (A i) (hA_mem i)
    have hAc_ne : ∀ i, (A i)ᶜ.Nonempty := fun i ↦ nonempty_compl.mpr (hA_ne i)
    let U₀ : Fin α.card → Set X := fun i ↦ {x : X | δ / 2 < Metric.infDist x (A i)ᶜ}
    let V₀ : Fin α.card → Set X := fun i ↦ {x : X | Metric.infDist x (A i)ᶜ < δ}
    have hU₀_sub : ∀ i, U₀ i ⊆ A i := fun i x hx ↦ notMem_compl_iff.mp
      (((hA_open i).isClosed_compl.notMem_iff_infDist_pos (hAc_ne i)).mpr
        (lt_trans (half_pos hδ) hx))
    have hV₀_inter : (⋂ i : Fin α.card, V₀ i) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨i, hball⟩ := hleb x (mem_univ x)
      refine ⟨i, not_lt.mpr ((Metric.le_infDist (hAc_ne i)).mpr fun y hy ↦ ?_)⟩
      by_contra hlt
      exact hy (hball (Metric.mem_ball.mpr (by rw [dist_comm]; exact not_le.mp hlt)))
    let Sgood : Finset (Fin α.card) := Finset.univ.filter fun i ↦ V₀ i ≠ Set.univ
    let eg := Sgood.equivFin
    let U : Fin Sgood.card → Set X := fun j ↦ U₀ (eg.symm j).1
    let V : Fin Sgood.card → Set X := fun j ↦ V₀ (eg.symm j).1
    refine ⟨Sgood.card, U, V,
      fun _ ↦ isOpen_lt continuous_const (Metric.continuous_infDist_pt _),
      fun _ ↦ isOpen_lt (Metric.continuous_infDist_pt _) continuous_const,
      fun j hEq ↦ hA_ne (eg.symm j).1
        (univ_subset_iff.mp (by rw [← hEq]; exact hU₀_sub (eg.symm j).1)),
      fun j ↦ (Finset.mem_filter.mp (eg.symm j).2).2,
      fun _ ↦ eq_univ_of_forall fun x ↦ by
        rcases lt_or_ge (δ / 2) (Metric.infDist x (A _)ᶜ) with hgt | hle
        · exact Or.inl hgt
        · exact Or.inr (lt_of_le_of_lt hle (half_lt_self hδ)),
      fun W hW ↦ ?_⟩
    obtain ⟨b, rfl⟩ := mem_pairJoinCover_iff.mp hW
    by_cases hex : ∃ j : Fin Sgood.card, b j = false
    · obtain ⟨j, hj⟩ := hex
      refine ⟨A (eg.symm j).1, hA_mem _, fun x hx ↦ ⟨hU₀_sub _ ?_, hx.2⟩⟩
      simpa [hj, U] using mem_iInter.mp hx.1 j
    · push Not at hex
      have hemp : (⋂ j : Fin Sgood.card, if b j then V j else U j) = ∅ := by
        ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
        obtain ⟨i, hxi⟩ := not_forall.mp
          (mem_iInter.not.mp (by rw [hV₀_inter]; exact notMem_empty x))
        have hiS : i ∈ Sgood := Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, fun hEq ↦ hxi (hEq ▸ mem_univ x)⟩
        refine ⟨eg ⟨i, hiS⟩, ?_⟩
        have hbt : b (eg ⟨i, hiS⟩) = true := Bool.eq_true_of_not_eq_false (hex _)
        simpa [hbt, V] using hxi
      obtain ⟨x₀⟩ := ‹Nonempty X›
      obtain ⟨A₀, hA₀, _⟩ := mem_iUnion₂.mp (hα.2 (mem_univ x₀))
      refine ⟨A₀, hA₀, ?_⟩; rw [hemp, empty_inter]; exact empty_subset _

/-- Continuous partition weight $w_{U, V}(x) = \frac{d(x, X \setminus V)}{d(x, X \setminus V) +
d(x, X \setminus U)} \in [0, 1]$ attached to a two-element cover `{U, V}`. -/
noncomputable def pairWeight {X : Type*} [PseudoMetricSpace X] (U V : Set X) (x : X) : ℝ :=
  Metric.infDist x Vᶜ / (Metric.infDist x Vᶜ + Metric.infDist x Uᶜ)

/-- Definitional formula for `pairWeight`. -/
theorem pairWeight_def {X : Type*} [PseudoMetricSpace X] (U V : Set X) (x : X) :
    pairWeight U V x = Metric.infDist x Vᶜ / (Metric.infDist x Vᶜ + Metric.infDist x Uᶜ) := rfl

/-- Nonnegativity `0 ≤ pairWeight U V x`. -/
theorem pairWeight_nonneg {X : Type*} [PseudoMetricSpace X] (U V : Set X) (x : X) :
    0 ≤ pairWeight U V x :=
  div_nonneg Metric.infDist_nonneg (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)

/-- Upper bound `pairWeight U V x ≤ 1`. -/
theorem pairWeight_le_one {X : Type*} [PseudoMetricSpace X] (U V : Set X) (x : X) :
    pairWeight U V x ≤ 1 := by
  rw [pairWeight_def]
  rcases eq_or_lt_of_le (add_nonneg (Metric.infDist_nonneg (x := x) (s := Vᶜ))
    (Metric.infDist_nonneg (x := x) (s := Uᶜ))) with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one hpos]; exact le_add_of_nonneg_right Metric.infDist_nonneg

/-- Membership in `[0, 1]`: `pairWeight U V x ∈ Icc 0 1`. -/
theorem pairWeight_mem_Icc {X : Type*} [PseudoMetricSpace X] (U V : Set X) (x : X) :
    pairWeight U V x ∈ Icc (0 : ℝ) 1 := ⟨pairWeight_nonneg U V x, pairWeight_le_one U V x⟩

/-- Strict positivity of `Metric.infDist x Vᶜ + Metric.infDist x Uᶜ` on a proper two-element
open cover `{U, V}` of `Set.univ`. -/
theorem infDist_compl_add_pos {X : Type*} [PseudoMetricSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hU_ne : U ≠ Set.univ) (hV_ne : V ≠ Set.univ) (hcov : U ∪ V = Set.univ)
    (x : X) : 0 < Metric.infDist x Vᶜ + Metric.infDist x Uᶜ := by
  rcases (hcov ▸ mem_univ x : x ∈ U ∪ V) with hxU | hxV
  · have hpos : 0 < Metric.infDist x Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hU_ne)).mp
        (notMem_compl_iff.mpr hxU)
    linarith [Metric.infDist_nonneg (x := x) (s := Vᶜ)]
  · have hpos : 0 < Metric.infDist x Vᶜ :=
      (hV.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hV_ne)).mp
        (notMem_compl_iff.mpr hxV)
    linarith [Metric.infDist_nonneg (x := x) (s := Uᶜ)]

/-- On a proper two-element open cover `{U, V}`, `0 < pairWeight U V x ↔ x ∈ V`. -/
theorem pairWeight_pos_iff {X : Type*} [PseudoMetricSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hU_ne : U ≠ Set.univ) (hV_ne : V ≠ Set.univ) (hcov : U ∪ V = Set.univ)
    {x : X} : 0 < pairWeight U V x ↔ x ∈ V := by
  rw [pairWeight_def, div_pos_iff_of_pos_right (infDist_compl_add_pos hU hV hU_ne hV_ne hcov x),
    ← notMem_compl_iff, hV.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hV_ne)]

/-- On a proper two-element open cover `{U, V}`, `pairWeight U V x < 1 ↔ x ∈ U`. -/
theorem pairWeight_lt_one_iff {X : Type*} [PseudoMetricSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hU_ne : U ≠ Set.univ) (hV_ne : V ≠ Set.univ) (hcov : U ∪ V = Set.univ)
    {x : X} : pairWeight U V x < 1 ↔ x ∈ U := by
  rw [pairWeight_def, div_lt_one (infDist_compl_add_pos hU hV hU_ne hV_ne hcov x),
    lt_add_iff_pos_right, ← notMem_compl_iff,
    hU.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr hU_ne)]

/-- On a compact pseudometric space `X`, `pairWeight U V` is globally Lipschitz with a constant
`L ≥ 1`. -/
theorem exists_lipschitzWith_pairWeight {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hU_ne : U ≠ Set.univ) (hV_ne : V ≠ Set.univ)
    (hcov : U ∪ V = Set.univ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y : X, |pairWeight U V x - pairWeight U V y| ≤ L * dist x y := by
  by_cases hEmp : IsEmpty X
  · exact ⟨1, le_rfl, fun x ↦ hEmp.elim x⟩
  · have hne : Nonempty X := not_isEmpty_iff.mp hEmp
    let d : X → ℝ := fun x ↦ Metric.infDist x Vᶜ + Metric.infDist x Uᶜ
    have hd_pos : ∀ x : X, 0 < d x := infDist_compl_add_pos hU hV hU_ne hV_ne hcov
    obtain ⟨x₀, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((Metric.continuous_infDist_pt Vᶜ).add (Metric.continuous_infDist_pt Uᶜ)).continuousOn
    let c : ℝ := d x₀
    have hc_pos : 0 < c := hd_pos x₀
    have hc_le : ∀ x : X, c ≤ d x := fun x ↦ hmin (mem_univ x)
    refine ⟨max 1 (3 / c), le_max_left _ _, fun x y ↦ ?_⟩
    have hfy_nn : 0 ≤ Metric.infDist y Vᶜ := Metric.infDist_nonneg
    have hfy_le : Metric.infDist y Vᶜ ≤ d y := le_add_of_nonneg_right Metric.infDist_nonneg
    have hdx_pos : 0 < d x := hd_pos x; have hdy_pos : 0 < d y := hd_pos y
    have hlip_f : |Metric.infDist x Vᶜ - Metric.infDist y Vᶜ| ≤ dist x y :=
      abs_sub_le_iff.mpr ⟨by linarith [@Metric.infDist_le_infDist_add_dist _ _ Vᶜ x y],
        by linarith [@Metric.infDist_le_infDist_add_dist _ _ Vᶜ y x, dist_comm x y]⟩
    have hlip_g : |Metric.infDist x Uᶜ - Metric.infDist y Uᶜ| ≤ dist x y :=
      abs_sub_le_iff.mpr ⟨by linarith [@Metric.infDist_le_infDist_add_dist _ _ Uᶜ x y],
        by linarith [@Metric.infDist_le_infDist_add_dist _ _ Uᶜ y x, dist_comm x y]⟩
    have hlip_d : |d y - d x| ≤ 2 * dist x y := by
      have heq : d y - d x =
          (Metric.infDist y Vᶜ - Metric.infDist x Vᶜ) +
          (Metric.infDist y Uᶜ - Metric.infDist x Uᶜ) := by dsimp [d]; ring
      rw [abs_sub_comm (Metric.infDist x Vᶜ) _] at hlip_f
      rw [abs_sub_comm (Metric.infDist x Uᶜ) _] at hlip_g
      rw [heq]; linarith [abs_add_le (Metric.infDist y Vᶜ - Metric.infDist x Vᶜ)
        (Metric.infDist y Uᶜ - Metric.infDist x Uᶜ)]
    have hnum : |Metric.infDist x Vᶜ * d y - Metric.infDist y Vᶜ * d x| ≤ 3 * d y * dist x y := by
      rw [show Metric.infDist x Vᶜ * d y - Metric.infDist y Vᶜ * d x =
          (Metric.infDist x Vᶜ - Metric.infDist y Vᶜ) * d y +
          Metric.infDist y Vᶜ * (d y - d x) by ring]
      have h1 : |(Metric.infDist x Vᶜ - Metric.infDist y Vᶜ) * d y| ≤ dist x y * d y := by
        rw [abs_mul, abs_of_pos hdy_pos]; exact mul_le_mul_of_nonneg_right hlip_f hdy_pos.le
      have h2 : |Metric.infDist y Vᶜ * (d y - d x)| ≤ d y * (2 * dist x y) := by
        rw [abs_mul, abs_of_nonneg hfy_nn]; exact mul_le_mul hfy_le hlip_d (abs_nonneg _) hdy_pos.le
      linarith [abs_add_le ((Metric.infDist x Vᶜ - Metric.infDist y Vᶜ) * d y)
        (Metric.infDist y Vᶜ * (d y - d x))]
    have hdiv : |pairWeight U V x - pairWeight U V y| =
        |Metric.infDist x Vᶜ * d y - Metric.infDist y Vᶜ * d x| / (d x * d y) := by
      rw [pairWeight_def, pairWeight_def, div_sub_div _ _ hdx_pos.ne' hdy_pos.ne', abs_div,
        abs_of_pos (mul_pos hdx_pos hdy_pos)]
      congr 2; ring
    rw [hdiv, div_le_iff₀ (mul_pos hdx_pos hdy_pos)]
    have h3 : 3 * d y * dist x y ≤ (3 / c) * dist x y * (d x * d y) := by
      have hcx : 3 ≤ (3 / c) * d x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith [hc_le x]
      calc 3 * d y * dist x y = 3 * (d y * dist x y) := by ring
        _ ≤ ((3 / c) * d x) * (d y * dist x y) :=
          mul_le_mul_of_nonneg_right hcx (mul_nonneg hdy_pos.le dist_nonneg)
        _ = (3 / c) * dist x y * (d x * d y) := by ring
    exact hnum.trans (h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg) (mul_pos hdx_pos hdy_pos).le))

end PairCoverAndWeights

/-! ## Section 3: Orbit Cube Map `F_σ(N, ·)` and Lemma 3.4 -/

section OrbitCubeMapAndLemma34

/-- Orbit cube evaluation map $F_\sigma(N, x) \in [0, 1]^{rN}$ sending $(i, j)$
(`i : Fin r`, `j : Fin N`) to $w_{U_i, V_i}(v^{\sigma(j)}(x))$. -/
noncomputable def orbitCubeMap {X : Type*} [PseudoMetricSpace X] {𝔙 : FunctionSystem X}
    (σ : IFSPath 𝔙) (r N : ℕ) (U V : Fin r → Set X) (x : X) : Fin (r * N) → ℝ :=
  fun k ↦
    let p := finProdFinEquiv.symm k
    pairWeight (U p.1) (V p.1) (pathComp σ p.2.1 x)

/-- Definitional formula for `orbitCubeMap`. -/
theorem orbitCubeMap_def {X : Type*} [PseudoMetricSpace X] {𝔙 : FunctionSystem X}
    (σ : IFSPath 𝔙) (r N : ℕ) (U V : Fin r → Set X) (x : X) :
    orbitCubeMap σ r N U V x = fun k ↦
      let p := finProdFinEquiv.symm k
      pairWeight (U p.1) (V p.1) (pathComp σ p.2.1 x) := rfl

/-- Pointwise evaluation of `orbitCubeMap` at `finProdFinEquiv (i, j)`. -/
@[simp, grind =] theorem orbitCubeMap_apply_prod {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (r N : ℕ) (U V : Fin r → Set X) (x : X) (i : Fin r)
    (j : Fin N) :
    orbitCubeMap σ r N U V x (finProdFinEquiv (i, j)) =
      pairWeight (U i) (V i) (pathComp σ j.1 x) := by
  simp [orbitCubeMap_def]

/-- Every value of `orbitCubeMap σ r N U V x` lies in `[0, 1]^{rN}`. -/
theorem orbitCubeMap_mem_unitCube {X : Type*} [PseudoMetricSpace X] {𝔙 : FunctionSystem X}
    (σ : IFSPath 𝔙) (r N : ℕ) (U V : Fin r → Set X) (x : X) :
    orbitCubeMap σ r N U V x ∈ Icc (0 : Fin (r * N) → ℝ) 1 :=
  ⟨fun _ ↦ pairWeight_nonneg _ _ _, fun _ ↦ pairWeight_le_one _ _ _⟩

/-- Continuity of `orbitCubeMap σ r N U V` on `admissibleDomain 𝔙 σ` when each `pairWeight` is
continuous. -/
theorem continuousOn_orbitCubeMap {X : Type*} [PseudoMetricSpace X] {𝔙 : FunctionSystem X}
    (σ : IFSPath 𝔙) (r N : ℕ) {U V : Fin r → Set X}
    (hw_cont : ∀ i : Fin r, Continuous (pairWeight (U i) (V i))) :
    ContinuousOn (orbitCubeMap σ r N U V) (admissibleDomain 𝔙 σ) := by
  refine continuousOn_pi.mpr fun k ↦ ?_
  let p := finProdFinEquiv.symm k
  exact (hw_cont p.1).comp_continuousOn (continuousOn_pathComp_admissibleDomain 𝔙 σ p.2.1)

/-- Coordinatewise Lipschitz bound for `orbitCubeMap σ r N U V` with respect to
`pathDynDist σ N`. -/
theorem abs_orbitCubeMap_sub_le {X : Type*} [PseudoMetricSpace X] {𝔙 : FunctionSystem X}
    (σ : IFSPath 𝔙) (r N : ℕ) {U V : Fin r → Set X} {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ (i : Fin r) (x y : X),
      |pairWeight (U i) (V i) x - pairWeight (U i) (V i) y| ≤ C * dist x y)
    (x y : X) (k : Fin (r * N)) :
    |orbitCubeMap σ r N U V x k - orbitCubeMap σ r N U V y k| ≤ C * pathDynDist σ N x y := by
  let p := finProdFinEquiv.symm k
  exact (hLip p.1 (pathComp σ p.2.1 x) (pathComp σ p.2.1 y)).trans
    (mul_le_mul_of_nonneg_left (dist_pathComp_le_pathDynDist p.2.2 x y) hC)

private lemma isMapCoverCompatible_of_subspaceOpen_of_fiber_subset {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace X] {A : Set X}
    (hA : IsClosed A) {f : X → Y} (hf : ContinuousOn f A) {α : Finset (Set X)}
    (hα_open : ∀ U ∈ α, IsOpen ((Subtype.val : A → X) ⁻¹' U))
    (hfib : ∀ y ∈ f '' A, ∃ U ∈ α, f ⁻¹' {y} ∩ A ⊆ U) : IsMapCoverCompatible A α f := by
  classical
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
  choose U_of hU_mem hU_sub using fun p : ↥(f '' A) ↦ hfib p.1 p.2
  let K : ↥(f '' A) → Set X := fun p ↦ A \ U_of p
  have hK_comp : ∀ p : ↥(f '' A), IsCompact (K p) := fun p ↦ by
    have himg : (Subtype.val : A → X) '' ((Subtype.val : A → X) ⁻¹' U_of p)ᶜ = K p := by
      ext x
      simp only [K, mem_image, mem_compl_iff, mem_preimage, Subtype.exists, exists_and_left,
        exists_prop, exists_eq_right_right, Set.mem_sdiff]
      exact ⟨fun ⟨hxU, hxA⟩ ↦ ⟨hxA, hxU⟩, fun ⟨hxA, hxU⟩ ↦ ⟨hxU, hxA⟩⟩
    rw [← himg]
    exact ((hα_open (U_of p) (hU_mem p)).isClosed_compl).isCompact.image continuous_subtype_val
  let V : ↥(f '' A) → Set Y := fun p ↦ (f '' K p)ᶜ
  have hV_open : ∀ p : ↥(f '' A), IsOpen (V p) := fun p ↦
    ((hK_comp p).image_of_continuousOn (hf.mono sdiff_subset)).isClosed.isOpen_compl
  obtain ⟨S, hScov⟩ := (hA.isCompact.image_of_continuousOn hf).elim_finite_subcover V hV_open
    fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, fun ⟨x, ⟨hxA, hxU⟩, hfx⟩ ↦ hxU (hU_sub ⟨y, hy⟩ ⟨hfx, hxA⟩)⟩
  refine ⟨S.image V, ⟨fun W hW ↦ ?_, fun y hy ↦ ?_⟩, fun W hW ↦ ?_⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hW; exact hV_open p
  · obtain ⟨p, hpS, hyp⟩ := mem_iUnion₂.mp (hScov hy)
    exact mem_iUnion₂.mpr ⟨V p, Finset.mem_image_of_mem V hpS, hyp⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hW
    exact ⟨U_of p, hU_mem p, fun x ⟨hxV, hxA⟩ ↦ ⟨by_contra fun hxU ↦ hxV ⟨x, ⟨hxA, hxU⟩, rfl⟩, hxA⟩⟩

private def iteratedCylinder {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) (B : ℕ → Set X) : ℕ → Set X
  | 0 => (pathComp σ 0).source ∩ (pathComp σ 0) ⁻¹' B 0
  | m + 1 => iteratedCylinder 𝔙 σ B m ∩
      ((pathComp σ (m + 1)).source ∩ (pathComp σ (m + 1)) ⁻¹' B (m + 1))

private lemma iteratedCylinder_mem_iteratedCover {X : Type*} [TopologicalSpace X]
    (𝔙 : FunctionSystem X) (α : Finset (Set X)) (σ : IFSPath 𝔙) (B : ℕ → Set X) :
    ∀ m : ℕ, (∀ j ≤ m, B j ∈ α) → iteratedCylinder 𝔙 σ B m ∈ iteratedCover 𝔙 α 0 m σ
  | 0, hB => by
    rw [iteratedCover_self]; exact mem_pullbackCover_iff.mpr ⟨B 0, hB 0 le_rfl, rfl⟩
  | m + 1, hB => by
    rw [iteratedCover_succ_right 𝔙 α (Nat.zero_le m)]
    exact mem_coverJoin_iff.mpr ⟨iteratedCylinder 𝔙 σ B m,
      iteratedCylinder_mem_iteratedCover 𝔙 α σ B m fun j hj ↦ hB j (Nat.le_succ_of_le hj),
      (pathComp σ (m + 1)).source ∩ (pathComp σ (m + 1)) ⁻¹' B (m + 1),
      mem_pullbackCover_iff.mpr ⟨B (m + 1), hB (m + 1) le_rfl, rfl⟩, rfl⟩

private lemma mem_iteratedCylinder_iff {X : Type*} [TopologicalSpace X] (𝔙 : FunctionSystem X)
    (σ : IFSPath 𝔙) (B : ℕ → Set X) (x : X) :
    ∀ m : ℕ, x ∈ iteratedCylinder 𝔙 σ B m ↔
      ∀ j ≤ m, x ∈ (pathComp σ j).source ∩ (pathComp σ j) ⁻¹' B j
  | 0 => ⟨fun hx j hj ↦ by obtain rfl := Nat.eq_zero_of_le_zero hj; exact hx, fun h ↦ h 0 le_rfl⟩
  | m + 1 => by
    rw [iteratedCylinder, mem_inter_iff, mem_iteratedCylinder_iff]
    refine ⟨fun ⟨h1, h2⟩ j hj ↦ ?_, fun h ↦
      ⟨fun j hj ↦ h j (Nat.le_succ_of_le hj), h (m + 1) le_rfl⟩⟩
    rcases Nat.of_le_succ hj with hjm | rfl
    · exact h1 j hjm
    · exact h2

/-- **Lemma 3.4 (`\label{4.4}`)**: if `π : (Fin (r * N) → ℝ) → (Fin (r * N) → ℝ)` is continuous on
`orbitCubeMap σ r N U V '' admissibleDomain 𝔙 σ` and preserves `0`- and `1`-coordinates on
`orbitCubeMap σ r N U V '' admissibleDomain 𝔙 σ`, then `π ∘ orbitCubeMap σ r N U V` is
`iteratedCover 𝔙 (pairJoinCover U V) 0 (N - 1) σ`-compatible on `admissibleDomain 𝔙 σ`. -/
theorem isMapCoverCompatible_comp_orbitCubeMap {X : Type*} [MetricSpace X] [CompactSpace X]
    {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) {r N : ℕ} (hN : 0 < N) {U V : Fin r → Set X}
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hU_ne : ∀ i, U i ≠ Set.univ)
    (hV_ne : ∀ i, V i ≠ Set.univ) (hcov : ∀ i, U i ∪ V i = Set.univ)
    {π : (Fin (r * N) → ℝ) → (Fin (r * N) → ℝ)}
    (hπ_cont : ContinuousOn π (orbitCubeMap σ r N U V '' admissibleDomain 𝔙 σ))
    (hπ_bdry : ∀ x ∈ admissibleDomain 𝔙 σ, ∀ k : Fin (r * N),
      (orbitCubeMap σ r N U V x k = 0 → π (orbitCubeMap σ r N U V x) k = 0) ∧
      (orbitCubeMap σ r N U V x k = 1 → π (orbitCubeMap σ r N U V x) k = 1)) :
    IsMapCoverCompatible (admissibleDomain 𝔙 σ)
      (iteratedCover 𝔙 (pairJoinCover U V) 0 (N - 1) σ) (π ∘ orbitCubeMap σ r N U V) := by
  classical
  have hw_cont : ∀ i : Fin r, Continuous (pairWeight (U i) (V i)) := fun i ↦ by
    obtain ⟨L, hL1, hL⟩ :=
      exists_lipschitzWith_pairWeight (hU i) (hV i) (hU_ne i) (hV_ne i) (hcov i)
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / L, div_pos hε (by linarith), fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    calc |pairWeight (U i) (V i) y - pairWeight (U i) (V i) x| ≤ L * dist y x := hL y x
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  refine isMapCoverCompatible_of_subspaceOpen_of_fiber_subset (isClosed_admissibleDomain 𝔙 σ)
    (hπ_cont.comp (continuousOn_orbitCubeMap σ r N hw_cont) (mapsTo_image _ _))
    (fun _ hW ↦ isOpen_subspace_mem_iteratedCover 𝔙
      (fun _ hB ↦ isOpen_mem_pairJoinCover hU hV hB) 0 (N - 1) σ hW)
    fun z _ ↦ ?_
  let B : ℕ → Set X := fun j ↦
    if hj : j < N then
      ⋂ i : Fin r, if decide (z (finProdFinEquiv (i, ⟨j, hj⟩)) = 1) then V i else U i
    else Set.univ
  have hB_mem : ∀ j ≤ N - 1, B j ∈ pairJoinCover U V := fun j hj ↦ by
    have hjN : j < N := by omega
    simp only [B, hjN, ↓reduceDIte, mem_pairJoinCover_iff]
    exact ⟨fun i ↦ decide (z (finProdFinEquiv (i, ⟨j, hjN⟩)) = 1), rfl⟩
  refine ⟨iteratedCylinder 𝔙 σ B (N - 1),
    iteratedCylinder_mem_iteratedCover 𝔙 (pairJoinCover U V) σ B (N - 1) hB_mem, fun x hx ↦ ?_⟩
  rw [mem_iteratedCylinder_iff]
  intro j hj
  have hjN : j < N := by omega
  refine ⟨mem_admissibleDomain_iff.mp hx.2 j, ?_⟩
  simp only [B, hjN, ↓reduceDIte, mem_preimage, mem_iInter]
  intro i
  let k := finProdFinEquiv (i, ⟨j, hjN⟩)
  have hπz : π (orbitCubeMap σ r N U V x) k = z k := congrFun hx.1 k
  have hFk : orbitCubeMap σ r N U V x k =
      pairWeight (U i) (V i) (pathComp σ j x) := orbitCubeMap_apply_prod σ r N U V x i ⟨j, hjN⟩
  by_cases hzk : z k = 1
  · simp only [k, hzk, decide_true, ↓reduceIte]
    by_contra hnotV
    have hw0 : pairWeight (U i) (V i) (pathComp σ j x) = 0 :=
      le_antisymm (not_lt.mp ((pairWeight_pos_iff (hU i) (hV i) (hU_ne i) (hV_ne i)
        (hcov i)).not.mpr hnotV)) (pairWeight_nonneg _ _ _)
    have h0 := (hπ_bdry x hx.2 k).1 (hFk.trans hw0)
    rw [hπz, hzk] at h0; norm_num at h0
  · simp only [k, hzk, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_contra hnotU
    have hw1 : pairWeight (U i) (V i) (pathComp σ j x) = 1 :=
      le_antisymm (pairWeight_le_one _ _ _) (not_lt.mp ((pairWeight_lt_one_iff (hU i) (hV i)
        (hU_ne i) (hV_ne i) (hcov i)).not.mpr hnotU))
    have h1 := (hπ_bdry x hx.2 k).2 (hFk.trans hw1)
    rw [hπz] at h1; exact hzk h1

end OrbitCubeMapAndLemma34

/-! ## Section 4: Volume Avoidance on `(0, 1)^{rN}` (Lemma 3.3) -/

section VolumeAvoidanceLemma33

private lemma exists_finite_pathSpanning_of_pathMaxSepCard_le {X : Type*} [PseudoMetricSpace X]
    (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) (n : ℕ) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hK : pathMaxSepCard 𝔙 σ n ε ≤ (K : ℕ∞)) :
    ∃ R : Finset X, R.card ≤ K ∧ IsPathSpanningSet 𝔙 σ n ε (R : Set X) := by
  classical
  obtain ⟨S, hS⟩ := exists_maximal_isPathSeparatedSet 𝔙 σ n ε
  have hS_enc : S.encard ≤ (K : ℕ∞) := hS.prop.le_pathMaxSepCard.trans hK
  have hS_fin : S.Finite := Set.encard_lt_top_iff.mp (lt_of_le_of_lt hS_enc (ENat.natCast_lt_top K))
  refine ⟨hS_fin.toFinset,
    Nat.cast_le.mp (by rw [← hS_fin.encard_eq_coe_toFinset_card]; exact hS_enc),
    by simpa [Set.Finite.coe_toFinset] using isPathSpanningSet_of_maximal_isPathSeparatedSet hε hS⟩

private lemma volume_coordBall_le {M : ℕ} (z : Fin M → ℝ) (ρ : ℝ) (S : Finset (Fin M)) :
    volume {ξ ∈ pi univ (fun _ : Fin M ↦ Ioo (0 : ℝ) 1) | ∀ k ∈ S, |ξ k - z k| ≤ ρ} ≤
      ENNReal.ofReal (2 * ρ) ^ S.card := by
  classical
  let a : Fin M → ℝ := fun k ↦ if k ∈ S then z k - ρ else 0
  let b : Fin M → ℝ := fun k ↦ if k ∈ S then z k + ρ else 1
  have hsub : {ξ ∈ pi univ (fun _ : Fin M ↦ Ioo (0 : ℝ) 1) | ∀ k ∈ S, |ξ k - z k| ≤ ρ} ⊆
      Icc a b := fun ξ ⟨hξ01, hξS⟩ ↦ ⟨fun k ↦ by
      dsimp only [a]; split_ifs with hk
      · linarith [(abs_le.mp (hξS k hk)).1]
      · exact (hξ01 k trivial).1.le,
    fun k ↦ by
      dsimp only [b]; split_ifs with hk
      · linarith [(abs_le.mp (hξS k hk)).2]
      · exact (hξ01 k trivial).2.le⟩
  refine (volume.mono hsub).trans ?_
  change volume (Icc a b) ≤ ENNReal.ofReal (2 * ρ) ^ S.card
  rw [Real.volume_Icc_pi]
  have hprod : (∏ k : Fin M, ENNReal.ofReal (b k - a k)) =
      ∏ k : Fin M, if k ∈ S then ENNReal.ofReal (2 * ρ) else 1 :=
    Finset.prod_congr rfl fun k _ ↦ by
      dsimp only [a, b]; split_ifs with hk <;> [(congr 1; ring); simp]
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **Lemma 3.3 (`\label{4.3}`)**: if $D = \mathrm{omdim}(X, \mathfrak{V}, \sigma) < \infty$ and
$\varepsilon > 0$, then for all sufficiently large $N \ge 1$ there exists $\xi_0 \in (0, 1)^{rN}$
such that for every coordinate subset $S \subseteq \{0, \dots, rN - 1\}$ with $|S| \ge (D +
\varepsilon) N$ and every $x \in \Sigma_\sigma$, $F_\sigma(N, x)_S \ne (\xi_0)_S$. -/
theorem exists_avoiding_center_orbitCubeMap {X : Type*} [PseudoMetricSpace X]
    {𝔙 : FunctionSystem X} (σ : IFSPath 𝔙) (hD_lt : orbitPathMetricMeanDim 𝔙 σ < ⊤)
    (r : ℕ) {U V : Fin r → Set X} {C : ℝ} (hC : 1 ≤ C)
    (hLip : ∀ (i : Fin r) (x y : X),
      |pairWeight (U i) (V i) x - pairWeight (U i) (V i) y| ≤ C * dist x y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N →
      ∃ ξ₀ : Fin (r * N) → ℝ, (∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1) ∧
        ∀ S : Finset (Fin (r * N)),
          ((orbitPathMetricMeanDim 𝔙 σ).toReal + ε) * (N : ℝ) ≤ (S.card : ℝ) →
          ∀ x ∈ admissibleDomain 𝔙 σ, ∃ k ∈ S, orbitCubeMap σ r N U V x k ≠ ξ₀ k := by
  classical
  let D : ℝ := (orbitPathMetricMeanDim 𝔙 σ).toReal
  have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
  have hD_eq : ENNReal.ofReal D = orbitPathMetricMeanDim 𝔙 σ := ENNReal.ofReal_toReal hD_lt.ne
  let A : ℝ := (2 : ℝ) ^ r * (2 * C) ^ (D + ε)
  have h2C_pos : 0 < 2 * C := by linarith
  have hA_pos : 0 < A := mul_pos (pow_pos zero_lt_two r) (Real.rpow_pos_of_pos h2C_pos _)
  let η : ℝ := min (min (1 / 2) ((2 * C)⁻¹)) ((A⁻¹) ^ (2 / ε))
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (inv_pos.mpr h2C_pos))
    (Real.rpow_pos_of_pos (inv_pos.mpr hA_pos) _)
  have hfreq : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      orbitPathScaleEntropySep 𝔙 σ δ / ENNReal.ofReal |Real.log δ| <
        ENNReal.ofReal (D + ε / 4) := by
    refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
    rw [← orbitPathMetricMeanDim_def, ← hD_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨δ, hδ_lt, hδ_mem⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hη_pos)).exists
  have hδ_pos : 0 < δ := hδ_mem.1
  have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ_mem.2 (min_le_of_left_le (min_le_left _ _))
  have hδ_lt_inv2C : δ < (2 * C)⁻¹ :=
    lt_of_lt_of_le hδ_mem.2 (min_le_of_left_le (min_le_right _ _))
  have hδ_lt_pow : δ < (A⁻¹) ^ (2 / ε) := lt_of_lt_of_le hδ_mem.2 (min_le_right _ _)
  have h2Cδ_pos : 0 < 2 * C * δ := mul_pos h2C_pos hδ_pos
  have h2Cδ_le_one : 2 * C * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδ_lt_inv2C.le h2C_pos.le).trans_eq (mul_inv_cancel₀ h2C_pos.ne')
  have hAδ_lt_one : A * δ ^ (ε / 2) < 1 := by
    have hrpow : δ ^ (ε / 2) < A⁻¹ := by
      have hmul : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
      calc δ ^ (ε / 2) < ((A⁻¹) ^ (2 / ε)) ^ (ε / 2) :=
            Real.rpow_lt_rpow hδ_pos.le hδ_lt_pow (half_pos hε)
        _ = A⁻¹ := by rw [← Real.rpow_mul (inv_nonneg.mpr hA_pos.le), hmul, Real.rpow_one]
    exact (mul_lt_mul_of_pos_left hrpow hA_pos).trans_eq (mul_inv_cancel₀ hA_pos.ne')
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ_pos (by linarith)
  have habs_logδ : |Real.log δ| = -Real.log δ := abs_of_neg hlogδ_neg
  have hlogδ_pos : 0 < -Real.log δ := neg_pos.mpr hlogδ_neg
  have hlog_ne0 : ENNReal.ofReal |Real.log δ| ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (habs_logδ ▸ hlogδ_pos)).ne'
  have hent_lt : orbitPathScaleEntropySep 𝔙 σ δ <
      ENNReal.ofReal ((D + ε / 4) * (-Real.log δ)) := by
    rw [ENNReal.div_lt_iff (Or.inl hlog_ne0) (Or.inl ENNReal.ofReal_ne_top)] at hδ_lt
    exact hδ_lt.trans_eq (by rw [habs_logδ, ← ENNReal.ofReal_mul (by linarith)])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hent_lt (by isBoundedDefault))
  refine ⟨max N₀ 1, fun N hN hN1 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_step := hN₀ N (le_of_max_le_left hN)
  cases hsep : pathMaxSepCard 𝔙 σ N δ with
  | top =>
    rw [hsep, enatLog_top, ENNReal.top_div_of_lt_top (ENNReal.natCast_lt_top N)] at hN_step
    exact False.elim (not_lt_of_ge le_top hN_step)
  | coe sN =>
    have hsN_card_bound : (sN : ℝ) ≤ δ ^ (-(D + ε / 2) * (N : ℝ)) := by
      rcases Nat.eq_zero_or_pos sN with rfl | hs_pos
      · simp only [Nat.cast_zero]; exact (Real.rpow_pos_of_pos hδ_pos _).le
      · rw [hsep, enatLog_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hN_pos,
          ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) hlogδ_pos)] at hN_step
        have hlog_le : Real.log (sN : ℝ) ≤ (D + ε / 2) * (-Real.log δ) * (N : ℝ) := by
          have h1 : Real.log (sN : ℝ) ≤ (D + ε / 4) * (-Real.log δ) * (N : ℝ) :=
            (div_le_iff₀ hN_pos).mp hN_step.le
          have hmul_nn : 0 ≤ (-Real.log δ) * (N : ℝ) := mul_nonneg hlogδ_pos.le hN_pos.le
          nlinarith
        calc (sN : ℝ) = Real.exp (Real.log (sN : ℝ)) :=
              (Real.exp_log (Nat.cast_pos.mpr hs_pos)).symm
          _ ≤ Real.exp ((D + ε / 2) * (-Real.log δ) * (N : ℝ)) := Real.exp_le_exp.mpr hlog_le
          _ = Real.exp (Real.log δ * (-(D + ε / 2) * (N : ℝ))) := by congr 1; ring
          _ = δ ^ (-(D + ε / 2) * (N : ℝ)) := (Real.rpow_def_of_pos hδ_pos _).symm
    obtain ⟨R, hR_card, hR_span⟩ := exists_finite_pathSpanning_of_pathMaxSepCard_le 𝔙 σ N hδ_pos
      hsep.le
    let Ω : Set (Fin (r * N) → ℝ) := pi univ fun _ : Fin (r * N) ↦ Ioo (0 : ℝ) 1
    let bigSubsets : Finset (Finset (Fin (r * N))) :=
      Finset.univ.filter fun S : Finset (Fin (r * N)) ↦ (D + ε) * (N : ℝ) ≤ (S.card : ℝ)
    let ballSlice : Finset (Fin (r * N)) → X → Set (Fin (r * N) → ℝ) := fun S y ↦
      {ξ ∈ Ω | ∀ k ∈ S, |ξ k - orbitCubeMap σ r N U V y k| ≤ C * δ}
    let Bad : Set (Fin (r * N) → ℝ) := ⋃ S ∈ bigSubsets, ⋃ y ∈ R, ballSlice S y
    have hslice_vol : ∀ S ∈ bigSubsets, ∀ y ∈ R,
        volume (ballSlice S y) ≤ ENNReal.ofReal ((2 * C * δ) ^ ((D + ε) * (N : ℝ))) := by
      intro S hS y _
      refine (volume_coordBall_le (orbitCubeMap σ r N U V y) (C * δ) S).trans ?_
      rw [← ENNReal.ofReal_pow (by linarith), ← Real.rpow_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show 2 * (C * δ) = 2 * C * δ by ring]
      exact Real.rpow_le_rpow_of_exponent_ge h2Cδ_pos h2Cδ_le_one (Finset.mem_filter.mp hS).2
    have hBad_vol : volume Bad ≤ ENNReal.ofReal ((A * δ ^ (ε / 2)) ^ N) := by
      refine (measure_biUnion_finset_le bigSubsets _).trans ?_
      have h1 : (∑ S ∈ bigSubsets, volume (⋃ y ∈ R, ballSlice S y)) ≤
          ∑ S ∈ bigSubsets, ENNReal.ofReal ((sN : ℝ) * (2 * C * δ) ^ ((D + ε) * (N : ℝ))) := by
        refine Finset.sum_le_sum fun S hS ↦ (measure_biUnion_finset_le R _).trans ?_
        refine (Finset.sum_le_sum fun y hy ↦ hslice_vol S hS y hy).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR_card)
          (Real.rpow_nonneg h2Cδ_pos.le _))
      refine h1.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard_le : (bigSubsets.card : ℝ) ≤ ((2 : ℝ) ^ r) ^ N := by
        have hsub_le : bigSubsets.card ≤ 2 ^ (r * N) := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_filter_le
            (Finset.univ : Finset (Finset (Fin (r * N))))
            (fun S ↦ (D + ε) * (N : ℝ) ≤ (S.card : ℝ))
        calc (bigSubsets.card : ℝ) ≤ ((2 ^ (r * N) : ℕ) : ℝ) := Nat.cast_le.mpr hsub_le
          _ = ((2 : ℝ) ^ r) ^ N := by push_cast; rw [pow_mul]
      have hinner : (sN : ℝ) * (2 * C * δ) ^ ((D + ε) * (N : ℝ)) ≤
          ((2 * C) ^ (D + ε) * δ ^ (ε / 2)) ^ N := by
        calc (sN : ℝ) * (2 * C * δ) ^ ((D + ε) * (N : ℝ))
            ≤ δ ^ (-(D + ε / 2) * (N : ℝ)) * (2 * C * δ) ^ ((D + ε) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hsN_card_bound (Real.rpow_nonneg h2Cδ_pos.le _)
          _ = (2 * C) ^ ((D + ε) * (N : ℝ)) *
                (δ ^ (-(D + ε / 2) * (N : ℝ)) * δ ^ ((D + ε) * (N : ℝ))) := by
              rw [Real.mul_rpow h2C_pos.le hδ_pos.le]; ring
          _ = (2 * C) ^ ((D + ε) * (N : ℝ)) *
                δ ^ ((-(D + ε / 2) * (N : ℝ)) + (D + ε) * (N : ℝ)) := by
              rw [← Real.rpow_add hδ_pos]
          _ = ((2 * C) ^ (D + ε)) ^ (N : ℝ) * (δ ^ (ε / 2)) ^ (N : ℝ) := by
              rw [← Real.rpow_mul h2C_pos.le, ← Real.rpow_mul hδ_pos.le]; congr 2; ring
          _ = ((2 * C) ^ (D + ε) * δ ^ (ε / 2)) ^ (N : ℝ) :=
              (Real.mul_rpow (Real.rpow_nonneg h2C_pos.le _) (Real.rpow_nonneg hδ_pos.le _)).symm
          _ = ((2 * C) ^ (D + ε) * δ ^ (ε / 2)) ^ N := Real.rpow_natCast _ N
      calc (bigSubsets.card : ℝ) * ((sN : ℝ) * (2 * C * δ) ^ ((D + ε) * (N : ℝ)))
          ≤ ((2 : ℝ) ^ r) ^ N * ((2 * C) ^ (D + ε) * δ ^ (ε / 2)) ^ N :=
            mul_le_mul hcard_le hinner
              (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg h2Cδ_pos.le _))
              (pow_nonneg (pow_nonneg zero_le_two r) N)
        _ = (A * δ ^ (ε / 2)) ^ N := by rw [← mul_pow]; dsimp only [A]; ring
    have hBad_lt_one : volume Bad < volume Ω := by
      rw [show volume Ω = 1 by simp [Ω, Real.volume_pi_Ioo]]
      exact hBad_vol.trans_lt (ENNReal.ofReal_lt_one.mpr (pow_lt_one₀
        (mul_nonneg hA_pos.le (Real.rpow_nonneg hδ_pos.le _)) hAδ_lt_one
        (Nat.one_le_iff_ne_zero.mp hN1)))
    have hdiff_ne : (Ω \ Bad).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
      exact not_lt_of_ge (volume.mono hemp) hBad_lt_one
    obtain ⟨ξ₀, hξ₀_Ω, hξ₀_notBad⟩ := hdiff_ne
    refine ⟨ξ₀, fun k ↦ hξ₀_Ω k trivial, fun S hS x hx ↦ ?_⟩
    obtain ⟨y, hyR, hydist⟩ := hR_span.2 x hx
    have hnot_slice : ξ₀ ∉ ballSlice S y := fun hsl ↦ hξ₀_notBad
      (mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩,
        mem_iUnion₂.mpr ⟨y, hyR, hsl⟩⟩)
    have hex_k : ∃ k ∈ S, C * δ < |ξ₀ k - orbitCubeMap σ r N U V y k| := by
      by_contra! hall; exact hnot_slice ⟨hξ₀_Ω, hall⟩
    obtain ⟨k, hkS, hk_gt⟩ := hex_k
    refine ⟨k, hkS, fun hEq ↦ ?_⟩
    have hxy_le : |orbitCubeMap σ r N U V x k - orbitCubeMap σ r N U V y k| ≤ C * δ :=
      (abs_orbitCubeMap_sub_le σ r N (by linarith) hLip x y k).trans
        (mul_le_mul_of_nonneg_left ((pathDynDist_lt_iff hN1).mpr hydist).le (by linarith))
    rw [hEq] at hxy_le; linarith

end VolumeAvoidanceLemma33

/-! ## Section 5: Cube-Skeleton Retraction and Lemma 3.2 -/

section CubeSkeletonAndLemma32

/-- Cube skeleton $J_m = \{\xi \in [0, 1]^M \mid \#\{k \mid \xi_k \in \{0, 1\}\} \ge m\}$. -/
noncomputable def cubeSkeleton (M m : ℕ) : Set (Fin M → ℝ) := by
  classical
  exact {ξ ∈ Icc (0 : Fin M → ℝ) 1 |
    m ≤ (Finset.univ.filter fun k : Fin M ↦ ξ k = 0 ∨ ξ k = 1).card}

/-- Definitional formula for `cubeSkeleton`. -/
theorem cubeSkeleton_def (M m : ℕ) :
    cubeSkeleton M m = by
      classical
      exact {ξ ∈ Icc (0 : Fin M → ℝ) 1 |
        m ≤ (Finset.univ.filter fun k : Fin M ↦ ξ k = 0 ∨ ξ k = 1).card} := by
  classical rfl

private def skeletonFace {M : ℕ} (S : Finset (Fin M)) (b : S → Bool) : Set (Fin M → ℝ) :=
  {ξ ∈ Icc (0 : Fin M → ℝ) 1 | ∀ k : S, ξ k.1 = if b k then 1 else 0}

private lemma isClosed_skeletonFace {M : ℕ} (S : Finset (Fin M)) (b : S → Bool) :
    IsClosed (skeletonFace S b) := by
  have heq : skeletonFace S b =
      Icc (0 : Fin M → ℝ) 1 ∩ ⋂ k : S, {ξ : Fin M → ℝ | ξ k.1 = if b k then 1 else 0} := by
    ext ξ; simp [skeletonFace]
  rw [heq]
  exact isClosed_Icc.inter (isClosed_iInter fun k : S ↦
    isClosed_eq (continuous_apply (k : Fin M)) continuous_const)

private noncomputable def skeletonFaceHomeomorph {M m : ℕ} (S : Finset (Fin M))
    (hScard : S.card = m) (b : S → Bool) :
    skeletonFace S b ≃ₜ Icc (0 : Fin (M - m) → ℝ) 1 := by
  classical
  have hcomp_card : Fintype.card {k : Fin M // k ∉ S} = M - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  let e : {k : Fin M // k ∉ S} ≃ Fin (M - m) := Fintype.equivFinOfCardEq hcomp_card
  refine
    { toFun := fun ξ ↦ ⟨fun j ↦ ξ.1 (e.symm j).1, ⟨fun j ↦ ξ.2.1.1 _, fun j ↦ ξ.2.1.2 _⟩⟩
      invFun := fun η ↦
        ⟨fun k ↦ if hk : k ∈ S then (if b ⟨k, hk⟩ then 1 else 0) else η.1 (e ⟨k, hk⟩),
          ⟨⟨fun k ↦ by dsimp only; split_ifs with hk hbk <;> [norm_num; norm_num; exact η.2.1 _],
            fun k ↦ by dsimp only; split_ifs with hk hbk <;> [norm_num; norm_num; exact η.2.2 _]⟩,
           fun k ↦ by dsimp only; simp [k.2]⟩⟩
      left_inv := fun ξ ↦ by
        ext k; dsimp only; by_cases hk : k ∈ S
        · simp only [hk, ↓reduceDIte]; exact (ξ.2.2 ⟨k, hk⟩).symm
        · simp only [hk, ↓reduceDIte]
          exact congrArg (fun j : {k : Fin M // k ∉ S} ↦ ξ.1 j.1) (e.symm_apply_apply ⟨k, hk⟩)
      right_inv := fun η ↦ by ext j; dsimp only; simp [(e.symm j).2]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_pi fun j ↦ (continuous_apply (e.symm j).1).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine continuous_pi fun k ↦ ?_
        by_cases hk : k ∈ S
        · simp only [hk, ↓reduceDIte]; exact continuous_const
        · simp only [hk, ↓reduceDIte]
          exact (continuous_apply (e ⟨k, hk⟩)).comp continuous_subtype_val }

private lemma cubeSkeleton_eq_iUnion_skeletonFace (M m : ℕ) :
    cubeSkeleton M m =
      ⋃ p : Σ S : ↥((Finset.univ : Finset (Fin M)).powersetCard m), (↥S.1 → Bool),
        skeletonFace p.1.1 p.2 := by
  classical
  ext ξ; simp only [cubeSkeleton_def, mem_ofPred_eq, mem_iUnion, Sigma.exists, skeletonFace]
  refine ⟨fun ⟨hξ01, hcard⟩ ↦ ?_, fun ⟨S, b, hξ01, hface⟩ ↦ ⟨hξ01, ?_⟩⟩
  · obtain ⟨S₀, hS₀T, hS₀card⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀card⟩⟩,
      fun k ↦ decide (ξ k.1 = 1), hξ01, fun k ↦ ?_⟩
    rcases (Finset.mem_filter.mp (hS₀T k.2)).2 with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hsub : S.1 ⊆ Finset.univ.filter fun k : Fin M ↦ ξ k = 0 ∨ ξ k = 1 := fun k hk ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
      have hfk := hface ⟨k, hk⟩; cases b ⟨k, hk⟩ <;> simp at hfk <;> simp [hfk]
    rw [← (Finset.mem_powersetCard.mp S.2).2]; exact Finset.card_le_card hsub

/-- Covering dimension bound $\dim(J_m) \le M - m$ for the cube skeleton `cubeSkeleton M m`. -/
theorem hasCoveringDimLE_cubeSkeleton (M m : ℕ) :
    HasCoveringDimLE (cubeSkeleton M m) (M - m) := by
  classical
  by_cases hm : m ≤ M
  · let ι := Σ S : ↥((Finset.univ : Finset (Fin M)).powersetCard m), (↥S.1 → Bool)
    let F : ι → Set (cubeSkeleton M m) := fun p ↦
      (Subtype.val : cubeSkeleton M m → (Fin M → ℝ)) ⁻¹' skeletonFace p.1.1 p.2
    have hF_sub : ∀ p : ι, skeletonFace p.1.1 p.2 ⊆ cubeSkeleton M m := fun p ↦ by
      rw [cubeSkeleton_eq_iUnion_skeletonFace M m]
      exact subset_iUnion (fun q : ι ↦ skeletonFace q.1.1 q.2) p
    refine hasCoveringDimLE_of_finite_closed_cover (F := F)
      (fun p ↦ (isClosed_skeletonFace p.1.1 p.2).preimage continuous_subtype_val)
      (by ext ⟨ξ, hξ⟩; simp only [F, mem_iUnion, mem_preimage, mem_univ, iff_true]
          rw [cubeSkeleton_eq_iUnion_skeletonFace M m] at hξ; exact mem_iUnion.mp hξ)
      fun p ↦ ((Set.subtypePreimageHomeomorph (hF_sub p)).trans
        (skeletonFaceHomeomorph p.1.1 (Finset.mem_powersetCard.mp p.1.2).2 p.2)).hasCoveringDimLE
          (M - m) |>.mpr (hasCoveringDimLE_unitCube_pi (M - m))
  · have hemp : IsEmpty (cubeSkeleton M m) := ⟨fun ⟨ξ, _, hcard⟩ ↦ by
      have hcard' : m ≤ (Finset.univ.filter fun k : Fin M ↦ ξ k = 0 ∨ ξ k = 1).card := by
        convert hcard
      have hle : (Finset.univ.filter fun k : Fin M ↦ ξ k = 0 ∨ ξ k = 1).card ≤ M := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin M)) _
      omega⟩
    exact hasCoveringDimLT_of_isEmpty (X := cubeSkeleton M m) (M - m + 1)

/-- Coordinatewise radial scale $\max\left(\frac{\xi_k - \xi_{0, k}}{1 - \xi_{0, k}},
\frac{\xi_{0, k} - \xi_k}{\xi_{0, k}}\right)$ from an interior center $\xi_0 \in (0, 1)^M$. -/
noncomputable def rayScale {M : ℕ} (ξ₀ ξ : Fin M → ℝ) (k : Fin M) : ℝ :=
  max ((ξ k - ξ₀ k) / (1 - ξ₀ k)) ((ξ₀ k - ξ k) / ξ₀ k)

/-- Definitional formula for `rayScale`. -/
theorem rayScale_def {M : ℕ} (ξ₀ ξ : Fin M → ℝ) (k : Fin M) :
    rayScale ξ₀ ξ k = max ((ξ k - ξ₀ k) / (1 - ξ₀ k)) ((ξ₀ k - ξ k) / ξ₀ k) := rfl

private lemma continuous_rayScale {M : ℕ} (ξ₀ : Fin M → ℝ) (k : Fin M) :
    Continuous fun ξ : Fin M → ℝ ↦ rayScale ξ₀ ξ k :=
  (((continuous_apply k).sub continuous_const).div_const _).max
    ((continuous_const.sub (continuous_apply k)).div_const _)

private lemma rayScale_le_one {M : ℕ} {ξ₀ : Fin M → ℝ} (hξ₀ : ∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1)
    {ξ : Fin M → ℝ} (hξ : ξ ∈ Icc (0 : Fin M → ℝ) 1) (k : Fin M) :
    rayScale ξ₀ ξ k ≤ 1 := by
  have hk0 : 0 ≤ ξ k := hξ.1 k; have hk1 : ξ k ≤ 1 := hξ.2 k
  refine max_le ?_ ?_
  · rw [div_le_one (sub_pos.mpr (hξ₀ k).2)]; linarith
  · rw [div_le_one (hξ₀ k).1]; linarith

private lemma rayScale_pos_iff_ne {M : ℕ} {ξ₀ : Fin M → ℝ} (hξ₀ : ∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1)
    (ξ : Fin M → ℝ) (k : Fin M) : 0 < rayScale ξ₀ ξ k ↔ ξ k ≠ ξ₀ k := by
  rw [rayScale_def, lt_max_iff, div_pos_iff_of_pos_right (sub_pos.mpr (hξ₀ k).2),
    div_pos_iff_of_pos_right (hξ₀ k).1, sub_pos, sub_pos, ← ne_iff_gt_or_lt]

/-- `m₀`-th order radial scale $\max_{|S| = m_0} \min_{k \in S} \mathrm{rayScale}(\xi_0, \xi, k)$
(defaulting to `0` when `m₀ = 0` or `M < m₀`). -/
noncomputable def kthRayScale {M : ℕ} (ξ₀ ξ : Fin M → ℝ) (m₀ : ℕ) : ℝ := by
  classical
  exact if h : 1 ≤ m₀ ∧ m₀ ≤ M then
    ((Finset.univ : Finset (Fin M)).powersetCard m₀).sup'
      (Finset.powersetCard_nonempty.mpr (by simpa using h.2)) fun S ↦
        if hS : S.Nonempty then S.inf' hS (rayScale ξ₀ ξ) else 0
  else 0

/-- Definitional formula for `kthRayScale`. -/
theorem kthRayScale_def {M : ℕ} (ξ₀ ξ : Fin M → ℝ) (m₀ : ℕ) :
    kthRayScale ξ₀ ξ m₀ = by
      classical
      exact if h : 1 ≤ m₀ ∧ m₀ ≤ M then
        ((Finset.univ : Finset (Fin M)).powersetCard m₀).sup'
          (Finset.powersetCard_nonempty.mpr (by simpa using h.2)) fun S ↦
            if hS : S.Nonempty then S.inf' hS (rayScale ξ₀ ξ) else 0
      else 0 := by
  classical rfl

private lemma continuous_kthRayScale {M : ℕ} (ξ₀ : Fin M → ℝ) (m₀ : ℕ) :
    Continuous fun ξ : Fin M → ℝ ↦ kthRayScale ξ₀ ξ m₀ := by
  classical
  by_cases h : 1 ≤ m₀ ∧ m₀ ≤ M
  · let P := (Finset.univ : Finset (Fin M)).powersetCard m₀
    have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using h.2)
    have heq : (fun ξ : Fin M → ℝ ↦ kthRayScale ξ₀ ξ m₀) =
        P.sup' hP fun S ξ ↦ if hS : S.Nonempty then S.inf' hS (rayScale ξ₀ ξ) else 0 := by
      ext ξ; simp [kthRayScale_def, h, P, Finset.sup'_apply]
    rw [heq]
    refine Continuous.finset_sup' hP fun S _ ↦ ?_
    by_cases hS : S.Nonempty
    · have hinf_eq :
          (fun ξ : Fin M → ℝ ↦ if h' : S.Nonempty then S.inf' h' (rayScale ξ₀ ξ) else 0) =
            S.inf' hS fun k ξ ↦ rayScale ξ₀ ξ k := by ext ξ; simp [hS, Finset.inf'_apply]
      rw [hinf_eq]; exact Continuous.finset_inf' hS fun k _ ↦ continuous_rayScale ξ₀ k
    · have hzero :
          (fun ξ : Fin M → ℝ ↦ if h' : S.Nonempty then S.inf' h' (rayScale ξ₀ ξ) else 0) =
            fun _ ↦ 0 := by ext ξ; simp [hS]
      rw [hzero]; exact continuous_const
  · have heq : (fun ξ : Fin M → ℝ ↦ kthRayScale ξ₀ ξ m₀) = fun _ ↦ 0 := by
      ext ξ; rw [kthRayScale_def]; simp only [h, ↓reduceDIte]
    rw [heq]; exact continuous_const

private lemma kthRayScale_pos_of_card_ne {M : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1) {m₀ : ℕ} (hm₁ : 1 ≤ m₀) (hmM : m₀ ≤ M)
    {ξ : Fin M → ℝ} (hcard : m₀ ≤ (Finset.univ.filter fun k : Fin M ↦ ξ k ≠ ξ₀ k).card) :
    0 < kthRayScale ξ₀ ξ m₀ := by
  classical
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  have hS_pow : S ∈ (Finset.univ : Finset (Fin M)).powersetCard m₀ :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hinf_pos : 0 < S.inf' hS_ne (rayScale ξ₀ ξ) := by
    rw [Finset.lt_inf'_iff]; intro k hkS
    exact (rayScale_pos_iff_ne hξ₀ ξ k).mpr (Finset.mem_filter.mp (hS_sub hkS)).2
  have hcond : 1 ≤ m₀ ∧ m₀ ≤ M := ⟨hm₁, hmM⟩
  rw [kthRayScale_def]; simp only [hcond, and_self, ↓reduceDIte]
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (f := fun T : Finset (Fin M) ↦
    if hT : T.Nonempty then T.inf' hT (rayScale ξ₀ ξ) else 0) hS_pow)
  simpa [hS_ne] using hinf_pos

private lemma kthRayScale_le_one {M : ℕ} {ξ₀ : Fin M → ℝ} (hξ₀ : ∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1)
    (m₀ : ℕ) {ξ : Fin M → ℝ} (hξ : ξ ∈ Icc (0 : Fin M → ℝ) 1) :
    kthRayScale ξ₀ ξ m₀ ≤ 1 := by
  classical
  by_cases h : 1 ≤ m₀ ∧ m₀ ≤ M
  · rw [kthRayScale_def]; simp only [h, and_self, ↓reduceDIte, Finset.sup'_le_iff]
    intro S _; split_ifs with hS
    · obtain ⟨k, hkS⟩ := hS; exact (Finset.inf'_le _ hkS).trans (rayScale_le_one hξ₀ hξ k)
    · exact zero_le_one
  · rw [kthRayScale_def]; simp only [h, ↓reduceDIte]; exact zero_le_one

/-- Clamped radial projection
$\pi(\xi)_k = \mathrm{clamp}_{[0, 1]}(\xi_{0, k} + (\xi_k - \xi_{0, k}) / t(\xi))$
onto `cubeSkeleton M m₀`. -/
noncomputable def skeletonRetract {M : ℕ} (ξ₀ : Fin M → ℝ) (m₀ : ℕ) (ξ : Fin M → ℝ) :
    Fin M → ℝ :=
  fun k ↦ max 0 (min 1 (ξ₀ k + (ξ k - ξ₀ k) / kthRayScale ξ₀ ξ m₀))

/-- Definitional formula for `skeletonRetract`. -/
theorem skeletonRetract_def {M : ℕ} (ξ₀ : Fin M → ℝ) (m₀ : ℕ) (ξ : Fin M → ℝ) :
    skeletonRetract ξ₀ m₀ ξ =
      fun k ↦ max 0 (min 1 (ξ₀ k + (ξ k - ξ₀ k) / kthRayScale ξ₀ ξ m₀)) := rfl

private lemma continuousOn_skeletonRetract {M : ℕ} (ξ₀ : Fin M → ℝ) (m₀ : ℕ) :
    ContinuousOn (skeletonRetract ξ₀ m₀) {ξ : Fin M → ℝ | 0 < kthRayScale ξ₀ ξ m₀} := by
  refine continuousOn_pi.mpr fun k ↦ ?_
  have hdiv : ContinuousOn (fun ξ : Fin M → ℝ ↦ ξ₀ k + (ξ k - ξ₀ k) / kthRayScale ξ₀ ξ m₀)
      {ξ : Fin M → ℝ | 0 < kthRayScale ξ₀ ξ m₀} :=
    continuousOn_const.add (((continuous_apply k).sub continuous_const).continuousOn.div
      (continuous_kthRayScale ξ₀ m₀).continuousOn fun _ hξ ↦ ne_of_gt hξ)
  exact continuous_const.continuousOn.sup (continuous_const.continuousOn.inf hdiv)

private lemma skeletonRetract_mem_cubeSkeleton {M : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1) {m₀ : ℕ} (hm₁ : 1 ≤ m₀) (hmM : m₀ ≤ M)
    {ξ : Fin M → ℝ} (ht_pos : 0 < kthRayScale ξ₀ ξ m₀) :
    skeletonRetract ξ₀ m₀ ξ ∈ cubeSkeleton M m₀ := by
  classical
  let t := kthRayScale ξ₀ ξ m₀
  have hcond : 1 ≤ m₀ ∧ m₀ ≤ M := ⟨hm₁, hmM⟩
  let Pcard := (Finset.univ : Finset (Fin M)).powersetCard m₀
  have hPcard_ne : Pcard.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hmM)
  let g : Finset (Fin M) → ℝ := fun S ↦ if hS : S.Nonempty then S.inf' hS (rayScale ξ₀ ξ) else 0
  obtain ⟨S₀, hS₀P, hS₀_max⟩ := Finset.exists_max_image Pcard g hPcard_ne
  have ht_eq : t = g S₀ := by
    have hdef : t = Pcard.sup' hPcard_ne g := by
      dsimp [t, Pcard, g]; rw [kthRayScale_def]; simp only [hcond, and_self, ↓reduceDIte]
    rw [hdef]
    exact le_antisymm (Finset.sup'_le _ _ fun S hS ↦ hS₀_max S hS) (Finset.le_sup' g hS₀P)
  have hS₀_card : S₀.card = m₀ := (Finset.mem_powersetCard.mp hS₀P).2
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  have hS₀_sub : S₀ ⊆ Finset.univ.filter fun k : Fin M ↦
      skeletonRetract ξ₀ m₀ ξ k = 0 ∨ skeletonRetract ξ₀ m₀ ξ k = 1 := by
    intro k hkS₀
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    have hge : t ≤ rayScale ξ₀ ξ k := by
      rw [ht_eq]; simp only [g, hS₀_ne, ↓reduceDIte]; exact Finset.inf'_le _ hkS₀
    rw [rayScale_def, le_max_iff] at hge
    rcases hge with hge1 | hge0
    · right
      have hdiv : 1 - ξ₀ k ≤ (ξ k - ξ₀ k) / t := by
        rw [le_div_iff₀ ht_pos]; have := (le_div_iff₀ (sub_pos.mpr (hξ₀ k).2)).mp hge1; linarith
      simp [skeletonRetract_def, t, min_eq_left (by linarith : 1 ≤ ξ₀ k + (ξ k - ξ₀ k) / t)]
    · left
      have hdiv : ξ₀ k ≤ (ξ₀ k - ξ k) / t := by
        rw [le_div_iff₀ ht_pos]; have := (le_div_iff₀ (hξ₀ k).1).mp hge0; linarith
      have hle_zero : ξ₀ k + (ξ k - ξ₀ k) / t ≤ 0 := by
        have hneg : (ξ k - ξ₀ k) / t = -((ξ₀ k - ξ k) / t) := by ring
        linarith
      simp only [skeletonRetract_def, t, min_eq_right (hle_zero.trans zero_le_one),
        max_eq_left hle_zero]
  simp only [cubeSkeleton_def, mem_ofPred_eq]
  refine ⟨⟨fun k ↦ le_max_left _ _, fun k ↦ max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  exact hS₀_card ▸ (Finset.card_le_card hS₀_sub : S₀.card ≤ _)

private lemma skeletonRetract_preserves_bdry {M : ℕ} {ξ₀ : Fin M → ℝ}
    (hξ₀ : ∀ k, ξ₀ k ∈ Ioo (0 : ℝ) 1) (m₀ : ℕ) {ξ : Fin M → ℝ}
    (hξ : ξ ∈ Icc (0 : Fin M → ℝ) 1) (ht_pos : 0 < kthRayScale ξ₀ ξ m₀) (k : Fin M) :
    (ξ k = 0 → skeletonRetract ξ₀ m₀ ξ k = 0) ∧ (ξ k = 1 → skeletonRetract ξ₀ m₀ ξ k = 1) := by
  have ht_le : kthRayScale ξ₀ ξ m₀ ≤ 1 := kthRayScale_le_one hξ₀ m₀ hξ
  have h0 : 0 < ξ₀ k := (hξ₀ k).1; have h1 : 0 < 1 - ξ₀ k := sub_pos.mpr (hξ₀ k).2
  refine ⟨fun hξ0 ↦ ?_, fun hξ1 ↦ ?_⟩
  · have hle : ξ₀ k + (0 - ξ₀ k) / kthRayScale ξ₀ ξ m₀ ≤ 0 := by
      have hdiv : ξ₀ k ≤ ξ₀ k / kthRayScale ξ₀ ξ m₀ := by rw [le_div_iff₀ ht_pos]; nlinarith
      have hneg : (0 - ξ₀ k) / kthRayScale ξ₀ ξ m₀ = -(ξ₀ k / kthRayScale ξ₀ ξ m₀) := by ring
      linarith
    simp only [skeletonRetract_def, hξ0, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  · have hge : 1 ≤ ξ₀ k + (1 - ξ₀ k) / kthRayScale ξ₀ ξ m₀ := by
      have hdiv : 1 - ξ₀ k ≤ (1 - ξ₀ k) / kthRayScale ξ₀ ξ m₀ := by
        rw [le_div_iff₀ ht_pos]; nlinarith
      linarith
    simp [skeletonRetract_def, hξ1, min_eq_left hge]

private lemma coverDeg_le_of_isMapCoverCompatible_mapsTo {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {A : Set X} (hA : IsClosed A) {f : X → Y} (hf : ContinuousOn f A)
    {α : Finset (Set X)} (hcomp : IsMapCoverCompatible A α f) {S : Set Y} {d : ℕ}
    (hdim : HasCoveringDimLE S d) (hmaps : MapsTo f A S) : coverDeg α A ≤ d := by
  classical
  by_cases hA_emp : A = ∅
  · subst hA_emp; rw [coverDeg_def]
    refine Nat.sInf_le ⟨∅,
      ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h), fun _ h ↦ False.elim h⟩,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h), csSup_le (insert_nonempty _ _) ?_⟩
    rintro _ (rfl | ⟨a, _⟩); exacts [Nat.zero_le d, False.elim a.2]
  · obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hA_emp
    let g : X → S := fun x ↦ if hx : x ∈ A then ⟨f x, hmaps hx⟩ else ⟨f x₀, hmaps hx₀⟩
    have hg_eq : ∀ x ∈ A, (g x : Y) = f x := fun x hx ↦ by simp [g, hx]
    have hg_cont : ContinuousOn g A := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp (hf.congr fun x hx ↦ hg_eq x hx)) _
    have hg_comp : IsMapCoverCompatible A α g := by
      obtain ⟨β, hβcov, hβref⟩ := hcomp
      refine ⟨β.image fun V ↦ (Subtype.val : S → Y) ⁻¹' V, ⟨fun W hW ↦ ?_, fun y hy ↦ ?_⟩,
        fun W hW ↦ ?_⟩
      · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
        exact (hβcov.1 V hV).preimage continuous_subtype_val
      · obtain ⟨x, hxA, rfl⟩ := hy
        obtain ⟨V, hV, hfV⟩ := mem_iUnion₂.mp (hβcov.2 (mem_image_of_mem f hxA))
        refine mem_iUnion₂.mpr ⟨(Subtype.val : S → Y) ⁻¹' V, Finset.mem_image_of_mem _ hV, ?_⟩
        change (g x : Y) ∈ V; rwa [hg_eq x hxA]
      · obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hW
        obtain ⟨U, hU, hVU⟩ := hβref V hV
        refine ⟨U, hU, fun x ⟨hxW, hxA⟩ ↦ hVU ⟨?_, hxA⟩⟩
        have hgx : (g x : Y) ∈ V := hxW; rwa [hg_eq x hxA] at hgx
    exact coverDeg_le_of_isMapCoverCompatible hA hg_cont hg_comp hdim

/-- **Lemma 3.2 (`\label{131}`)**: on a compact metric space `X`,
$\mathrm{mdim}(X, \mathfrak{V}, \sigma) \le \mathrm{omdim}(X, \mathfrak{V}, \sigma)$ for every
path $\sigma$. -/
theorem pathMeanDim_le_orbitPathMetricMeanDim {X : Type*} [MetricSpace X] [CompactSpace X]
    (𝔙 : FunctionSystem X) (σ : IFSPath 𝔙) :
    pathMeanDim 𝔙 σ ≤ orbitPathMetricMeanDim 𝔙 σ := by
  classical
  by_cases hEmp : IsEmpty X
  · rw [pathMeanDim_eq_zero_of_hasCoveringDimLE_admissibleDomain 𝔙 σ
      (hasCoveringDimLT_of_isEmpty (X := admissibleDomain 𝔙 σ) 1)]; exact bot_le
  · have hne : Nonempty X := not_isEmpty_iff.mp hEmp
    rcases eq_top_or_lt_top (orbitPathMetricMeanDim 𝔙 σ) with htop | hD_lt
    · rw [htop]; exact le_top
    · let D : ℝ := (orbitPathMetricMeanDim 𝔙 σ).toReal
      have hD_nn : 0 ≤ D := ENNReal.toReal_nonneg
      have hD_eq : ENNReal.ofReal D = orbitPathMetricMeanDim 𝔙 σ := ENNReal.ofReal_toReal hD_lt.ne
      rw [pathMeanDim_def]
      refine iSup₂_le fun α hα ↦ ?_
      obtain ⟨r, U, V, hU, hV, hU_ne, hV_ne, hcov, href⟩ := exists_pairJoin_refinesOn hα
      choose L hL1 hLip using fun i : Fin r ↦
        exists_lipschitzWith_pairWeight (hU i) (hV i) (hU_ne i) (hV_ne i) (hcov i)
      let C : ℝ := 1 + ∑ i : Fin r, L i
      have hC1 : 1 ≤ C := by
        have : 0 ≤ ∑ i : Fin r, L i := Finset.sum_nonneg fun i _ ↦ by linarith [hL1 i]
        linarith
      have hLipC : ∀ (i : Fin r) (x y : X),
          |pairWeight (U i) (V i) x - pairWeight (U i) (V i) y| ≤ C * dist x y := fun i x y ↦ by
        have hi_le : L i ≤ ∑ j : Fin r, L j :=
          Finset.single_le_sum (fun j _ ↦ by linarith [hL1 j]) (Finset.mem_univ i)
        exact (hLip i x y).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
      have hw_cont : ∀ i : Fin r, Continuous (pairWeight (U i) (V i)) := fun i ↦ by
        refine Metric.continuous_iff.mpr fun x δ hδ ↦ ⟨δ / L i, div_pos hδ (by linarith [hL1 i]),
          fun y hy ↦ ?_⟩
        rw [Real.dist_eq]; have hLp : 0 < L i := by linarith [hL1 i]
        calc |pairWeight (U i) (V i) y - pairWeight (U i) (V i) x| ≤ L i * dist y x := hLip i y x
          _ < L i * (δ / L i) := mul_lt_mul_of_pos_left hy hLp
          _ = δ := mul_div_cancel₀ δ hLp.ne'
      have hε_bound : ∀ ε : ℝ, 0 < ε →
          limsup (fun n : ℕ ↦
            ((coverDeg (iteratedCover 𝔙 α 0 (n - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) /
              (n : ℝ≥0∞))) atTop ≤ ENNReal.ofReal (D + ε) := by
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := exists_avoiding_center_orbitCubeMap σ hD_lt r hC1 hLipC hε
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
        have hN1 : 1 ≤ N := le_of_max_le_right hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        obtain ⟨ξ₀, hξ₀, havoid⟩ := hN₀ N (le_of_max_le_left hN) hN1
        let M : ℕ := r * N; let K : ℕ := Nat.floor ((D + ε) * (N : ℝ))
        have hK_le : (K : ℝ) ≤ (D + ε) * (N : ℝ) := Nat.floor_le (by positivity)
        have hdeg_le_K : coverDeg (iteratedCover 𝔙 (pairJoinCover U V) 0 (N - 1) σ)
            (admissibleDomain 𝔙 σ) ≤ K := by
          by_cases hMK : M ≤ K
          · have hcomp := isMapCoverCompatible_comp_orbitCubeMap σ hN1 hU hV hU_ne hV_ne hcov
              (π := id) continuousOn_id fun _ _ _ ↦ ⟨fun h ↦ h, fun h ↦ h⟩
            exact (coverDeg_le_of_isMapCoverCompatible_mapsTo (isClosed_admissibleDomain 𝔙 σ)
              (continuousOn_id.comp (continuousOn_orbitCubeMap σ r N hw_cont) (mapsTo_image _ _))
              hcomp (hasCoveringDimLE_unitCube_pi M)
              (fun x _ ↦ orbitCubeMap_mem_unitCube σ r N U V x)).trans hMK
          · push Not at hMK
            let m₀ : ℕ := M - K
            have hm₁ : 1 ≤ m₀ := by omega
            have hmM : m₀ ≤ M := Nat.sub_le M K
            have hMm₀ : M - m₀ = K := by omega
            have hray_pos : ∀ x ∈ admissibleDomain 𝔙 σ,
                0 < kthRayScale ξ₀ (orbitCubeMap σ r N U V x) m₀ := by
              intro x hx
              let E := Finset.univ.filter fun k : Fin M ↦ orbitCubeMap σ r N U V x k = ξ₀ k
              have hE_lt : (E.card : ℝ) < (D + ε) * (N : ℝ) := by
                by_contra! hE_ge; obtain ⟨k, hkE, hne⟩ := havoid E hE_ge x hx
                exact hne (Finset.mem_filter.mp hkE).2
              have hE_le_K : E.card ≤ K := Nat.le_floor hE_lt.le
              have hunion : E ∪
                  (Finset.univ.filter fun k : Fin M ↦ orbitCubeMap σ r N U V x k ≠ ξ₀ k) =
                  Finset.univ := by
                ext k; simp only [E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  iff_true]; exact eq_or_ne _ _
              have hsum : E.card +
                  (Finset.univ.filter fun k : Fin M ↦ orbitCubeMap σ r N U V x k ≠ ξ₀ k).card =
                  M := by
                rw [← Finset.card_union_of_disjoint
                  (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1), hunion, Finset.card_univ,
                  Fintype.card_fin]
              have hcard_ge : m₀ ≤
                  (Finset.univ.filter fun k : Fin M ↦ orbitCubeMap σ r N U V x k ≠ ξ₀ k).card := by
                change M - K ≤ _; omega
              exact kthRayScale_pos_of_card_ne hξ₀ hm₁ hmM hcard_ge
            have hcomp := isMapCoverCompatible_comp_orbitCubeMap σ hN1 hU hV hU_ne hV_ne hcov
              (π := skeletonRetract ξ₀ m₀)
              ((continuousOn_skeletonRetract ξ₀ m₀).mono
                (by rintro _ ⟨x, hx, rfl⟩; exact hray_pos x hx))
              fun x hx k ↦ skeletonRetract_preserves_bdry hξ₀ m₀
                (orbitCubeMap_mem_unitCube σ r N U V x) (hray_pos x hx) k
            exact coverDeg_le_of_isMapCoverCompatible_mapsTo (isClosed_admissibleDomain 𝔙 σ)
              (((continuousOn_skeletonRetract ξ₀ m₀).mono (by
                rintro _ ⟨x, hx, rfl⟩; exact hray_pos x hx)).comp
                (continuousOn_orbitCubeMap σ r N hw_cont) (mapsTo_image _ _))
              hcomp (hMm₀ ▸ hasCoveringDimLE_cubeSkeleton M m₀)
              (fun x hx ↦ skeletonRetract_mem_cubeSkeleton hξ₀ hm₁ hmM (hray_pos x hx))
        have hdeg_α : coverDeg (iteratedCover 𝔙 α 0 (N - 1) σ) (admissibleDomain 𝔙 σ) ≤ K :=
          (coverDeg_iteratedCover_mono_refinement 𝔙
            (isOpenCoverOn_pairJoinCover hU hV hcov) href 0 (N - 1) σ).trans hdeg_le_K
        calc ((coverDeg (iteratedCover 𝔙 α 0 (N - 1) σ) (admissibleDomain 𝔙 σ) : ℝ≥0∞) /
              (N : ℝ≥0∞))
            ≤ (K : ℝ≥0∞) / (N : ℝ≥0∞) := ENNReal.div_le_div_right (Nat.cast_le.mpr hdeg_α) _
          _ = ENNReal.ofReal ((K : ℝ) / (N : ℝ)) := by
              rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (D + ε) :=
              ENNReal.ofReal_le_ofReal ((div_le_iff₀ hN_pos).mpr hK_le)
      rw [← hD_eq]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hD_nn ε.coe_nonneg]
      exact hε_bound (ε : ℝ) (NNReal.coe_pos.mpr hε)

end CubeSkeletonAndLemma32

/-! ## Section 6: Lemma 3.5, Theorem A, and Non-Vacuous Realization -/

section TheoremA

/-- **Lemma 3.5 (`\label{l3}`)**: on a compact metric space `X`,
$\mathrm{mdim}(X, \mathfrak{V}) \le \mathrm{omdim}(X, \mathfrak{V})$. -/
theorem meanDim_le_orbitMetricMeanDim {X : Type*} [MetricSpace X] [CompactSpace X]
    (𝔙 : FunctionSystem X) : meanDim 𝔙 ≤ orbitMetricMeanDim 𝔙 :=
  iSup_le fun σ ↦ (pathMeanDim_le_orbitPathMetricMeanDim 𝔙 σ).trans
    (orbitPathMetricMeanDim_le_orbitMetricMeanDim 𝔙 σ)

/-- **Theorem A (`\label{T1}`)**: for every generalized iterated function system
$(X, \mathfrak{V})$ on a compact metric space $X$,
$$\mathrm{mdim}(X, \mathfrak{V}) \le \underline{\mathrm{mdim}}_M(X, \mathfrak{V}) \le
\overline{\mathrm{mdim}}_M(X, \mathfrak{V}).$$ -/
theorem meanDim_le_lowerMetricMeanDim_le_upperMetricMeanDim {X : Type*} [MetricSpace X]
    [CompactSpace X] (𝔙 : FunctionSystem X) :
    meanDim 𝔙 ≤ lowerMetricMeanDim 𝔙 ∧ lowerMetricMeanDim 𝔙 ≤ upperMetricMeanDim 𝔙 :=
  ⟨(meanDim_le_orbitMetricMeanDim 𝔙).trans (orbitMetricMeanDim_le_lowerMetricMeanDim 𝔙),
    lowerMetricMeanDim_le_upperMetricMeanDim 𝔙⟩

/-- **Joint non-vacuity realization for Theorem A**: on the compact metrizable product space
$X = ([0, 1]^1)^{\mathbb{Z}}$ equipped with a compatible metric and the two-sided shift $s$, the
singleton iterated function system $\mathfrak{V} = \{s\}$ satisfies
$\mathfrak{V}.\mathrm{IsIteratedFunctionSystem}$, $\mathrm{mdim}(X, \mathfrak{V}) = 1$, and
$1 \le \mathrm{omdim}(X, \mathfrak{V}) \le \underline{\mathrm{mdim}}_M(X, \mathfrak{V}) \le
\overline{\mathrm{mdim}}_M(X, \mathfrak{V})$. -/
theorem exists_nonvacuous_theoremA_witness :
    ∃ (X : Type) (instM : MetricSpace X) (𝔙 : FunctionSystem X),
      @CompactSpace X instM.toUniformSpace.toTopologicalSpace ∧
      𝔙.IsIteratedFunctionSystem ∧
      @meanDim X instM.toUniformSpace.toTopologicalSpace 𝔙 = 1 ∧
      1 ≤ @orbitMetricMeanDim X instM.toPseudoMetricSpace 𝔙 ∧
      1 ≤ @lowerMetricMeanDim X instM.toPseudoMetricSpace 𝔙 ∧
      1 ≤ @upperMetricMeanDim X instM.toPseudoMetricSpace 𝔙 := by
  let X := ℤ → (Fin 1 → unitInterval)
  let instM : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let instC : CompactSpace X := inferInstance
  let s : X ≃ₜ X := Dynamics.twoSidedShift (Fin 1 → unitInterval)
  let 𝔙 : FunctionSystem X := FunctionSystem.singleton s
  have hIFS : 𝔙.IsIteratedFunctionSystem :=
    isIteratedFunctionSystem_ofHomeomorphs (singleton_nonempty s)
  have hmdim1 : @meanDim X instM.toUniformSpace.toTopologicalSpace 𝔙 = 1 := by
    have hpath_eq : ∀ σ : IFSPath 𝔙, σ = singletonPath s := fun σ ↦ funext fun n ↦
      Subtype.ext ((FunctionSystem.mem_singleton_iff.mp (σ n).2).trans
        (FunctionSystem.mem_singleton_iff.mp ((singletonPath s) n).2).symm)
    have hsup : @meanDim X instM.toUniformSpace.toTopologicalSpace 𝔙 =
        @pathMeanDim X instM.toUniformSpace.toTopologicalSpace 𝔙 (singletonPath s) :=
      le_antisymm (iSup_le fun σ ↦ (hpath_eq σ) ▸ le_rfl) (le_iSup _ (singletonPath s))
    rw [hsup, @pathMeanDim_singleton_eq_meanDim X instM instC s,
      Dynamics.meanDim_twoSidedShift_pi_unitInterval 1]
    simp
  have horbit : 1 ≤ @orbitMetricMeanDim X instM.toPseudoMetricSpace 𝔙 :=
    hmdim1 ▸ @meanDim_le_orbitMetricMeanDim X instM instC 𝔙
  have hthA := @meanDim_le_lowerMetricMeanDim_le_upperMetricMeanDim X instM instC 𝔙
  exact ⟨X, instM, 𝔙, instC, hIFS, hmdim1, horbit, hmdim1 ▸ hthA.1,
    (hmdim1 ▸ hthA.1).trans hthA.2⟩

end TheoremA

end Papers.arxiv_2604_11980
