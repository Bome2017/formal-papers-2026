module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kapil Chawla, Sanghyun Lee, and Yeonjong Shin, "A Parallel and Adaptive Mesh-Free Method for
Discontinuous Coefficient Fields in Heterogeneous Porous Media", arXiv:2605.16564 (v1),
https://arxiv.org/abs/2605.16564v1. Original paper copyright (c) 2026 Kapil Chawla, Sanghyun Lee,
and Yeonjong Shin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
(Section 5). Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_16564.CoordinateDescent

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Parallel and Adaptive Mesh-Free (PAM) Surrogate Assembly, Residuals, and Adaptive RBF Loop

Mesh partitions, piecewise-constant permeability fields, parallel subdomain element assignments,
local/global PAM surrogates, interface regularity and smooth Shepard subdomain blending,
quadrature residual indicators, relative $L^2(\Omega)$ error decomposition, and residual-driven
adaptive RBF enrichment from Sections 2, 3.4, 3.5, and 5.1.2 of Kapil Chawla, Sanghyun Lee, and
Yeonjong Shin, *A Parallel and Adaptive Mesh-Free Method for Discontinuous Coefficient Fields in
Heterogeneous Porous Media* (`arXiv:2605.16564v1`).

## Main declarations

* **Mesh, permeability, and subdomains**: `meshSize`, `diam_elem_le_meshSize`, `meshSize_nonneg`,
  `meshSize_le_iff`, `piecewiseConstField`, `piecewiseConstField_apply_of_mem`,
  `inf'_le_piecewiseConstField`, `piecewiseConstField_le_sup'`,
  `piecewiseConstField_pos_of_mem_iUnion`, `subdomainElems`, `disjoint_subdomainElems`,
  `sum_card_subdomainElems`.
* **Local/global surrogates and interfaces**: `localElasticNetSurrogate`,
  `localElasticNetSurrogate_pts_eq_mulVec`, `continuous_localElasticNetSurrogate`,
  `contDiff_localElasticNetSurrogate`, `localLogElasticNetSurrogate`,
  `localLogElasticNetSurrogate_pos`, `contDiff_localLogElasticNetSurrogate_gaussianRBF`,
  `contDiff_localLogElasticNetSurrogate_gaussianShepardWeight`, `globalPiecewiseSurrogate`,
  `globalPiecewiseSurrogate_apply_of_mem`, `continuousAt_globalPiecewiseSurrogate_of_mem_interior`,
  `continuousOn_globalPiecewiseSurrogate_of_isOpen`,
  `not_continuousAt_globalPiecewiseSurrogate_interface_example`, `shepardBlendedSurrogate`,
  `contDiff_shepardBlendedSurrogate`, `inf'_le_shepardBlendedSurrogate`,
  `shepardBlendedSurrogate_le_sup'`.
* **Residuals and relative $L^2(\Omega)$ error**: `quadResidualIndicator`,
  `quadResidualIndicator_nonneg`, `quadResidualIndicator_eq_zero_iff`, `relL2Error`,
  `integral_sq_sub_piecewiseConstField`, `integral_sq_piecewiseConstField`,
  `relL2Error_piecewiseConstField_eq`, `integral_sq_sub_globalPiecewiseSurrogate`.
* **Adaptive RBF enrichment**: `refinedWidth`, `refinedWidth_pos`, `refinedWidth_lt_self`,
  `gaussianRBF_refinedWidth_lt`, `dictBasis`, `dictRecoveredPerm`, `dictResidualVec`,
  `topResidualMark`, `exists_worstElements_isTopMagnitudeSupport`, `maxIndicator_univ_lt_iff`,
  `adaptiveRBFRun`, `adaptiveRBFRun_spec`, `adaptiveRBFRun_step1d_length_gt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16564v1`):
* Section 2 (`\label{sec:2}`, Remark 1, lines
  188–315) and Section 5.1.2 (lines 1817–1827): `meshSize`, `piecewiseConstField`,
  `subdomainElems`, `sum_card_subdomainElems`, `localElasticNetSurrogate`,
  `globalPiecewiseSurrogate`, `continuousAt_globalPiecewiseSurrogate_of_mem_interior`,
  `not_continuousAt_globalPiecewiseSurrogate_interface_example`, `shepardBlendedSurrogate`,
  `contDiff_shepardBlendedSurrogate`, `quadResidualIndicator`,
  `integral_sq_sub_globalPiecewiseSurrogate`.
* Section 3.4 (`\label{algo:adaptive}`, lines 803–1002) and Section 5.1.1
  (`\label{sec:case2_adaptive}`, lines 1691–1726): `refinedWidth`, `gaussianRBF_refinedWidth_lt`,
  `localLogElasticNetSurrogate`, `dictBasis`, `dictRecoveredPerm`, `dictResidualVec`,
  `topResidualMark`, `exists_worstElements_isTopMagnitudeSupport`, `adaptiveRBFRun`,
  `adaptiveRBFRun_spec`, `adaptiveRBFRun_step1d_length_gt`.
* Section 3.5 (`\label{eq:L2error}`, lines 1055–1060): `relL2Error`,
  `integral_sq_sub_piecewiseConstField`, `integral_sq_piecewiseConstField`,
  `relL2Error_piecewiseConstField_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16564

open PaperLib VariationalAnalysis Matrix MeasureTheory Topology Filter

section PrivateHelpers

private lemma sum_indicator_apply_of_mem {α ι : Type*} [Fintype ι] {s : ι → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) s) (f : ι → α → ℝ) {i : ι} {x : α}
    (hx : x ∈ s i) : (∑ j : ι, (s j).indicator (f j) x) = f i x := by
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx (f i)
  · exact fun j _ hji ↦ Set.indicator_of_notMem
      (Set.disjoint_left.mp (hdisj (Set.mem_univ i) (Set.mem_univ j) hji.symm) hx) (f j)
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

private lemma setIntegral_iUnion_fintype_eq_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {Ω : Set α} {s : ι → Set α} (hmeas : ∀ i : ι, MeasurableSet (s i))
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) s) (hΩ : Ω = ⋃ i : ι, s i) {f : α → ℝ}
    (hint : ∀ i : ι, IntegrableOn f (s i) μ) :
    ∫ x in Ω, f x ∂μ = ∑ i : ι, ∫ x in s i, f x ∂μ := by
  rw [show Ω = ⋃ i ∈ (Finset.univ : Finset ι), s i by simp [hΩ]]
  exact integral_biUnion_finset Finset.univ (fun i _ ↦ hmeas i)
    (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij) (fun i _ ↦ hint i)

end PrivateHelpers

/-! ### 1. Mesh Partition, Mesh Diameter, Piecewise-Constant Permeability, and Subdomains -/

section MeshSize
variable {X 𝒯 : Type*} [PseudoMetricSpace X] [Fintype 𝒯]

/-- Global mesh size $h := \max_{T \in \mathcal{T}_h} \mathrm{diam}(T)$ of `elem : 𝒯 → Set X`. -/
noncomputable def meshSize (elem : 𝒯 → Set X) : ℝ :=
  FiniteElement.maxIndicator Finset.univ (fun T ↦ Metric.diam (elem T))
theorem meshSize_def (elem : 𝒯 → Set X) :
    meshSize elem = FiniteElement.maxIndicator Finset.univ (fun T ↦ Metric.diam (elem T)) := by
  rfl
/-- Every element diameter $\mathrm{diam}(T)$ is bounded above by `meshSize elem`. -/
theorem diam_elem_le_meshSize (elem : 𝒯 → Set X) (T : 𝒯) :
    Metric.diam (elem T) ≤ meshSize elem := by
  rw [meshSize_def]
  exact FiniteElement.le_maxIndicator (η := fun T ↦ Metric.diam (elem T)) (Finset.mem_univ T)
/-- Nonnegativity $0 \le h$ of `meshSize elem`. -/
theorem meshSize_nonneg (elem : 𝒯 → Set X) : 0 ≤ meshSize elem :=
  FiniteElement.maxIndicator_nonneg fun _ _ ↦ Metric.diam_nonneg
/-- Upper-bound characterization of `meshSize elem` on any nonempty finite mesh `𝒯`. -/
theorem meshSize_le_iff [Nonempty 𝒯] {elem : 𝒯 → Set X} {c : ℝ} :
    meshSize elem ≤ c ↔ ∀ T : 𝒯, Metric.diam (elem T) ≤ c := by
  rw [meshSize_def, FiniteElement.maxIndicator_le_iff Finset.univ_nonempty]; simp

end MeshSize

section PiecewiseConst
variable {α 𝒯 : Type*} [Fintype 𝒯]

/-- Piecewise-constant scalar field $K(x) = \sum_{T \in \mathcal{T}_h} K_T \mathbf{1}_T(x)$. -/
noncomputable def piecewiseConstField (elem : 𝒯 → Set α) (val : 𝒯 → ℝ) (x : α) : ℝ :=
  ∑ T : 𝒯, (elem T).indicator (fun _ ↦ val T) x
theorem piecewiseConstField_def (elem : 𝒯 → Set α) (val : 𝒯 → ℝ) (x : α) :
    piecewiseConstField elem val x = ∑ T : 𝒯, (elem T).indicator (fun _ ↦ val T) x := by rfl
/-- On pairwise-disjoint elements, `piecewiseConstField elem val x` equals `val T` for $x \in T$. -/
theorem piecewiseConstField_apply_of_mem {elem : 𝒯 → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) (val : 𝒯 → ℝ) {T : 𝒯} {x : α}
    (hx : x ∈ elem T) : piecewiseConstField elem val x = val T :=
  sum_indicator_apply_of_mem hdisj (fun T _ ↦ val T) hx
/-- Lower uniform bound $\min_T K_T \le K(x)$ across $\bigcup_T T$ for disjoint elements. -/
theorem inf'_le_piecewiseConstField [Nonempty 𝒯] {elem : 𝒯 → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) (val : 𝒯 → ℝ) {x : α}
    (hx : x ∈ ⋃ T : 𝒯, elem T) :
    Finset.univ.inf' Finset.univ_nonempty val ≤ piecewiseConstField elem val x := by
  obtain ⟨T, hT⟩ := Set.mem_iUnion.mp hx
  rw [piecewiseConstField_apply_of_mem hdisj val hT]; exact Finset.inf'_le val (Finset.mem_univ T)
/-- Upper uniform bound $K(x) \le \max_T K_T$ across $\bigcup_T T$ for disjoint elements. -/
theorem piecewiseConstField_le_sup' [Nonempty 𝒯] {elem : 𝒯 → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) (val : 𝒯 → ℝ) {x : α}
    (hx : x ∈ ⋃ T : 𝒯, elem T) :
    piecewiseConstField elem val x ≤ Finset.univ.sup' Finset.univ_nonempty val := by
  obtain ⟨T, hT⟩ := Set.mem_iUnion.mp hx
  rw [piecewiseConstField_apply_of_mem hdisj val hT]; exact Finset.le_sup' val (Finset.mem_univ T)
/-- Strict positivity $0 < K(x)$ across $\bigcup_T T$ when all element values satisfy $0 < K_T$. -/
theorem piecewiseConstField_pos_of_mem_iUnion {elem : 𝒯 → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) {val : 𝒯 → ℝ}
    (hpos : ∀ T : 𝒯, 0 < val T) {x : α} (hx : x ∈ ⋃ T : 𝒯, elem T) :
    0 < piecewiseConstField elem val x := by
  obtain ⟨T, hT⟩ := Set.mem_iUnion.mp hx
  rw [piecewiseConstField_apply_of_mem hdisj val hT]; exact hpos T

end PiecewiseConst

section SubdomainElems
variable {𝒯 S : Type*} [Fintype 𝒯] [DecidableEq S]

/-- Subdomain element collection $\mathcal{T}_h(\omega_i) = \{T \in \mathcal{T}_h \mid
\mathrm{subOf}(T) = i\}$ assigning each mesh element to a unique subdomain index $i \in S$. -/
def subdomainElems (subOf : 𝒯 → S) (i : S) : Finset 𝒯 := Finset.univ.filter (fun T ↦ subOf T = i)
theorem subdomainElems_def (subOf : 𝒯 → S) (i : S) :
    subdomainElems subOf i = Finset.univ.filter (fun T ↦ subOf T = i) := by rfl
@[simp, grind =] theorem mem_subdomainElems {subOf : 𝒯 → S} {i : S} {T : 𝒯} :
    T ∈ subdomainElems subOf i ↔ subOf T = i := by simp [subdomainElems_def]
/-- Distinct subdomains have disjoint assigned element sets, preventing element duplication. -/
theorem disjoint_subdomainElems (subOf : 𝒯 → S) {i j : S} (hij : i ≠ j) :
    Disjoint (subdomainElems subOf i) (subdomainElems subOf j) :=
  Finset.disjoint_left.mpr fun _ hTi hTj ↦
    hij ((mem_subdomainElems.mp hTi).symm.trans (mem_subdomainElems.mp hTj))
/-- Exact parallel element-count partition across all subdomains. -/
theorem sum_card_subdomainElems [Fintype S] (subOf : 𝒯 → S) :
    ∑ i : S, (subdomainElems subOf i).card = Fintype.card 𝒯 := by
  classical
  have hpw : ((Finset.univ : Finset S) : Set S).PairwiseDisjoint (subdomainElems subOf) :=
    fun _ _ _ _ hij ↦ disjoint_subdomainElems subOf hij
  have hunion : Finset.univ.biUnion (subdomainElems subOf) = Finset.univ := by ext T; simp
  rw [← Finset.card_biUnion hpw, hunion, Finset.card_univ]

end SubdomainElems

/-! ### 2. Local and Global PAM Surrogates and Subdomain Interface Regularity -/

section LocalSurrogates
variable {α N M : Type*} [Fintype N] [Fintype M]

/-- Closed-form local Elastic Net surrogate
$K^*_{\omega_i}(\mathbf{x}) = \sum_{m \in M} \hat{\beta}_m \varphi_m(\mathbf{x})$. -/
noncomputable def localElasticNetSurrogate (φ : M → α → ℝ) (pts : N → α) (y : N → ℝ)
    (lam1 lam2 : ℝ) : α → ℝ :=
  rbfSurrogate φ (elasticNetMinimizer (featureMatrix φ pts) y lam1 lam2)
theorem localElasticNetSurrogate_def (φ : M → α → ℝ) (pts : N → α) (y : N → ℝ) (lam1 lam2 : ℝ) :
    localElasticNetSurrogate φ pts y lam1 lam2 =
      rbfSurrogate φ (elasticNetMinimizer (featureMatrix φ pts) y lam1 lam2) := by rfl
/-- Discrete sampling identity evaluating `localElasticNetSurrogate` at sampling sites `pts`. -/
theorem localElasticNetSurrogate_pts_eq_mulVec (φ : M → α → ℝ) (pts : N → α) (y : N → ℝ)
    (lam1 lam2 : ℝ) :
    (fun j ↦ localElasticNetSurrogate φ pts y lam1 lam2 (pts j)) =
      featureMatrix φ pts *ᵥ elasticNetMinimizer (featureMatrix φ pts) y lam1 lam2 :=
  rbfSurrogate_pts_eq_mulVec φ _ pts
/-- Continuity of `localElasticNetSurrogate` whenever every basis function `φ m` is continuous. -/
theorem continuous_localElasticNetSurrogate [TopologicalSpace α] {φ : M → α → ℝ}
    (hφ : ∀ m : M, Continuous (φ m)) (pts : N → α) (y : N → ℝ) (lam1 lam2 : ℝ) :
    Continuous (localElasticNetSurrogate φ pts y lam1 lam2) :=
  continuous_rbfSurrogate hφ _
/-- Positivity-preserving local log-Elastic-Net surrogate fitted to `logDataVec K`. -/
noncomputable def localLogElasticNetSurrogate (φ : M → α → ℝ) (pts : N → α) (K : N → ℝ)
    (lam1 lam2 : ℝ) : α → ℝ :=
  expSurrogate (localElasticNetSurrogate φ pts (logDataVec K) lam1 lam2)
theorem localLogElasticNetSurrogate_def (φ : M → α → ℝ) (pts : N → α) (K : N → ℝ)
    (lam1 lam2 : ℝ) :
    localLogElasticNetSurrogate φ pts K lam1 lam2 =
      expSurrogate (localElasticNetSurrogate φ pts (logDataVec K) lam1 lam2) := by rfl
/-- Strict pointwise positivity of `localLogElasticNetSurrogate`. -/
theorem localLogElasticNetSurrogate_pos (φ : M → α → ℝ) (pts : N → α) (K : N → ℝ)
    (lam1 lam2 : ℝ) (x : α) : 0 < localLogElasticNetSurrogate φ pts K lam1 lam2 x :=
  expSurrogate_pos _ x

end LocalSurrogates

section SmoothLocalSurrogates
variable {E N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype N] [Fintype M]

/-- $C^n$ smoothness of `localElasticNetSurrogate` whenever each basis `φ m` is $C^n$. -/
theorem contDiff_localElasticNetSurrogate {n : WithTop ℕ∞} {φ : M → E → ℝ}
    (hφ : ∀ m : M, ContDiff ℝ n (φ m)) (pts : N → E) (y : N → ℝ) (lam1 lam2 : ℝ) :
    ContDiff ℝ n (localElasticNetSurrogate φ pts y lam1 lam2) :=
  contDiff_rbfSurrogate hφ _
/-- $C^n$ smoothness of `localLogElasticNetSurrogate` when each basis function `φ m` is $C^n$. -/
theorem contDiff_localLogElasticNetSurrogate {n : WithTop ℕ∞} {φ : M → E → ℝ}
    (hφ : ∀ m : M, ContDiff ℝ n (φ m)) (pts : N → E) (K : N → ℝ) (lam1 lam2 : ℝ) :
    ContDiff ℝ n (localLogElasticNetSurrogate φ pts K lam1 lam2) :=
  contDiff_expSurrogate (contDiff_localElasticNetSurrogate hφ pts (logDataVec K) lam1 lam2)

end SmoothLocalSurrogates

section EuclideanLocalSurrogates
variable {d : ℕ} {N M : Type*} [Fintype N] [Fintype M]

/-- Global $C^\infty$ smoothness of `localLogElasticNetSurrogate` for Gaussian RBF bases. -/
theorem contDiff_localLogElasticNetSurrogate_gaussianRBF
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ)
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ) :
    ContDiff ℝ ⊤ (localLogElasticNetSurrogate (fun m ↦ gaussianRBF (c m) (σ m))
      pts K lam1 lam2) :=
  contDiff_localLogElasticNetSurrogate (fun m ↦ contDiff_gaussianRBF (c m) (σ m)) pts K lam1 lam2
/-- Global $C^\infty$ smoothness of `localLogElasticNetSurrogate` for Gaussian Shepard weights. -/
theorem contDiff_localLogElasticNetSurrogate_gaussianShepardWeight
    (c : M → EuclideanSpace ℝ (Fin d)) (σ : M → ℝ)
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ) :
    ContDiff ℝ ⊤ (localLogElasticNetSurrogate (gaussianShepardWeight c σ) pts K lam1 lam2) :=
  contDiff_localLogElasticNetSurrogate (fun m ↦ contDiff_gaussianShepardWeight c σ m)
    pts K lam1 lam2

end EuclideanLocalSurrogates

section GlobalSurrogates
variable {α S : Type*} [Fintype S]

/-- Global piecewise PAM surrogate assembled across subdomains `ω : S → Set α`. -/
noncomputable def globalPiecewiseSurrogate (ω : S → Set α) (KStarLoc : S → α → ℝ) (x : α) : ℝ :=
  ∑ i : S, (ω i).indicator (KStarLoc i) x
theorem globalPiecewiseSurrogate_def (ω : S → Set α) (KStarLoc : S → α → ℝ) (x : α) :
    globalPiecewiseSurrogate ω KStarLoc x = ∑ i : S, (ω i).indicator (KStarLoc i) x := by rfl
/-- On disjoint subdomains, `globalPiecewiseSurrogate` agrees with `KStarLoc i` on $\omega_i$. -/
theorem globalPiecewiseSurrogate_apply_of_mem {ω : S → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set S) ω) (KStarLoc : S → α → ℝ)
    {i : S} {x : α} (hx : x ∈ ω i) : globalPiecewiseSurrogate ω KStarLoc x = KStarLoc i x :=
  sum_indicator_apply_of_mem hdisj KStarLoc hx
/-- Interior continuity of `globalPiecewiseSurrogate` at any $x \in \mathrm{int}(\omega_i)$. -/
theorem continuousAt_globalPiecewiseSurrogate_of_mem_interior [TopologicalSpace α] {ω : S → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set S) ω) {KStarLoc : S → α → ℝ} {i : S} {x : α}
    (hx : x ∈ interior (ω i)) (hcont : ContinuousAt (KStarLoc i) x) :
    ContinuousAt (globalPiecewiseSurrogate ω KStarLoc) x := by
  refine hcont.congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact globalPiecewiseSurrogate_apply_of_mem hdisj KStarLoc hy
/-- Continuity of `globalPiecewiseSurrogate` on any open subdomain $\omega_i$. -/
theorem continuousOn_globalPiecewiseSurrogate_of_isOpen [TopologicalSpace α] {ω : S → Set α}
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set S) ω) {KStarLoc : S → α → ℝ} {i : S}
    (hopen : IsOpen (ω i)) (hcont : ContinuousOn (KStarLoc i) (ω i)) :
    ContinuousOn (globalPiecewiseSurrogate ω KStarLoc) (ω i) := fun x hx ↦
  (continuousAt_globalPiecewiseSurrogate_of_mem_interior hdisj
    (by rwa [hopen.interior_eq]) (hcont.continuousAt (hopen.mem_nhds hx))).continuousWithinAt

end GlobalSurrogates

/-- Concrete two-subdomain interface discontinuity counterexample on $\mathbb{R}$: for
$\omega_0 = (-\infty, 0)$, $\omega_1 = [0, \infty)$ on `Fin 2` and smooth Gaussian RBF local
surrogates taking distinct values $1 \ne 2$ at $0$, `globalPiecewiseSurrogate ω KStarLoc` is
discontinuous at the interface $0$. -/
theorem not_continuousAt_globalPiecewiseSurrogate_interface_example :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let ω : Fin 2 → Set ℝ := ![Set.Iio 0, Set.Ici 0]
    let KStarLoc : Fin 2 → ℝ → ℝ :=
      ![fun t ↦ rbfSurrogate (fun _ : Fin 1 ↦ gaussianRBF 0 1) ![1] (t • e₀),
        fun t ↦ rbfSurrogate (fun _ : Fin 1 ↦ gaussianRBF 0 1) ![2] (t • e₀)]
    Set.PairwiseDisjoint Set.univ ω ∧ (⋃ i : Fin 2, ω i) = Set.univ ∧
      (∀ i : Fin 2, Continuous (KStarLoc i)) ∧
      ¬ ContinuousAt (globalPiecewiseSurrogate ω KStarLoc) 0 := by
  intro e₀ ω KStarLoc
  have hdisj : Set.PairwiseDisjoint Set.univ ω := fun i _ j _ hij ↦ by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact Set.disjoint_left.mpr fun _ hx0 hx1 ↦ not_le_of_gt hx0 hx1
    · exact Set.disjoint_left.mpr fun _ hx1 hx0 ↦ not_le_of_gt hx0 hx1
    · exact (hij rfl).elim
  have hunion : (⋃ i : Fin 2, ω i) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact (lt_or_ge x 0).elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)
  have hcont : ∀ i : Fin 2, Continuous (KStarLoc i) := fun i ↦ by
    fin_cases i <;> exact (continuous_rbfSurrogate (fun _ ↦ continuous_gaussianRBF 0 1) _).comp
      (continuous_id.smul continuous_const)
  refine ⟨hdisj, hunion, hcont, fun hcont0 ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hg_u : (fun n ↦ globalPiecewiseSurrogate ω KStarLoc (u n)) = fun n ↦ KStarLoc 0 (u n) :=
    funext fun n ↦ globalPiecewiseSurrogate_apply_of_mem hdisj KStarLoc
      (show -(1 / ((n : ℝ) + 1)) < 0 from neg_neg_of_pos (by positivity))
  have ht1 : Tendsto (fun n ↦ globalPiecewiseSurrogate ω KStarLoc (u n)) atTop
      (𝓝 (KStarLoc 0 0)) := by rw [hg_u]; exact (hcont 0).continuousAt.tendsto.comp hu
  have heq : KStarLoc 0 0 = globalPiecewiseSurrogate ω KStarLoc 0 :=
    tendsto_nhds_unique ht1 (hcont0.tendsto.comp hu)
  rw [globalPiecewiseSurrogate_apply_of_mem hdisj KStarLoc (show (0 : ℝ) ∈ ω 1 from le_rfl)] at heq
  have h0 : KStarLoc 0 0 = 1 := by simp [KStarLoc, rbfSurrogate_def]
  have h1 : KStarLoc 1 0 = 2 := by simp [KStarLoc, rbfSurrogate_def]
  linarith

section ShepardBlend
variable {d : ℕ} {S : Type*} [Fintype S]

/-- Smooth Shepard-blended global surrogate gluing local subdomain surrogates across interfaces. -/
noncomputable def shepardBlendedSurrogate (cSub : S → EuclideanSpace ℝ (Fin d)) (σSub : S → ℝ)
    (KStarLoc : S → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : S, gaussianShepardWeight cSub σSub i x * KStarLoc i x
theorem shepardBlendedSurrogate_def (cSub : S → EuclideanSpace ℝ (Fin d)) (σSub : S → ℝ)
    (KStarLoc : S → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    shepardBlendedSurrogate cSub σSub KStarLoc x =
      ∑ i : S, gaussianShepardWeight cSub σSub i x * KStarLoc i x := by rfl
private lemma shepardBlendedSurrogate_eq_rbfSurrogate (cSub : S → EuclideanSpace ℝ (Fin d))
    (σSub : S → ℝ) (KStarLoc : S → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shepardBlendedSurrogate cSub σSub KStarLoc x =
      rbfSurrogate (gaussianShepardWeight cSub σSub) (fun i ↦ KStarLoc i x) x := by
  rw [shepardBlendedSurrogate_def, rbfSurrogate_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
/-- Global $C^\infty$ smoothness of `shepardBlendedSurrogate` for $C^\infty$ local surrogates. -/
theorem contDiff_shepardBlendedSurrogate (cSub : S → EuclideanSpace ℝ (Fin d)) (σSub : S → ℝ)
    {KStarLoc : S → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ i : S, ContDiff ℝ ⊤ (KStarLoc i)) :
    ContDiff ℝ ⊤ (shepardBlendedSurrogate cSub σSub KStarLoc) :=
  ContDiff.sum fun i _ ↦ (contDiff_gaussianShepardWeight cSub σSub i).mul (hK i)
/-- Pointwise lower convex-hull bound for smooth Shepard subdomain gluing. -/
theorem inf'_le_shepardBlendedSurrogate [Nonempty S] (cSub : S → EuclideanSpace ℝ (Fin d))
    (σSub : S → ℝ) (KStarLoc : S → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ KStarLoc i x) ≤
      shepardBlendedSurrogate cSub σSub KStarLoc x := by
  rw [shepardBlendedSurrogate_eq_rbfSurrogate]
  exact inf'_le_rbfSurrogate_gaussianShepardWeight cSub σSub (fun i ↦ KStarLoc i x) x
/-- Pointwise upper convex-hull bound for smooth Shepard subdomain gluing. -/
theorem shepardBlendedSurrogate_le_sup' [Nonempty S] (cSub : S → EuclideanSpace ℝ (Fin d))
    (σSub : S → ℝ) (KStarLoc : S → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    shepardBlendedSurrogate cSub σSub KStarLoc x ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ KStarLoc i x) := by
  rw [shepardBlendedSurrogate_eq_rbfSurrogate]
  exact rbfSurrogate_gaussianShepardWeight_le_sup' cSub σSub (fun i ↦ KStarLoc i x) x

end ShepardBlend

/-! ### 3. Quadrature Residual Indicators and Relative $L^2(\Omega)$ Error Decomposition -/

section QuadResidual
variable {α Q : Type*} [Fintype Q]

/-- Elementwise quadrature residual indicator
$R_T = \sum_{\ell \in Q} w_T^\ell (K^*(\mathbf{x}_T^\ell) - K_T)^2$. -/
def quadResidualIndicator (quadPt : Q → α) (quadWt : Q → ℝ) (KStar : α → ℝ) (K_T : ℝ) : ℝ :=
  ∑ ℓ : Q, quadWt ℓ * (KStar (quadPt ℓ) - K_T) ^ 2
theorem quadResidualIndicator_def (quadPt : Q → α) (quadWt : Q → ℝ) (KStar : α → ℝ) (K_T : ℝ) :
    quadResidualIndicator quadPt quadWt KStar K_T =
      ∑ ℓ : Q, quadWt ℓ * (KStar (quadPt ℓ) - K_T) ^ 2 := by rfl
/-- Nonnegativity $0 \le R_T$ of `quadResidualIndicator` for nonnegative quadrature weights. -/
theorem quadResidualIndicator_nonneg (quadPt : Q → α) {quadWt : Q → ℝ}
    (hw : ∀ ℓ : Q, 0 ≤ quadWt ℓ) (KStar : α → ℝ) (K_T : ℝ) :
    0 ≤ quadResidualIndicator quadPt quadWt KStar K_T :=
  Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hw ℓ) (sq_nonneg _)
/-- For positive quadrature weights $w_T^\ell > 0$, `quadResidualIndicator` vanishes iff the
surrogate matches $K_T$ at every quadrature point $\mathbf{x}_T^\ell$. -/
theorem quadResidualIndicator_eq_zero_iff {quadPt : Q → α} {quadWt : Q → ℝ}
    (hw : ∀ ℓ : Q, 0 < quadWt ℓ) {KStar : α → ℝ} {K_T : ℝ} :
    quadResidualIndicator quadPt quadWt KStar K_T = 0 ↔ ∀ ℓ : Q, KStar (quadPt ℓ) = K_T := by
  rw [quadResidualIndicator_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun ℓ _ ↦ mul_nonneg (hw ℓ).le (sq_nonneg _))]
  refine ⟨fun h ℓ ↦ ?_, fun h ℓ _ ↦ by rw [h ℓ, sub_self, sq, mul_zero, mul_zero]⟩
  rcases mul_eq_zero.mp (h ℓ (Finset.mem_univ ℓ)) with hw0 | hsq0
  · exact ((hw ℓ).ne' hw0).elim
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end QuadResidual

section RelL2Error
variable {α : Type*} [MeasurableSpace α]

/-- Relative $L^2(\Omega)$ reconstruction error
$\bigl(\int_\Omega (K - K^*)^2\,d\mu\bigr)^{1/2} / \bigl(\int_\Omega K^2\,d\mu\bigr)^{1/2}$. -/
noncomputable def relL2Error (μ : Measure α) (Ω : Set α) (K KStar : α → ℝ) : ℝ :=
  Real.sqrt (∫ x in Ω, (K x - KStar x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (K x) ^ 2 ∂μ)
theorem relL2Error_def (μ : Measure α) (Ω : Set α) (K KStar : α → ℝ) :
    relL2Error μ Ω K KStar =
      Real.sqrt (∫ x in Ω, (K x - KStar x) ^ 2 ∂μ) / Real.sqrt (∫ x in Ω, (K x) ^ 2 ∂μ) := by rfl
/-- Nonnegativity of `relL2Error μ Ω K KStar`. -/
theorem relL2Error_nonneg (μ : Measure α) (Ω : Set α) (K KStar : α → ℝ) :
    0 ≤ relL2Error μ Ω K KStar :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
/-- Elementwise mesh decomposition of $\int_\Omega (K - K^*)^2\,d\mu$ for piecewise-constant $K$. -/
theorem integral_sq_sub_piecewiseConstField {𝒯 : Type*} [Fintype 𝒯] {μ : Measure α} {Ω : Set α}
    {elem : 𝒯 → Set α} (hmeas : ∀ T : 𝒯, MeasurableSet (elem T))
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) (hΩ : Ω = ⋃ T : 𝒯, elem T)
    (val : 𝒯 → ℝ) (KStar : α → ℝ) (hint : ∀ T : 𝒯,
      IntegrableOn (fun x ↦ (piecewiseConstField elem val x - KStar x) ^ 2) (elem T) μ) :
    ∫ x in Ω, (piecewiseConstField elem val x - KStar x) ^ 2 ∂μ =
      ∑ T : 𝒯, ∫ x in elem T, (val T - KStar x) ^ 2 ∂μ := by
  rw [setIntegral_iUnion_fintype_eq_sum hmeas hdisj hΩ hint]
  exact Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun (hmeas T) fun x hx ↦ by
    simp only [piecewiseConstField_apply_of_mem hdisj val hx]
/-- Elementwise mesh decomposition of $\int_\Omega K^2\,d\mu$ for piecewise-constant $K$. -/
theorem integral_sq_piecewiseConstField {𝒯 : Type*} [Fintype 𝒯] {μ : Measure α} {Ω : Set α}
    {elem : 𝒯 → Set α} (hmeas : ∀ T : 𝒯, MeasurableSet (elem T))
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) (hΩ : Ω = ⋃ T : 𝒯, elem T)
    (val : 𝒯 → ℝ)
    (hint : ∀ T : 𝒯, IntegrableOn (fun x ↦ (piecewiseConstField elem val x) ^ 2) (elem T) μ) :
    ∫ x in Ω, (piecewiseConstField elem val x) ^ 2 ∂μ =
      ∑ T : 𝒯, ∫ _ in elem T, (val T) ^ 2 ∂μ := by
  rw [setIntegral_iUnion_fintype_eq_sum hmeas hdisj hΩ hint]
  exact Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun (hmeas T) fun x hx ↦ by
    simp only [piecewiseConstField_apply_of_mem hdisj val hx]
/-- Elementwise quotient formula for `relL2Error` of a piecewise-constant permeability field. -/
theorem relL2Error_piecewiseConstField_eq {𝒯 : Type*} [Fintype 𝒯] {μ : Measure α} {Ω : Set α}
    {elem : 𝒯 → Set α} (hmeas : ∀ T : 𝒯, MeasurableSet (elem T))
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set 𝒯) elem) (hΩ : Ω = ⋃ T : 𝒯, elem T)
    (val : 𝒯 → ℝ) (KStar : α → ℝ)
    (hint_err : ∀ T : 𝒯,
      IntegrableOn (fun x ↦ (piecewiseConstField elem val x - KStar x) ^ 2) (elem T) μ)
    (hint_norm : ∀ T : 𝒯,
      IntegrableOn (fun x ↦ (piecewiseConstField elem val x) ^ 2) (elem T) μ) :
    relL2Error μ Ω (piecewiseConstField elem val) KStar =
      Real.sqrt (∑ T : 𝒯, ∫ x in elem T, (val T - KStar x) ^ 2 ∂μ) /
        Real.sqrt (∑ T : 𝒯, ∫ _ in elem T, (val T) ^ 2 ∂μ) := by
  rw [relL2Error_def, integral_sq_sub_piecewiseConstField hmeas hdisj hΩ val KStar hint_err,
    integral_sq_piecewiseConstField hmeas hdisj hΩ val hint_norm]
/-- Parallel subdomain $L^2$ error additivity across pairwise-disjoint measurable subdomains. -/
theorem integral_sq_sub_globalPiecewiseSurrogate {S : Type*} [Fintype S] {μ : Measure α}
    {Ω : Set α} {ω : S → Set α} (hmeas : ∀ i : S, MeasurableSet (ω i))
    (hdisj : Set.PairwiseDisjoint (Set.univ : Set S) ω) (hΩ : Ω = ⋃ i : S, ω i)
    (K : α → ℝ) (KStarLoc : S → α → ℝ) (hint : ∀ i : S,
      IntegrableOn (fun x ↦ (K x - globalPiecewiseSurrogate ω KStarLoc x) ^ 2) (ω i) μ) :
    ∫ x in Ω, (K x - globalPiecewiseSurrogate ω KStarLoc x) ^ 2 ∂μ =
      ∑ i : S, ∫ x in ω i, (K x - KStarLoc i x) ^ 2 ∂μ := by
  rw [setIntegral_iUnion_fintype_eq_sum hmeas hdisj hΩ hint]
  exact Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hmeas i) fun x hx ↦ by
    simp only [globalPiecewiseSurrogate_apply_of_mem hdisj KStarLoc hx]

end RelL2Error

/-! ### 4. Adaptive RBF Width Refinement and Algorithm 1 Execution -/

section AdaptiveRBF
variable {d : ℕ} {N Q : Type*} [Fintype N] [Fintype Q]

/-- Refined RBF kernel width $\sigma' = \eta \sigma$ scaled by contraction factor $\eta$. -/
def refinedWidth (η σ : ℝ) : ℝ := η * σ
theorem refinedWidth_def (η σ : ℝ) : refinedWidth η σ = η * σ := by rfl
/-- Strict positivity $0 < \eta \sigma$ of `refinedWidth η σ` for $\eta > 0$ and $\sigma > 0$. -/
theorem refinedWidth_pos {η σ : ℝ} (hη : 0 < η) (hσ : 0 < σ) : 0 < refinedWidth η σ :=
  mul_pos hη hσ
/-- Strict width reduction $\eta \sigma < \sigma$ whenever $\eta < 1$ and $\sigma > 0$. -/
theorem refinedWidth_lt_self {η σ : ℝ} (hη : η < 1) (hσ : 0 < σ) : refinedWidth η σ < σ := by
  rw [refinedWidth_def]; nlinarith
/-- Sharper off-center spatial localization under adaptive width scaling $\eta \in (0, 1)$. -/
theorem gaussianRBF_refinedWidth_lt {c x : EuclideanSpace ℝ (Fin d)} {η σ : ℝ}
    (hη : η ∈ Set.Ioo 0 1) (hσ : 0 < σ) (hxc : x ≠ c) :
    gaussianRBF c (refinedWidth η σ) x < gaussianRBF c σ x :=
  gaussianRBF_strictMono_width (refinedWidth_pos hη.1 hσ) (refinedWidth_lt_self hη.2 hσ) hxc
/-- Gaussian RBF basis evaluation for an ordered center-width dictionary `D`. -/
noncomputable def dictBasis (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (m : Fin D.length) : EuclideanSpace ℝ (Fin d) → ℝ := gaussianRBF (D.get m).1 (D.get m).2
theorem dictBasis_def (D : List (EuclideanSpace ℝ (Fin d) × ℝ)) (m : Fin D.length) :
    dictBasis D m = gaussianRBF (D.get m).1 (D.get m).2 := by rfl
/-- Local recovered permeability field from log-space Elastic Net regression on dictionary `D`. -/
noncomputable def dictRecoveredPerm (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ := localLogElasticNetSurrogate (dictBasis D) pts K lam1 lam2
theorem dictRecoveredPerm_def (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ) :
    dictRecoveredPerm D pts K lam1 lam2 =
      localLogElasticNetSurrogate (dictBasis D) pts K lam1 lam2 := by rfl
/-- Strict positivity $0 < K^*_{\omega_i}(\mathbf{x})$ everywhere for `dictRecoveredPerm`. -/
theorem dictRecoveredPerm_pos (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < dictRecoveredPerm D pts K lam1 lam2 x :=
  localLogElasticNetSurrogate_pos (dictBasis D) pts K lam1 lam2 x
/-- Global $C^\infty$ smoothness of `dictRecoveredPerm` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_dictRecoveredPerm (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ) :
    ContDiff ℝ ⊤ (dictRecoveredPerm D pts K lam1 lam2) :=
  contDiff_localLogElasticNetSurrogate (fun m ↦ contDiff_gaussianRBF (D.get m).1 (D.get m).2)
    pts K lam1 lam2
/-- Top-$K_{\mathrm{top}}$ residual marking selector via `Matrix.IsTopMagnitudeSupport`. -/
noncomputable def topResidualMark (KTop : ℕ) (R : N → ℝ) : Finset N :=
  (Matrix.exists_isTopMagnitudeSupport KTop R).choose
theorem isTopMagnitudeSupport_topResidualMark (KTop : ℕ) (R : N → ℝ) :
    Matrix.IsTopMagnitudeSupport KTop R (topResidualMark KTop R) :=
  (Matrix.exists_isTopMagnitudeSupport KTop R).choose_spec
/-- Existence and order characterization of top-$K_{\mathrm{top}}$ worst-element marking for
nonnegative elementwise residual vectors `R : N → ℝ`. -/
theorem exists_worstElements_isTopMagnitudeSupport (KTop : ℕ) {R : N → ℝ} (hR : ∀ j : N, 0 ≤ R j) :
    ∃ EWorst : Finset N, Matrix.IsTopMagnitudeSupport KTop R EWorst ∧
      EWorst.card = min KTop (Fintype.card N) ∧ ∀ j ∈ EWorst, ∀ j' ∉ EWorst, R j' ≤ R j := by
  refine ⟨topResidualMark KTop R, isTopMagnitudeSupport_topResidualMark KTop R,
    (isTopMagnitudeSupport_topResidualMark KTop R).1, fun j hj j' hj' ↦ ?_⟩
  have habs := (isTopMagnitudeSupport_topResidualMark KTop R).2 j hj j' hj'
  rwa [abs_of_nonneg (hR j'), abs_of_nonneg (hR j)] at habs
/-- Equivalence on a nonempty finite mesh between `FiniteElement.maxIndicator Finset.univ R < εTol`
and uniform elementwise residual control `∀ j, R j < εTol`. -/
theorem maxIndicator_univ_lt_iff [Nonempty N] {R : N → ℝ} {εTol : ℝ} :
    FiniteElement.maxIndicator Finset.univ R < εTol ↔ ∀ j : N, R j < εTol := by
  refine ⟨fun hlt j ↦ lt_of_le_of_lt (FiniteElement.le_maxIndicator (Finset.mem_univ j)) hlt,
    fun hall ↦ ?_⟩
  obtain ⟨j₀, _, hj₀⟩ := FiniteElement.exists_mem_eq_maxIndicator Finset.univ_nonempty (η := R)
  exact hj₀ ▸ hall j₀
/-- Vector of elementwise quadrature residual indicators $R_j$ for `dictRecoveredPerm`. -/
noncomputable def dictResidualVec (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ)
    (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) (quadWt : N → Q → ℝ) (j : N) : ℝ :=
  quadResidualIndicator (quadPt j) (quadWt j) (dictRecoveredPerm D pts K lam1 lam2) (K j)
theorem dictResidualVec_def (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ)
    (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) (quadWt : N → Q → ℝ) (j : N) :
    dictResidualVec D pts K lam1 lam2 quadPt quadWt j =
      quadResidualIndicator (quadPt j) (quadWt j) (dictRecoveredPerm D pts K lam1 lam2) (K j) := by
  rfl
/-- Nonnegativity of `dictResidualVec` under nonnegative quadrature weights. -/
theorem dictResidualVec_nonneg (D : List (EuclideanSpace ℝ (Fin d) × ℝ))
    (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ)
    (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) {quadWt : N → Q → ℝ}
    (hw : ∀ j ℓ, 0 ≤ quadWt j ℓ) (j : N) :
    0 ≤ dictResidualVec D pts K lam1 lam2 quadPt quadWt j :=
  quadResidualIndicator_nonneg (quadPt j) (hw j) _ (K j)

private noncomputable def adaptiveRBFLoop (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ)
    (lam1 lam2 : ℝ) (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) (quadWt : N → Q → ℝ)
    (maxLen : ℕ) (εTol : ℝ) (mark : (N → ℝ) → Finset N)
    (enrich : Finset N → List (EuclideanSpace ℝ (Fin d) × ℝ))
    (D : List (EuclideanSpace ℝ (Fin d) × ℝ)) : List (EuclideanSpace ℝ (Fin d) × ℝ) :=
  let R := dictResidualVec D pts K lam1 lam2 quadPt quadWt
  if _ : FiniteElement.maxIndicator Finset.univ R < εTol ∨ maxLen ≤ D.length then D
  else if _ : (mark R).card = 0 then D
  else match enrich (mark R) with
    | [] => D
    | b :: bs =>
      adaptiveRBFLoop pts K lam1 lam2 quadPt quadWt maxLen εTol mark enrich (D ++ (b :: bs))
termination_by maxLen - D.length
decreasing_by simp only [List.length_append, List.length_cons]; omega

private lemma adaptiveRBFLoop_invariants (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ)
    (lam1 lam2 : ℝ) (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) (quadWt : N → Q → ℝ)
    (maxLen : ℕ) (εTol : ℝ) (mark : (N → ℝ) → Finset N)
    (enrich : Finset N → List (EuclideanSpace ℝ (Fin d) × ℝ)) :
    ∀ k : ℕ, ∀ D : List (EuclideanSpace ℝ (Fin d) × ℝ), maxLen - D.length ≤ k →
      let DOut := adaptiveRBFLoop pts K lam1 lam2 quadPt quadWt maxLen εTol mark enrich D
      let ROut := dictResidualVec DOut pts K lam1 lam2 quadPt quadWt
      D <+: DOut ∧
        ((∀ p ∈ D, 0 < p.2) → (∀ E : Finset N, ∀ p ∈ enrich E, 0 < p.2) → ∀ p ∈ DOut, 0 < p.2) ∧
        (FiniteElement.maxIndicator Finset.univ ROut < εTol ∨
          maxLen ≤ DOut.length ∨ mark ROut = ∅ ∨ enrich (mark ROut) = []) := by
  intro k; induction k with
  | zero =>
    intro D hk; rw [adaptiveRBFLoop]
    have hstop : FiniteElement.maxIndicator Finset.univ
        (dictResidualVec D pts K lam1 lam2 quadPt quadWt) < εTol ∨ maxLen ≤ D.length :=
      Or.inr (by omega)
    simp only [hstop, ↓reduceDIte]
    exact ⟨List.prefix_refl D, fun hD _ p hp ↦ hD p hp, Or.inr (Or.inl (by omega))⟩
  | succ k ih =>
    intro D hk; rw [adaptiveRBFLoop]
    set R := dictResidualVec D pts K lam1 lam2 quadPt quadWt
    by_cases hstop : FiniteElement.maxIndicator Finset.univ R < εTol ∨ maxLen ≤ D.length
    · simp only [hstop, ↓reduceDIte]
      exact ⟨List.prefix_refl D, fun hD _ p hp ↦ hD p hp,
        hstop.elim Or.inl (fun hlen ↦ Or.inr (Or.inl hlen))⟩
    · simp only [hstop, ↓reduceDIte]
      by_cases hE : (mark R).card = 0
      · simp only [hE, ↓reduceDIte]
        exact ⟨List.prefix_refl D, fun hD _ p hp ↦ hD p hp,
          Or.inr (Or.inr (Or.inl (Finset.card_eq_zero.mp hE)))⟩
      · simp only [hE, ↓reduceDIte]
        cases hB : enrich (mark R) with
        | nil => exact ⟨List.prefix_refl D, fun hD _ p hp ↦ hD p hp, Or.inr (Or.inr (Or.inr hB))⟩
        | cons b bs =>
          have hlen_lt : D.length < maxLen := Nat.lt_of_not_ge fun hge ↦ hstop (Or.inr hge)
          obtain ⟨hpref, hpos, hexit⟩ := ih (D ++ b :: bs)
            (by simp only [List.length_append, List.length_cons]; omega)
          exact ⟨(List.prefix_append D (b :: bs)).trans hpref, fun hD henr p hp ↦
            hpos (fun q hq ↦ (List.mem_append.mp hq).elim (hD q)
              (fun hqB ↦ henr (mark R) q (hB ▸ hqB))) henr p hp, hexit⟩

/-- Recursive execution of the residual-driven adaptive RBF enrichment loop on a subdomain,
terminating when `maxIndicator Finset.univ R < εTol`, `D₀.length + MMax ≤ D.length`, `mark R = ∅`,
or `enrich (mark R) = []`. -/
noncomputable def adaptiveRBFRun (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ)
    (lam1 lam2 : ℝ) (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) (quadWt : N → Q → ℝ)
    (D₀ : List (EuclideanSpace ℝ (Fin d) × ℝ)) (MMax : ℕ) (εTol : ℝ)
    (mark : (N → ℝ) → Finset N) (enrich : Finset N → List (EuclideanSpace ℝ (Fin d) × ℝ)) :
    List (EuclideanSpace ℝ (Fin d) × ℝ) :=
  adaptiveRBFLoop pts K lam1 lam2 quadPt quadWt (D₀.length + MMax) εTol mark enrich D₀
/-- Soundness and termination theorem for `adaptiveRBFRun`: prefix preservation, positive-width
invariance, exit-condition validity, and unique global Elastic Net optimality with strictly
positive $C^\infty$ recovered permeability when $0 \le \lambda_1$ and $0 < \lambda_2$. -/
theorem adaptiveRBFRun_spec (pts : N → EuclideanSpace ℝ (Fin d)) (K : N → ℝ) (lam1 lam2 : ℝ)
    (quadPt : N → Q → EuclideanSpace ℝ (Fin d)) (quadWt : N → Q → ℝ)
    (D₀ : List (EuclideanSpace ℝ (Fin d) × ℝ)) (MMax : ℕ) (εTol : ℝ)
    (mark : (N → ℝ) → Finset N) (enrich : Finset N → List (EuclideanSpace ℝ (Fin d) × ℝ)) :
    let DOut := adaptiveRBFRun pts K lam1 lam2 quadPt quadWt D₀ MMax εTol mark enrich
    let ROut := dictResidualVec DOut pts K lam1 lam2 quadPt quadWt
    D₀ <+: DOut ∧
      ((∀ p ∈ D₀, 0 < p.2) → (∀ E : Finset N, ∀ p ∈ enrich E, 0 < p.2) → ∀ p ∈ DOut, 0 < p.2) ∧
      (FiniteElement.maxIndicator Finset.univ ROut < εTol ∨
        D₀.length + MMax ≤ DOut.length ∨ mark ROut = ∅ ∨ enrich (mark ROut) = []) ∧
      (0 ≤ lam1 → 0 < lam2 →
        IsElasticNetMinimizer (featureMatrix (dictBasis DOut) pts) (logDataVec K) lam1 lam2
            (elasticNetMinimizer (featureMatrix (dictBasis DOut) pts) (logDataVec K) lam1 lam2) ∧
          (∀ β' : Fin DOut.length → ℝ,
            IsElasticNetMinimizer (featureMatrix (dictBasis DOut) pts) (logDataVec K) lam1 lam2 β' →
              β' = elasticNetMinimizer (featureMatrix (dictBasis DOut) pts) (logDataVec K)
                lam1 lam2) ∧
          (∀ x : EuclideanSpace ℝ (Fin d), 0 < dictRecoveredPerm DOut pts K lam1 lam2 x) ∧
          ContDiff ℝ ⊤ (dictRecoveredPerm DOut pts K lam1 lam2)) := by
  dsimp only [adaptiveRBFRun]
  obtain ⟨hpref, hpos, hexit⟩ :=
    adaptiveRBFLoop_invariants pts K lam1 lam2 quadPt quadWt (D₀.length + MMax) εTol mark enrich
      ((D₀.length + MMax) - D₀.length) D₀ le_rfl
  exact ⟨hpref, hpos, hexit, fun hlam1 hlam2 ↦
    ⟨isElasticNetMinimizer_elasticNetMinimizer hlam1 hlam2,
      fun _ hmin ↦ eq_elasticNetMinimizer_of_isElasticNetMinimizer hlam1 hlam2 hmin,
      dictRecoveredPerm_pos _ pts K lam1 lam2, contDiff_dictRecoveredPerm _ pts K lam1 lam2⟩⟩

end AdaptiveRBF

private lemma exp_mul_one_sub_le_one (x : ℝ) : (1 - x) * Real.exp x ≤ 1 := by
  have hmul := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)] :
    1 - x ≤ Real.exp (-x)) (Real.exp_pos x).le
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul

private lemma log_ten_bounds : (4 / 5 : ℝ) < Real.log 10 ∧ Real.log 10 < 4 := by
  have hexp_45 : Real.exp (4 / 5 : ℝ) ≤ 5 := by linarith [exp_mul_one_sub_le_one (4 / 5 : ℝ)]
  have hexp_4 : (10 : ℝ) < Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow; linarith
  exact ⟨by rw [← Real.log_exp (4 / 5 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) (by linarith),
    by rw [← Real.log_exp (4 : ℝ)]; exact Real.log_lt_log (by norm_num) hexp_4⟩

/-- Concrete non-degenerate 1D two-element step-permeability benchmark (`K = ![1, 10]`, midpoint
sampling on $[0, 1/2)$ and $[1/2, 1]$, initial Gaussian dictionary `D₀` of length $2$, top-$1$
marking `topResidualMark 1`, and halved width `refinedWidth (1 / 2) (1 / 4)`): the initial Elastic
Net fit is nonzero and `adaptiveRBFRun` performs a genuine adaptive enrichment step strictly
increasing dictionary length (`D₀.length < DOut.length`) with positive refined widths. -/
theorem adaptiveRBFRun_step1d_length_gt :
    let pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![EuclideanSpace.single (0 : Fin 1) (1 / 4 : ℝ),
        EuclideanSpace.single (0 : Fin 1) (3 / 4 : ℝ)]
    let K : Fin 2 → ℝ := ![1, 10]
    let D₀ : List (EuclideanSpace ℝ (Fin 1) × ℝ) := [(pts 0, 1 / 4), (pts 1, 1 / 4)]
    let quadPt : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) := fun j _ ↦ pts j
    let quadWt : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let enrich : Finset (Fin 2) → List (EuclideanSpace ℝ (Fin 1) × ℝ) :=
      fun E ↦ E.toList.map (fun j ↦ (pts j, refinedWidth (1 / 2) (1 / 4)))
    let DOut := adaptiveRBFRun pts K (1 / 2) 16 quadPt quadWt D₀ 2 1 (topResidualMark 1) enrich
    elasticNetMinimizer (featureMatrix (dictBasis D₀) pts) (logDataVec K) (1 / 2) 16 ≠ 0 ∧
      D₀.length < DOut.length ∧ ∀ p ∈ DOut, 0 < p.2 := by
  intro pts K D₀ quadPt quadWt enrich DOut
  obtain ⟨hlog_gt, hlog_lt⟩ := log_ten_bounds
  let Φ₀ := featureMatrix (dictBasis D₀) pts
  let β₀ := elasticNetMinimizer Φ₀ (logDataVec K) (1 / 2) 16
  have hβ_ne : β₀ ≠ 0 := fun hzero ↦ by
    have hdead := (elasticNetMinimizer_eq_zero_iff (Φ := Φ₀) (y := logDataVec K)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 16)).mp hzero ⟨1, by decide⟩
    have hcorr : (Φ₀ᵀ *ᵥ logDataVec K) ⟨1, by decide⟩ = Real.log 10 := by
      simp [Φ₀, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two, dictBasis_def, D₀]
    rw [hcorr, abs_of_pos (by linarith)] at hdead; linarith
  have hnorm_y : Matrix.vecL2NormSq (logDataVec K) < 16 := by
    rw [Matrix.vecL2NormSq_def, Fin.sum_univ_two]
    simp only [K, logDataVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 10)]
  have hnorm_β : β₀ ⟨0, by decide⟩ ^ 2 + β₀ ⟨1, by decide⟩ ^ 2 < 1 := by
    have hle := vecL2NormSq_le_of_isElasticNetMinimizer (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 16)
      (isElasticNetMinimizer_elasticNetMinimizer (Φ := Φ₀) (y := logDataVec K)
        (by norm_num) (by norm_num))
    have hsum : Matrix.vecL2NormSq β₀ = β₀ ⟨0, by decide⟩ ^ 2 + β₀ ⟨1, by decide⟩ ^ 2 := by
      rw [Matrix.vecL2NormSq_def]; exact Fin.sum_univ_two _
    linarith
  have hsurr_le : rbfSurrogate (dictBasis D₀) β₀ (pts 1) ≤ 3 / 2 := by
    rw [rbfSurrogate_def, show (∑ m : Fin D₀.length, β₀ m * dictBasis D₀ m (pts 1)) =
      β₀ ⟨0, by decide⟩ * dictBasis D₀ ⟨0, by decide⟩ (pts 1) +
        β₀ ⟨1, by decide⟩ * dictBasis D₀ ⟨1, by decide⟩ (pts 1) from Fin.sum_univ_two _]
    have hm : ∀ m : Fin D₀.length, β₀ m * dictBasis D₀ m (pts 1) ≤ |β₀ m| := fun m ↦
      (mul_le_mul_of_nonneg_right (le_abs_self _) (gaussianRBF_nonneg _ _ _)).trans
        ((mul_le_mul_of_nonneg_left (gaussianRBF_le_one _ _ _) (abs_nonneg _)).trans (mul_one _).le)
    nlinarith [hm ⟨0, by decide⟩, hm ⟨1, by decide⟩, sq_abs (β₀ ⟨0, by decide⟩),
      sq_abs (β₀ ⟨1, by decide⟩), sq_nonneg (|β₀ ⟨0, by decide⟩| - |β₀ ⟨1, by decide⟩|)]
  have hexp_le : dictRecoveredPerm D₀ pts K (1 / 2) 16 (pts 1) ≤ 8 := by
    have hexp_32 : Real.exp (3 / 2 : ℝ) ≤ 8 := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos (1 / 2 : ℝ)).le
        (by linarith [exp_mul_one_sub_le_one (1 / 2 : ℝ)] : Real.exp (1 / 2 : ℝ) ≤ 2) 3
      rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
    rw [dictRecoveredPerm_def, localLogElasticNetSurrogate_def, expSurrogate_apply,
      localElasticNetSurrogate_def]
    exact (Real.exp_le_exp.mpr hsurr_le).trans hexp_32
  let R₀ := dictResidualVec D₀ pts K (1 / 2) 16 quadPt quadWt
  have hR1_ge : 2 ≤ R₀ 1 := by
    rw [show R₀ 1 = (1 / 2 : ℝ) * (dictRecoveredPerm D₀ pts K (1 / 2) 16 (pts 1) - K 1) ^ 2 by
      simp [R₀, dictResidualVec_def, quadResidualIndicator_def, quadWt, quadPt],
      show K 1 = 10 from rfl]
    nlinarith [dictRecoveredPerm_pos D₀ pts K (1 / 2) 16 (pts 1)]
  have hstop_false : ¬ (FiniteElement.maxIndicator Finset.univ R₀ < 1 ∨
      D₀.length + 2 ≤ D₀.length) := by
    rintro (hlt | hlen)
    · linarith [hR1_ge.trans (FiniteElement.le_maxIndicator (Finset.mem_univ (1 : Fin 2)))]
    · simp [D₀] at hlen
  have hcard_mark : (topResidualMark 1 R₀).card = 1 := by
    simpa using (isTopMagnitudeSupport_topResidualMark 1 R₀).1
  have hcard_ne : (topResidualMark 1 R₀).card ≠ 0 := by omega
  have hDOut_step : D₀.length < DOut.length := by
    change D₀.length < (adaptiveRBFLoop pts K (1 / 2) 16 quadPt quadWt (D₀.length + 2) 1
      (topResidualMark 1) enrich D₀).length
    rw [adaptiveRBFLoop]
    simp only [show dictResidualVec D₀ pts K (1 / 2) 16 quadPt quadWt = R₀ from rfl,
      hstop_false, ↓reduceDIte, hcard_ne]
    cases hB : enrich (topResidualMark 1 R₀) with
    | nil =>
      have hlen : (enrich (topResidualMark 1 R₀)).length = 1 := by
        simp [enrich, Finset.length_toList, hcard_mark]
      rw [hB] at hlen; simp at hlen
    | cons b bs =>
      dsimp only
      have hle := (adaptiveRBFLoop_invariants pts K (1 / 2) 16 quadPt quadWt (D₀.length + 2) 1
        (topResidualMark 1) enrich ((D₀.length + 2) - (D₀ ++ b :: bs).length)
        (D₀ ++ b :: bs) le_rfl).1.length_le
      simp only [List.length_append, List.length_cons] at hle; omega
  refine ⟨hβ_ne, hDOut_step, (adaptiveRBFRun_spec pts K (1 / 2) 16 quadPt quadWt D₀ 2 1
      (topResidualMark 1) enrich).2.1 (fun p hp ↦ ?_) (fun _ p hp ↦ ?_)⟩
  · simp only [D₀, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · simp only [enrich, List.mem_map, Finset.mem_toList] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact refinedWidth_pos (by norm_num) (by norm_num)

end Papers.arxiv_2605_16564
