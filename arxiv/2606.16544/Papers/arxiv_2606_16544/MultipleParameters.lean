module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16544.BlockReduction
public import Papers.arxiv_2606_16544.DistinctParameters

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Classification and Nondegeneracy with Repeated Spectral Parameters

This module formalizes under standard Lean axioms the complete classification and linearized
nondegeneracy of $H^1(\mathbb{R})^N$ solutions to the one-dimensional $N$-component cubic nonlinear
Schrödinger system when the negative spectral parameters $\nu_1 \le \dots \le \nu_N < 0$ are
allowed to repeat with multiplicities $k_1 + \dots + k_K = N$ around distinct values
$\mu_1 < \dots < \mu_K < 0$:

1. **Extended soliton manifold $\mathcal{M}_{\mathrm{multi}}$ (`multiLiftSolH1`,
   `multiSolFamily`)**: Blockwise unit-sphere lifts $U_i^{a, n}(x) = n_i^{(\alpha)} V_\alpha^a(x)$
   ($i \in I_\alpha$) of the reduced $K$-component determinant soliton family $V^a$ along unit
   vectors $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$.
2. **Repeated-parameter classification (`mem_multiSolFamily_of_isNLSSolution`,
   `mem_multiSolFamily_iff_isNLSSolution`)**: Every $H^1(\mathbb{R})^N$ solution with nonvanishing
   spectral blocks $\sum_{i \in I_\alpha} u_i^2 \not\equiv 0$ belongs to
   $\mathcal{M}_{\mathrm{multi}}$, and conversely every member of $\mathcal{M}_{\mathrm{multi}}$
   solves the system with nonvanishing spectral blocks.
3. **Tangent space $T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$ and linearized nondegeneracy
   (`multiParamTangent`, `multiRotTangent`, `multiTangentSpace`,
   `h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace`,
   `finrank_h1KernelSubmodule_multiLiftSolH1`, `nondegeneracy_multiLiftSolH1`)**: Identification
   $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^{a, n}} = T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$
   and dimension formula $\dim_{\mathbb{R}} \ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^{a, n}} = N$.

## Main declarations

* `Papers.arxiv_2606_16544.multiLiftSolH1`, `Papers.arxiv_2606_16544.multiSolFamily`:
  lifted repeated-parameter soliton profiles $U^{a, n}$ and extended soliton family
  $\mathcal{M}_{\mathrm{multi}}$.
* `Papers.arxiv_2606_16544.mem_multiSolFamily_of_isNLSSolution`,
  `Papers.arxiv_2606_16544.mem_multiSolFamily_iff_isNLSSolution`:
  complete classification of repeated-parameter $H^1(\mathbb{R})^N$ solutions with nontrivial
  spectral blocks.
* `Papers.arxiv_2606_16544.multiParamTangent`, `Papers.arxiv_2606_16544.multiRotTangent`,
  `Papers.arxiv_2606_16544.multiTangentSpace`:
  amplitude tangent directions $\Phi^{(\gamma)}$, intra-block rotational tangent directions
  $\Psi^{(\alpha, \xi)}$, and tangent space $T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$.
* `Papers.arxiv_2606_16544.h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace`,
  `Papers.arxiv_2606_16544.finiteDimensional_h1KernelSubmodule_multiLiftSolH1`,
  `Papers.arxiv_2606_16544.finrank_h1KernelSubmodule_multiLiftSolH1`,
  `Papers.arxiv_2606_16544.nondegeneracy_multiLiftSolH1`:
  repeated-parameter linearized nondegeneracy and $N$-dimensionality of
  $\ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^{a, n}}$.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * `\label{eq:multi-lift}`, `\label{eq:multi-family}`:
    `Papers.arxiv_2606_16544.multiLiftSolH1`,
    `Papers.arxiv_2606_16544.nlsDensity_multiLiftSolH1`,
    `Papers.arxiv_2606_16544.multiSolFamily`.
  * `\label{thm:completeness-multiple-root}`:
    `Papers.arxiv_2606_16544.mem_multiSolFamily_of_isNLSSolution`,
    `Papers.arxiv_2606_16544.mem_multiSolFamily_iff_isNLSSolution`.
  * `\label{eq:tangent-a-direction}`,
    `\label{eq:tangent-space}`:
    `Papers.arxiv_2606_16544.multiParamTangent`, `Papers.arxiv_2606_16544.multiRotTangent`,
    `Papers.arxiv_2606_16544.multiTangentSpace`.
  * `\label{prop:nondegeneracy-multiple-roots}`:
    `Papers.arxiv_2606_16544.h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace`,
    `Papers.arxiv_2606_16544.finrank_h1KernelSubmodule_multiLiftSolH1`,
    `Papers.arxiv_2606_16544.nondegeneracy_multiLiftSolH1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Set

/-! ### Section 1: Extended repeated-parameter soliton family $\mathcal{M}_{\mathrm{multi}}$ -/

/-- Lifted $N$-component determinant soliton profile $U^{a, n} \in H^1(\mathbb{R})^N$ defined by
$U_i^{a, n}(x) = n_i^{(\alpha)} V_\alpha^a(x)$ for $i \in I_\alpha$, where $V^a$ is the reduced
$K$-component determinant soliton profile `detSolH1 μ a`. -/
def multiLiftSolH1 {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) : H1RN N :=
  blockLiftH1 mult hsum n (detSolH1 μ a)

/-- Definitional unfolding of `multiLiftSolH1`. -/
theorem multiLiftSolH1_def {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) :
    multiLiftSolH1 μ mult hsum a n = blockLiftH1 mult hsum n (detSolH1 μ a) := by
  rfl

@[simp, grind =]
theorem multiLiftSolH1_apply {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (i : Fin N) :
    multiLiftSolH1 μ mult hsum a n i =
      (n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩) •
        detSolH1 μ a (blockOfIndex mult hsum i) := by
  rw [multiLiftSolH1_def, blockLiftH1_apply]

/-- Blockwise evaluation formula $U_i^{a, n} = n_i^{(\alpha)} V_\alpha^a$ for $i \in I_\alpha$. -/
theorem multiLiftSolH1_apply_of_mem {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α)
    {α : Fin K} {i : Fin N} (hi : i ∈ spectralBlock (N := N) mult α) :
    multiLiftSolH1 μ mult hsum a n i = (n α ⟨i, hi⟩) • detSolH1 μ a α := by
  rw [multiLiftSolH1_def, blockLiftH1_apply_of_mem hsum n (detSolH1 μ a) hi]

/-- Pointwise Morrey representative formula $U_i^{a, n}(x) = n_i^{(\alpha)} V_\alpha^a(x)$ for
$i \in I_\alpha$. -/
theorem h1Rep_multiLiftSolH1_of_mem {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    (n : (α : Fin K) → BlockVec N mult α)
    {α : Fin K} {i : Fin N} (hi : i ∈ spectralBlock (N := N) mult α) (x : ℝ) :
    h1Rep (multiLiftSolH1 μ mult hsum a n i) x =
      n α ⟨i, hi⟩ * detSolProfile μ a α x := by
  rw [multiLiftSolH1_apply_of_mem μ mult hsum a n hi, h1Rep_smul, Pi.smul_apply,
    h1Rep_detSolH1 hμ_mono hμ_neg ha α, smul_eq_mul]

/-- Blockwise sum of squares $\sum_{i \in I_\alpha} (U_i^{a, n}(x))^2 = (V_\alpha^a(x))^2$ for unit
sphere weights $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$. -/
theorem sum_sq_h1Rep_multiLiftSolH1_block {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1)
    (α : Fin K) (x : ℝ) :
    ∑ i ∈ spectralBlock (N := N) mult α,
      (h1Rep (multiLiftSolH1 μ mult hsum a n i) x) ^ 2 =
        (h1Rep (detSolH1 μ a α) x) ^ 2 := by
  rw [multiLiftSolH1_def, sum_sq_h1Rep_blockLiftH1_block hsum hn]

/-- Total nonlinear density identity $\sum_{\ell=1}^N (U_\ell^{a, n})^2 = \sum_{\beta=1}^K
(V_\beta^a)^2$ for unit sphere weights $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$. -/
theorem nlsDensity_multiLiftSolH1 {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) (x : ℝ) :
    nlsDensity (fun i ↦ h1Rep (multiLiftSolH1 μ mult hsum a n i)) x =
      nlsDensity (fun α ↦ h1Rep (detSolH1 μ a α)) x := by
  rw [multiLiftSolH1_def, nlsDensity_blockLiftH1 hsum hn]

/-- Every lifted profile $U^{a, n}$ with $\mu_1 < \dots < \mu_K < 0$, $a \in (\mathbb{R} \setminus
\{0\})^K$, and $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$ solves the full $N$-component cubic NLS
system with spectral parameters $\nu_i = \mu_\alpha$ ($i \in I_\alpha$). -/
theorem isNLSSolution_multiLiftSolH1 {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    IsNLSSolution (multiSpectralParams μ mult hsum) (multiLiftSolH1 μ mult hsum a n) := by
  rw [multiLiftSolH1_def, isNLSSolution_blockLiftH1_iff hsum hn]
  exact isNLSSolution_detSolH1 hμ_mono hμ_neg ha

/-- Extended repeated-parameter soliton manifold
$$\mathcal{M}_{\mathrm{multi}}
  = \left\{ U^{a, n} : a \in (\mathbb{R} \setminus \{0\})^K,\
      n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1} \right\} \subseteq H^1(\mathbb{R})^N.$$ -/
def multiSolFamily {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N) : Set (H1RN N) :=
  {U : H1RN N | ∃ (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α),
    (∀ α : Fin K, a α ≠ 0) ∧
    (∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) ∧
    U = multiLiftSolH1 μ mult hsum a n}

/-- Definitional unfolding of `multiSolFamily`. -/
theorem multiSolFamily_def {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N) :
    multiSolFamily μ mult hsum =
      {U : H1RN N | ∃ (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α),
        (∀ α : Fin K, a α ≠ 0) ∧
        (∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) ∧
        U = multiLiftSolH1 μ mult hsum a n} := by
  rfl

@[simp, grind =]
theorem mem_multiSolFamily {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    {hsum : ∑ α : Fin K, mult α = N} {U : H1RN N} :
    U ∈ multiSolFamily μ mult hsum ↔
      ∃ (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α),
        (∀ α : Fin K, a α ≠ 0) ∧
        (∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) ∧
        U = multiLiftSolH1 μ mult hsum a n :=
  Iff.rfl

/-- Membership constructor for `multiLiftSolH1` in `multiSolFamily`. -/
theorem multiLiftSolH1_mem_multiSolFamily {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    multiLiftSolH1 μ mult hsum a n ∈ multiSolFamily μ mult hsum :=
  ⟨a, n, ha, hn, rfl⟩

/-- Every element of `multiSolFamily μ mult hsum` solves the repeated-parameter cubic NLS system
and has nonvanishing block density $\sum_{i \in I_\alpha} u_i^2 \not\equiv 0$ in every spectral
block $\alpha$. -/
theorem isNLSSolution_and_block_ne_zero_of_mem_multiSolFamily {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {u : H1RN N} (hu : u ∈ multiSolFamily μ mult hsum) :
    IsNLSSolution (multiSpectralParams μ mult hsum) u ∧
      ∀ α : Fin K,
        (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0 := by
  rcases hu with ⟨a, n, ha, hn, rfl⟩
  refine ⟨isNLSSolution_multiLiftSolH1 hsum hμ_mono hμ_neg ha hn, fun α hzero ↦ ?_⟩
  obtain ⟨x, hx⟩ := detSolProfile_ne_zero hμ_neg (ha α)
  have hx0 := congrFun hzero x
  rw [sum_sq_h1Rep_multiLiftSolH1_block hsum a hn α x,
    h1Rep_detSolH1 hμ_mono hμ_neg ha α] at hx0
  exact hx (sq_eq_zero_iff.mp hx0)

/-! ### Section 2: Complete classification for repeated spectral parameters -/

/-- **Complete classification of $H^1(\mathbb{R})^N$ solutions with repeated spectral parameters**:
let $\mu_1 < \dots < \mu_K < 0$ have multiplicities $k_1 + \dots + k_K = N$, with spectral blocks
$I_\alpha$ and repeated parameter list $\nu_i = \mu_\alpha$ ($i \in I_\alpha$). If
$u \in H^1(\mathbb{R})^N$ solves $-u_i'' - 2(\sum_{j=1}^N u_j^2) u_i = \nu_i u_i$ in $\mathbb{R}$
and satisfies $\sum_{i \in I_\alpha} u_i^2 \not\equiv 0$ for every $\alpha \in \{1, \dots, K\}$,
then $u \in \mathcal{M}_{\mathrm{multi}}$. -/
theorem mem_multiSolFamily_of_isNLSSolution {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {u : H1RN N} (hu : IsNLSSolution (multiSpectralParams μ mult hsum) u)
    (hblock : ∀ α : Fin K,
      (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0) :
    u ∈ multiSolFamily μ mult hsum := by
  obtain ⟨n, V, hn, hV_sol, hV_ne, rfl⟩ := exists_blockLiftH1_of_isNLSSolution hsum hu hblock
  obtain ⟨a, ha, rfl⟩ := exists_detSolH1_of_isNLSSolution hμ_mono hμ_neg hV_sol hV_ne
  exact ⟨a, n, ha, hn, (multiLiftSolH1_def μ mult hsum a n).symm⟩

/-- Exact equivalence characterizing $\mathcal{M}_{\mathrm{multi}}$ as the set of all
$H^1(\mathbb{R})^N$ solutions to the repeated-parameter cubic NLS system whose spectral blocks are
all nontrivial. -/
theorem mem_multiSolFamily_iff_isNLSSolution {K N : ℕ} {μ : Fin K → ℝ} {mult : Fin K → ℕ}
    (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0) {u : H1RN N} :
    u ∈ multiSolFamily μ mult hsum ↔
      IsNLSSolution (multiSpectralParams μ mult hsum) u ∧
        ∀ α : Fin K,
          (fun x : ℝ ↦ ∑ i ∈ spectralBlock (N := N) mult α, (h1Rep (u i) x) ^ 2) ≠ 0 :=
  ⟨isNLSSolution_and_block_ne_zero_of_mem_multiSolFamily hsum hμ_mono hμ_neg,
    fun ⟨hu, hblock⟩ ↦ mem_multiSolFamily_of_isNLSSolution hsum hμ_mono hμ_neg hu hblock⟩

/-! ### Section 3: Tangent space $T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$ and nondegeneracy -/

/-- Amplitude tangent direction $\Phi^{(\gamma)} \in H^1(\mathbb{R})^N$ defined blockwise by
$\Phi_i^{(\gamma)} = n_i^{(\alpha)} \partial_{a_\gamma} V_\alpha^a$ for $i \in I_\alpha$. -/
def multiParamTangent {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (γ : Fin K) : H1RN N :=
  blockLiftH1 mult hsum n (detSolParamDerivH1 μ a γ)

/-- Definitional unfolding of `multiParamTangent`. -/
theorem multiParamTangent_def {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (γ : Fin K) :
    multiParamTangent μ mult hsum a n γ =
      blockLiftH1 mult hsum n (detSolParamDerivH1 μ a γ) := by
  rfl

@[simp, grind =]
theorem multiParamTangent_apply {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (γ : Fin K) (i : Fin N) :
    multiParamTangent μ mult hsum a n γ i =
      (n (blockOfIndex mult hsum i) ⟨i, blockOfIndex_mem mult hsum i⟩) •
        detSolParamDerivH1 μ a γ (blockOfIndex mult hsum i) := by
  rw [multiParamTangent_def, blockLiftH1_apply]

/-- Blockwise evaluation formula $\Phi_i^{(\gamma)} = n_i^{(\alpha)} \partial_{a_\gamma} V_\alpha^a$
for $i \in I_\alpha$. -/
theorem multiParamTangent_apply_of_mem {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (γ : Fin K)
    {α : Fin K} {i : Fin N} (hi : i ∈ spectralBlock (N := N) mult α) :
    multiParamTangent μ mult hsum a n γ i =
      (n α ⟨i, hi⟩) • detSolParamDerivH1 μ a γ α := by
  rw [multiParamTangent_def, blockLiftH1_apply_of_mem hsum n _ hi]

/-- Rotational tangent direction $\Psi^{(\alpha, \xi)} \in H^1(\mathbb{R})^N$ supported on block
$I_\alpha$, defined by $\Psi_i^{(\alpha, \xi)} = \xi_i V_\alpha^a$ for $i \in I_\alpha$ and $0$ for
$i \notin I_\alpha$. -/
def multiRotTangent {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (a : Fin K → ℝ) (α : Fin K) (ξ : BlockVec N mult α) : H1RN N :=
  blockRotLiftH1 mult (detSolH1 μ a) α ξ

/-- Definitional unfolding of `multiRotTangent`. -/
theorem multiRotTangent_def {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (a : Fin K → ℝ) (α : Fin K) (ξ : BlockVec N mult α) :
    multiRotTangent μ mult a α ξ = blockRotLiftH1 mult (detSolH1 μ a) α ξ := by
  rfl

@[simp, grind =]
theorem multiRotTangent_apply {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (a : Fin K → ℝ) (α : Fin K) (ξ : BlockVec N mult α) (i : Fin N) :
    multiRotTangent μ mult a α ξ i =
      if hi : i ∈ spectralBlock (N := N) mult α then (ξ ⟨i, hi⟩) • detSolH1 μ a α else 0 := by
  rw [multiRotTangent_def, blockRotLiftH1_apply]

/-- On-block evaluation $\Psi_i^{(\alpha, \xi)} = \xi_i V_\alpha^a$ for $i \in I_\alpha$. -/
theorem multiRotTangent_apply_of_mem {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (a : Fin K → ℝ) {α : Fin K} (ξ : BlockVec N mult α) {i : Fin N}
    (hi : i ∈ spectralBlock (N := N) mult α) :
    multiRotTangent μ mult a α ξ i = (ξ ⟨i, hi⟩) • detSolH1 μ a α := by
  rw [multiRotTangent_def, blockRotLiftH1_apply_of_mem mult _ ξ hi]

/-- Off-block vanishing $\Psi_i^{(\alpha, \xi)} = 0$ for $i \notin I_\alpha$. -/
theorem multiRotTangent_apply_of_notMem {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (a : Fin K → ℝ) {α : Fin K} (ξ : BlockVec N mult α) {i : Fin N}
    (hi : i ∉ spectralBlock (N := N) mult α) :
    multiRotTangent μ mult a α ξ i = 0 := by
  rw [multiRotTangent_def, blockRotLiftH1_apply_of_notMem mult _ ξ hi]

/-- Tangent space $T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}} \le H^1(\mathbb{R})^N$ spanned by the
amplitude directions $\Phi^{(\gamma)}$ ($\gamma = 1, \dots, K$) and the intra-block rotational
directions $\Psi^{(\alpha, \xi)}$ ($\alpha = 1, \dots, K$, $\langle \xi, n^{(\alpha)} \rangle = 0$):
$$T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}
  = \mathrm{span}_{\mathbb{R}} \left\{ \Phi^{(\gamma)},\ \Psi^{(\alpha, \xi)} :
      \gamma, \alpha \in \{1, \dots, K\},\ \xi \cdot n^{(\alpha)} = 0 \right\}.$$ -/
def multiTangentSpace {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) : Submodule ℝ (H1RN N) :=
  Submodule.span ℝ (Set.range (multiParamTangent μ mult hsum a n) ∪
    {ψ : H1RN N | ∃ (α : Fin K) (ξ : BlockVec N mult α),
      inner ℝ ξ (n α) = 0 ∧ ψ = multiRotTangent μ mult a α ξ})

/-- Definitional unfolding of `multiTangentSpace`. -/
theorem multiTangentSpace_def {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) :
    multiTangentSpace μ mult hsum a n =
      Submodule.span ℝ (Set.range (multiParamTangent μ mult hsum a n) ∪
        {ψ : H1RN N | ∃ (α : Fin K) (ξ : BlockVec N mult α),
          inner ℝ ξ (n α) = 0 ∧ ψ = multiRotTangent μ mult a α ξ}) := by
  rfl

/-- Every amplitude tangent vector $\Phi^{(\gamma)}$ belongs to `multiTangentSpace`. -/
theorem multiParamTangent_mem_multiTangentSpace {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (γ : Fin K) :
    multiParamTangent μ mult hsum a n γ ∈ multiTangentSpace μ mult hsum a n :=
  Submodule.subset_span (Set.mem_union_left _ ⟨γ, rfl⟩)

/-- Every rotational tangent vector $\Psi^{(\alpha, \xi)}$ with $\langle \xi, n^{(\alpha)} \rangle
= 0$ belongs to `multiTangentSpace`. -/
theorem multiRotTangent_mem_multiTangentSpace {K N : ℕ} (μ : Fin K → ℝ) (mult : Fin K → ℕ)
    (hsum : ∑ α : Fin K, mult α = N)
    (a : Fin K → ℝ) (n : (α : Fin K) → BlockVec N mult α) (α : Fin K)
    {ξ : BlockVec N mult α} (hξ : inner ℝ ξ (n α) = 0) :
    multiRotTangent μ mult a α ξ ∈ multiTangentSpace μ mult hsum a n :=
  Submodule.subset_span (Set.mem_union_right _ ⟨α, ξ, hξ, rfl⟩)

/-- **Kernel characterization for repeated spectral parameters**: for $\mu_1 < \dots < \mu_K < 0$,
$a \in (\mathbb{R} \setminus \{0\})^K$, and $n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$, the
$H^1(\mathbb{R})^N$ kernel of $\mathcal{L}_{U^{a, n}}$ coincides with the tangent space
$T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$. -/
theorem h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    h1KernelSubmodule (multiSpectralParams μ mult hsum) (multiLiftSolH1 μ mult hsum a n) =
      multiTangentSpace μ mult hsum a n := by
  rw [multiLiftSolH1_def,
    h1KernelSubmodule_blockLiftH1_eq_span hsum hn
      (isNLSSolution_detSolH1 hμ_mono hμ_neg ha) (detSolH1_ne_zero hμ_mono hμ_neg ha)
      (h1KernelSubmodule_detSolH1_eq_span hμ_mono hμ_neg ha).symm,
    multiTangentSpace_def]
  congr 1
  ext ψ
  simp only [Set.mem_union, Set.mem_image, Set.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq,
    SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
  constructor
  · rintro (⟨p, ⟨γ, rfl⟩, rfl⟩ | ⟨α, ξ, hξ, rfl⟩)
    · exact Or.inl ⟨γ, rfl⟩
    · exact Or.inr ⟨α, ξ, hξ, rfl⟩
  · rintro (⟨γ, rfl⟩ | ⟨α, ξ, hξ, rfl⟩)
    · exact Or.inl ⟨detSolParamDerivH1 μ a γ, ⟨γ, rfl⟩, rfl⟩
    · exact Or.inr ⟨α, ξ, hξ, rfl⟩

/-- Finite-dimensionality of the $H^1(\mathbb{R})^N$ linearized kernel around $U^{a, n} \in
\mathcal{M}_{\mathrm{multi}}$. -/
theorem finiteDimensional_h1KernelSubmodule_multiLiftSolH1 {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    FiniteDimensional ℝ
      (h1KernelSubmodule (multiSpectralParams μ mult hsum)
        (multiLiftSolH1 μ mult hsum a n)) := by
  have : FiniteDimensional ℝ (h1KernelSubmodule μ (detSolH1 μ a)) :=
    finiteDimensional_h1KernelSubmodule_detSolH1 hμ_mono hμ_neg ha
  rw [multiLiftSolH1_def]
  exact finiteDimensional_h1KernelSubmodule_blockLiftH1 hsum hn
    (isNLSSolution_detSolH1 hμ_mono hμ_neg ha) (detSolH1_ne_zero hμ_mono hμ_neg ha)

/-- **Dimension formula $\dim_{\mathbb{R}} \ker_{H^1(\mathbb{R})^N} \mathcal{L}_{U^{a, n}} = N$**
for repeated spectral parameters. -/
theorem finrank_h1KernelSubmodule_multiLiftSolH1 {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    Module.finrank ℝ
      (h1KernelSubmodule (multiSpectralParams μ mult hsum)
        (multiLiftSolH1 μ mult hsum a n)) = N := by
  have : FiniteDimensional ℝ (h1KernelSubmodule μ (detSolH1 μ a)) :=
    finiteDimensional_h1KernelSubmodule_detSolH1 hμ_mono hμ_neg ha
  rw [multiLiftSolH1_def]
  exact finrank_h1KernelSubmodule_blockLiftH1 hsum hn
    (isNLSSolution_detSolH1 hμ_mono hμ_neg ha) (detSolH1_ne_zero hμ_mono hμ_neg ha)
    (finrank_h1KernelSubmodule_detSolH1 hμ_mono hμ_neg ha)

/-- Dimension of the tangent space $T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$ equals $N$. -/
theorem finrank_multiTangentSpace {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    Module.finrank ℝ (multiTangentSpace μ mult hsum a n) = N := by
  rw [← h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace hsum hμ_mono hμ_neg ha hn]
  exact finrank_h1KernelSubmodule_multiLiftSolH1 hsum hμ_mono hμ_neg ha hn

/-- **Nondegeneracy of $\mathcal{M}_{\mathrm{multi}}$ for repeated spectral parameters**: for every
$U^{a, n} \in \mathcal{M}_{\mathrm{multi}}$ ($a \in (\mathbb{R} \setminus \{0\})^K$,
$n^{(\alpha)} \in \mathbb{S}^{k_\alpha - 1}$), the $H^1(\mathbb{R})^N$ kernel of
$\mathcal{L}_{U^{a, n}}$ has dimension $N$ and equals the tangent space
$T_{U^{a, n}} \mathcal{M}_{\mathrm{multi}}$. -/
theorem nondegeneracy_multiLiftSolH1 {K N : ℕ} {μ : Fin K → ℝ}
    {mult : Fin K → ℕ} (hsum : ∑ α : Fin K, mult α = N)
    (hμ_mono : StrictMono μ) (hμ_neg : ∀ α : Fin K, μ α < 0)
    {a : Fin K → ℝ} (ha : ∀ α : Fin K, a α ≠ 0)
    {n : (α : Fin K) → BlockVec N mult α}
    (hn : ∀ α : Fin K, n α ∈ Metric.sphere (0 : BlockVec N mult α) 1) :
    Module.finrank ℝ
        (h1KernelSubmodule (multiSpectralParams μ mult hsum)
          (multiLiftSolH1 μ mult hsum a n)) = N ∧
      h1KernelSubmodule (multiSpectralParams μ mult hsum) (multiLiftSolH1 μ mult hsum a n) =
        multiTangentSpace μ mult hsum a n :=
  ⟨finrank_h1KernelSubmodule_multiLiftSolH1 hsum hμ_mono hμ_neg ha hn,
    h1KernelSubmodule_multiLiftSolH1_eq_multiTangentSpace hsum hμ_mono hμ_neg ha hn⟩

end Papers.arxiv_2606_16544
