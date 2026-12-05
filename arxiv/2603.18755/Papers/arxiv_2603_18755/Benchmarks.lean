/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Landi, A. Scaravelli, M. C. Tesi, C.
   Testa, "Spreading of pathological proteins through brain networks: a case study for
   Alzheimers disease", arXiv:2603.18755 (v1), https://arxiv.org/abs/2603.18755v1, DOI:
   https://doi.org/10.3934/mbe.2026024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2603_18755.ClinicalEvaluation
public import Papers.arxiv_2603_18755.SpreadingDynamics

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmark Connectome Operators, Equilibria, and Intended-Domain Witnesses (`arXiv:2603.18755v1`)

This module instantiates the general macroscopic $A\beta$–$\tau$ spreading equations
`\eqref{eq:system}` on the concrete connectome constructions of Section 3 and the numerical
experimental setting of Section 5 of Landi, Scaravelli, Tesi, and Testa (`arXiv:2603.18755v1`),
and verifies joint non-vacuity and Erratum 1 dynamical failure on non-degenerate witnesses:

1. **Experimental horizon and Table 2 benchmark parameters**: integration interval `[0, 500]`
   (`stdInitialTime`, `stdFinalTime`), Table 2 kinetic rates `stdSpreadingRates eps gamma3 cw`
   with strict-positivity and admissibility characterizations across all 14 benchmark trials of
   Tables 3–6 (`tables3To6_stdSpreadingRates_isPositive`).
2. **Connectome-instantiated spreading operators**: the intrinsic proximity Laplacian
   `proximityLaplacianCLM`, cumulative diffusion Laplacian `cumulativeDiffusionCLM` (NSD and
   Metzler), structural Laplacians `structuralLaplacianL` and `structuralLaplacianNL`, structural
   diffusion CLMs `structuralDiffusionCLML` and `structuralDiffusionCLMNL` (Tables 5–6),
   canonical eigenbases `structuralFourierBasisL` and `structuralFourierBasisNL` (diagonalizing
   both PSD and NSD Laplacians and commuting with graph convolution), and $\ell^2$ operator-norm
   bounds for `cumulativeConvCLM` and `shortestPathConvCLM`.
3. **Equilibria, `[0, 500]` path-connectome trajectories, and Erratum 1 ODE witness**: constant
   annihilation `psdLaplacianCLM_constVec`, IVT existence of a strictly positive spatially uniform
   $A\beta$ steady state (`exists_positive_uniform_abeta_eqm_std`) with dimer concentration above
   the $\tau$-synergy threshold `p.uw`, nontrivial coupled `[0, 500]` solution witnesses on
   `path3Graph` under cumulative diffusion (`stdBenchmarkDiffusion_path3`), structural
   convolution (`stdBenchmarkConv_path3`), and the Table 3–4 exact-match parameter triples
   (`tables3And4_exact_benchmarks_path3`), plus the exact $K_2$ ODE trajectory witness proving
   Erratum 1 dynamical nonnegativity failure (`erratum_shuman_psd_tau_negativity_on_k2`).

## Main declarations

- `Papers.arxiv_2603_18755.stdInitialTime`, `Papers.arxiv_2603_18755.stdFinalTime`,
  `Papers.arxiv_2603_18755.stdSpreadingRates`,
  `Papers.arxiv_2603_18755.stdSpreadingRates_sigmaMin`,
  `Papers.arxiv_2603_18755.tables3To6_stdSpreadingRates_isPositive`
- `Papers.arxiv_2603_18755.proximityLaplacianCLM`,
  `Papers.arxiv_2603_18755.cumulativeDiffusionCLM`,
  `Papers.arxiv_2603_18755.structuralLaplacianL`,
  `Papers.arxiv_2603_18755.structuralLaplacianNL`,
  `Papers.arxiv_2603_18755.structuralDiffusionCLML`,
  `Papers.arxiv_2603_18755.structuralDiffusionCLMNL`,
  `Papers.arxiv_2603_18755.structuralFourierBasisL`,
  `Papers.arxiv_2603_18755.structuralFourierBasisNL`,
  `Papers.arxiv_2603_18755.cumulativeKernelVec`,
  `Papers.arxiv_2603_18755.cumulativeConvCLM`,
  `Papers.arxiv_2603_18755.shortestPathKernelVec`,
  `Papers.arxiv_2603_18755.shortestPathConvCLM`
- `Papers.arxiv_2603_18755.isLaplacianEigenbasis_nsd_neg`,
  `Papers.arxiv_2603_18755.norm_cumulativeConvCLM_le`,
  `Papers.arxiv_2603_18755.norm_shortestPathConvCLM_le`
- `Papers.arxiv_2603_18755.psdLaplacianCLM_constVec`,
  `Papers.arxiv_2603_18755.isAbetaSolutionOn_constVec`,
  `Papers.arxiv_2603_18755.exists_positive_uniform_abeta_eqm_std`
- `Papers.arxiv_2603_18755.stdBenchmarkDiffusion_path3`,
  `Papers.arxiv_2603_18755.stdBenchmarkConv_path3`,
  `Papers.arxiv_2603_18755.path3TauOp`,
  `Papers.arxiv_2603_18755.tables3And4_exact_benchmarks_path3`,
  `Papers.arxiv_2603_18755.erratum_shuman_psd_tau_negativity_on_k2`

## Source correspondence

`main_arxiv_2.tex`:
- Section 2 & Section 3 (`L206–220`, `L259–333`, `\eqref{eq:diff}`, `\eqref{eq:conv}`,
  `\eqref{eq:kernel}`): `proximityLaplacianCLM`, `cumulativeDiffusionCLM`,
  `structuralLaplacianL`, `structuralLaplacianNL`, `structuralFourierBasisL`,
  `structuralFourierBasisNL`, `cumulativeConvCLM`.
- Subsection 5.1 & Table 2 (`L398–448`): `stdInitialTime`,
  `stdFinalTime`, `stdSpreadingRates`, `stdSpreadingRates_sigmaMin`,
  `tables3To6_stdSpreadingRates_isPositive`.
- Subsection 5.3 & Tables 3–6 (`L488–592`): `structuralDiffusionCLML`,
  `structuralDiffusionCLMNL`, `shortestPathConvCLM`, `exists_positive_uniform_abeta_eqm_std`,
  `stdBenchmarkDiffusion_path3`, `stdBenchmarkConv_path3`,
  `tables3And4_exact_benchmarks_path3`.

## Formalization Notes

- **Erratum 1 ODE witness (`erratum_shuman_psd_tau_negativity_on_k2`)**: complements
  `erratum_shuman_psd_breaks_metzler_and_positivity` (`GraphOperators.lean`) by exhibiting the
  exact closed-form solution on $K_2$ of `\eqref{eq:w}` under Shuman's PSD Laplacian starting
  from nonnegative data `![0, 1]` and immediately turning strictly negative at node `0` for
  all `t > 0`.
- **Omitted $\varepsilon$ in Table 2 (`main_arxiv_2.tex:416–429`)**: Table 2 omits the fast $A\beta$
  timescale $\varepsilon$ along with $(\gamma_3, C_{\mathbf{w}})$; `stdSpreadingRates`
  parameterizes all three explicitly (`eps gamma3 cw`).
- **Erratum 3 eigenbasis non-uniqueness (`main_arxiv_2.tex:213–216, 260, 309, 446–448`)**:
  `structuralFourierBasisL` and `structuralFourierBasisNL` realize a canonical choice via
  `standardLaplacianBasis` (`Matrix.IsHermitian.eigenvectorUnitary`).
-/

@[expose] public section

namespace Papers.arxiv_2603_18755

open Filter Matrix Real Set
open scoped RealInnerProductSpace Topology

local instance instContinuousSMulEuclideanSpaceBenchmarks {V : Type*} :
    ContinuousSMul ℝ (EuclideanSpace ℝ V) where
  continuous_smul := continuous_induced_rng.mpr (continuous_pi fun i ↦
    continuous_fst.mul ((continuous_apply i).comp (continuous_induced_dom.comp continuous_snd)))

/-! ### 1. Experimental Horizon and Table 2 Benchmark Parameters -/

section Table2Setting

/-- Standard numerical simulation initial time $t_0 = 0$. -/
def stdInitialTime : ℝ := 0

/-- Definitional unfolding of `stdInitialTime`. -/
theorem stdInitialTime_def : stdInitialTime = 0 := rfl

/-- Standard numerical simulation final time $t_f = 500$. -/
def stdFinalTime : ℝ := 500

/-- Definitional unfolding of `stdFinalTime`. -/
theorem stdFinalTime_def : stdFinalTime = 500 := rfl

/-- Strict ordering `stdInitialTime < stdFinalTime` for the `[0, 500]` simulation horizon. -/
theorem stdInitialTime_lt_stdFinalTime : stdInitialTime < stdFinalTime := by
  rw [stdInitialTime_def, stdFinalTime_def]; norm_num

/-- Non-strict ordering `stdInitialTime ≤ stdFinalTime`. -/
theorem stdInitialTime_le_stdFinalTime : stdInitialTime ≤ stdFinalTime :=
  stdInitialTime_lt_stdFinalTime.le

/-- Standard parameter bundle fixing `γ₁ = 0.001`, `γ₂ = 0.001`, `α = 0.1`, `C_{u₁} = 0.05`,
`U_w = 0.01`, `σ₁ = σ₂ = σ₃ = 0.1`, `σ₄ = 0.11`, and parameterizing `eps`, `gamma3`, and `cw`. -/
noncomputable def stdSpreadingRates (eps gamma3 cw : ℝ) : SpreadingRates where
  eps := eps
  gamma1 := 1 / 1000
  gamma2 := 1 / 1000
  gamma3 := gamma3
  alpha := 1 / 10
  cu1 := 1 / 20
  cw := cw
  uw := 1 / 100
  sigma1 := 1 / 10
  sigma2 := 1 / 10
  sigma3 := 1 / 10
  sigma4 := 11 / 100

/-- Definitional unfolding of `stdSpreadingRates`. -/
theorem stdSpreadingRates_def (eps gamma3 cw : ℝ) :
    stdSpreadingRates eps gamma3 cw =
      { eps := eps
        gamma1 := 1 / 1000
        gamma2 := 1 / 1000
        gamma3 := gamma3
        alpha := 1 / 10
        cu1 := 1 / 20
        cw := cw
        uw := 1 / 100
        sigma1 := 1 / 10
        sigma2 := 1 / 10
        sigma3 := 1 / 10
        sigma4 := 11 / 100 } := rfl

@[simp] theorem stdSpreadingRates_eps (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).eps = eps := rfl

@[simp] theorem stdSpreadingRates_gamma1 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).gamma1 = 1 / 1000 := rfl

@[simp] theorem stdSpreadingRates_gamma2 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).gamma2 = 1 / 1000 := rfl

@[simp] theorem stdSpreadingRates_gamma3 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).gamma3 = gamma3 := rfl

@[simp] theorem stdSpreadingRates_alpha (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).alpha = 1 / 10 := rfl

@[simp] theorem stdSpreadingRates_cu1 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).cu1 = 1 / 20 := rfl

@[simp] theorem stdSpreadingRates_cw (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).cw = cw := rfl

@[simp] theorem stdSpreadingRates_uw (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).uw = 1 / 100 := rfl

@[simp] theorem stdSpreadingRates_sigma1 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).sigma1 = 1 / 10 := rfl

@[simp] theorem stdSpreadingRates_sigma2 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).sigma2 = 1 / 10 := rfl

@[simp] theorem stdSpreadingRates_sigma3 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).sigma3 = 1 / 10 := rfl

@[simp] theorem stdSpreadingRates_sigma4 (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).sigma4 = 11 / 100 := rfl

/-- Minimum $A\beta$ clearance rate of `stdSpreadingRates` equals `1 / 10`. -/
theorem stdSpreadingRates_sigmaMin (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).sigmaMin = 1 / 10 := by
  rw [SpreadingRates.sigmaMin_def, stdSpreadingRates_sigma1, stdSpreadingRates_sigma2,
    stdSpreadingRates_sigma3]
  norm_num

/-- Strict positivity of `stdSpreadingRates eps gamma3 cw` reduces to positivity of the three
free parameters `eps`, `gamma3`, and `cw`. -/
theorem stdSpreadingRates_isPositive_iff (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).IsPositive ↔ 0 < eps ∧ 0 < gamma3 ∧ 0 < cw := by
  rw [SpreadingRates.isPositive_def]
  simp only [stdSpreadingRates_eps, stdSpreadingRates_gamma1, stdSpreadingRates_gamma2,
    stdSpreadingRates_gamma3, stdSpreadingRates_alpha, stdSpreadingRates_cu1,
    stdSpreadingRates_cw, stdSpreadingRates_uw, stdSpreadingRates_sigma1,
    stdSpreadingRates_sigma2, stdSpreadingRates_sigma3, stdSpreadingRates_sigma4]
  constructor
  · intro h; exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · rintro ⟨he, hg, hc⟩
    exact ⟨he, by norm_num, by norm_num, hg, by norm_num, by norm_num, hc, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Admissibility of `stdSpreadingRates eps gamma3 cw` reduces to `0 < eps`, `0 ≤ gamma3`, and
`0 ≤ cw`. -/
theorem stdSpreadingRates_isAdmissible_iff (eps gamma3 cw : ℝ) :
    (stdSpreadingRates eps gamma3 cw).IsAdmissible ↔ 0 < eps ∧ 0 ≤ gamma3 ∧ 0 ≤ cw := by
  rw [SpreadingRates.isAdmissible_def]
  simp only [stdSpreadingRates_eps, stdSpreadingRates_gamma1, stdSpreadingRates_gamma2,
    stdSpreadingRates_gamma3, stdSpreadingRates_alpha, stdSpreadingRates_cu1,
    stdSpreadingRates_cw, stdSpreadingRates_sigma1, stdSpreadingRates_sigma2,
    stdSpreadingRates_sigma3, stdSpreadingRates_sigma4]
  constructor
  · intro h; exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · rintro ⟨he, hg, hc⟩
    exact ⟨he, by norm_num, by norm_num, hg, by norm_num, by norm_num, hc,
      by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Every trial parameter triple `(eps, t.gamma3, t.cw)` (`0 < eps`) across the 14 benchmark
rows in `table3SixROITrials`, `table4TenROITrials`, `table5SixROINonCumTrials`, and
`table6TenROINonCumTrials` yields a strictly positive `stdSpreadingRates`. -/
theorem tables3To6_stdSpreadingRates_isPositive {eps : ℝ} (heps : 0 < eps) :
    (∀ t ∈ table3SixROITrials, (stdSpreadingRates eps t.gamma3 t.cw).IsPositive) ∧
    (∀ t ∈ table4TenROITrials, (stdSpreadingRates eps t.gamma3 t.cw).IsPositive) ∧
    (∀ t ∈ table5SixROINonCumTrials, (stdSpreadingRates eps t.gamma3 t.cw).IsPositive) ∧
    (∀ t ∈ table6TenROINonCumTrials, (stdSpreadingRates eps t.gamma3 t.cw).IsPositive) := by
  obtain ⟨h3, h4, h5, h6⟩ := tables3To6_pos_params
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hp := h3 t ht
    exact (stdSpreadingRates_isPositive_iff _ _ _).mpr ⟨heps, mod_cast hp.1, mod_cast hp.2⟩
  · have hp := h4 t ht
    exact (stdSpreadingRates_isPositive_iff _ _ _).mpr ⟨heps, mod_cast hp.1, mod_cast hp.2⟩
  · have hp := h5 t ht
    exact (stdSpreadingRates_isPositive_iff _ _ _).mpr ⟨heps, mod_cast hp.1, mod_cast hp.2⟩
  · have hp := h6 t ht
    exact (stdSpreadingRates_isPositive_iff _ _ _).mpr ⟨heps, mod_cast hp.1, mod_cast hp.2⟩

end Table2Setting

/-! ### 2. Connectome-Instantiated Diffusion and Convolution Operators -/

section ProximityMatrix

variable {V : Type*}

/-- Coordinatewise nonnegativity of the intrinsic proximity weight matrix. -/
theorem weightMatrix_proximityWeight_nonneg (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P δ_P : ℝ)
    (i j : V) : 0 ≤ weightMatrix (proximityWeight G ℓ R_P δ_P) i j :=
  weightMatrix_nonneg (proximityWeight_nonneg G ℓ R_P δ_P) i j

end ProximityMatrix

section ConnectomeKernelVectors

variable {V : Type*} [Fintype V]

/-- Symmetry and weight-balance of the intrinsic proximity weight matrix when `ℓ` is symmetric. -/
theorem weightMatrix_proximityWeight_isWeightBalanced (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_P δ_P : ℝ) :
    (weightMatrix (proximityWeight G ℓ R_P δ_P)).IsWeightBalanced :=
  (isSymm_weightMatrix_iff.mpr (proximityWeight_symm G hℓ R_P δ_P)).isWeightBalanced

/-- Cumulative convolution kernel `k_τ` embedded as a signal in `EuclideanSpace ℝ V`. -/
noncomputable def cumulativeKernelVec (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C δ_K : ℝ) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 (cumulativeKernel G ℓ R_C δ_K)

/-- Definitional unfolding of `cumulativeKernelVec`. -/
theorem cumulativeKernelVec_def (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C δ_K : ℝ) :
    cumulativeKernelVec G ℓ R_C δ_K = WithLp.toLp 2 (cumulativeKernel G ℓ R_C δ_K) := rfl

@[simp, grind =] theorem cumulativeKernelVec_apply (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δ_K : ℝ) (i : V) :
    cumulativeKernelVec G ℓ R_C δ_K i = cumulativeKernel G ℓ R_C δ_K i := rfl

/-- Euclidean norm bound on `cumulativeKernelVec`: since `0 < k_τ(i) ≤ 1`,
`‖cumulativeKernelVec‖ ≤ √(|V|)`. -/
theorem norm_cumulativeKernelVec_le (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C : ℝ)
    {δ_K : ℝ} (hδ : 0 < δ_K) :
    ‖cumulativeKernelVec G ℓ R_C δ_K‖ ≤ Real.sqrt (Fintype.card V) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : V, (cumulativeKernelVec G ℓ R_C δ_K i) ^ 2
    _ ≤ ∑ _i : V, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rw [cumulativeKernelVec_apply]
        have hp : 0 ≤ cumulativeKernel G ℓ R_C δ_K i := (cumulativeKernel_pos G ℓ R_C δ_K i).le
        have h1 : cumulativeKernel G ℓ R_C δ_K i ≤ 1 := cumulativeKernel_le_one G ℓ R_C hδ i
        nlinarith
    _ = (Fintype.card V : ℝ) := by simp

/-- Shortest-path kernel `k_τ^{sp}` embedded as a signal in `EuclideanSpace ℝ V`. -/
noncomputable def shortestPathKernelVec (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δtilde : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (shortestPathKernel G ℓ R_C δtilde)

/-- Definitional unfolding of `shortestPathKernelVec`. -/
theorem shortestPathKernelVec_def (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_C δtilde : ℝ) :
    shortestPathKernelVec G ℓ R_C δtilde = WithLp.toLp 2 (shortestPathKernel G ℓ R_C δtilde) := rfl

@[simp, grind =] theorem shortestPathKernelVec_apply (G : SimpleGraph V) (ℓ : V → V → ℝ)
    (R_C δtilde : ℝ) (i : V) :
    shortestPathKernelVec G ℓ R_C δtilde i = shortestPathKernel G ℓ R_C δtilde i := rfl

/-- Euclidean norm bound on `shortestPathKernelVec`: since `0 ≤ k_τ^{sp}(i) ≤ |V|`,
`‖shortestPathKernelVec‖ ≤ √(|V|) * |V|`. -/
theorem norm_shortestPathKernelVec_le {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ) {δtilde : ℝ} (hδ : 0 < δtilde) :
    ‖shortestPathKernelVec G ℓ R_C δtilde‖ ≤ Real.sqrt (Fintype.card V) * (Fintype.card V : ℝ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : V, (shortestPathKernelVec G ℓ R_C δtilde i) ^ 2
    _ ≤ ∑ _i : V, (Fintype.card V : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [shortestPathKernelVec_apply]
        have h0 : 0 ≤ shortestPathKernel G ℓ R_C δtilde i := by
          rw [shortestPathKernel_apply]
          exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hcard : shortestPathKernel G ℓ R_C δtilde i ≤ (Fintype.card V : ℝ) :=
          (shortestPathKernel_le_card hℓ R_C hδ i).trans
            (mod_cast Finset.card_le_univ (reachableVertices G ℓ R_C i))
        exact pow_le_pow_left₀ h0 hcard 2
    _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ 2 := by simp

end ConnectomeKernelVectors

section ConnectomeOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shuman PSD out-Laplacian continuous linear operator $L_{A\beta}$ built from the intrinsic
proximity connectome `G` with length function `ℓ`, threshold `R_P`, and scale `δ_P`. -/
noncomputable def proximityLaplacianCLM (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P δ_P : ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  psdLaplacianCLM (weightMatrix (proximityWeight G ℓ R_P δ_P))

/-- Definitional unfolding of `proximityLaplacianCLM`. -/
theorem proximityLaplacianCLM_def (G : SimpleGraph V) (ℓ : V → V → ℝ) (R_P δ_P : ℝ) :
    proximityLaplacianCLM G ℓ R_P δ_P =
      psdLaplacianCLM (weightMatrix (proximityWeight G ℓ R_P δ_P)) := rfl

/-- Positive semidefiniteness of `proximityLaplacianCLM` when `ℓ` is symmetric. -/
theorem inner_proximityLaplacianCLM_nonneg (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (R_P δ_P : ℝ) (x : EuclideanSpace ℝ V) :
    0 ≤ ⟪proximityLaplacianCLM G ℓ R_P δ_P x, x⟫ :=
  inner_psdLaplacianCLM_nonneg (weightMatrix_proximityWeight_nonneg G ℓ R_P δ_P)
    (weightMatrix_proximityWeight_isWeightBalanced G hℓ R_P δ_P) x

/-- Grigor'yan NSD out-Laplacian continuous linear operator $L_\tau$ on the cumulative connectome
$\mathcal{G}_{\textsc{c}}$. -/
noncomputable def cumulativeDiffusionCLM (G : SimpleGraph V) (n ℓ : V → V → ℝ) (R_C : ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  nsdLaplacianCLM (weightMatrix (cumulativeWeight G n ℓ R_C))

/-- Definitional unfolding of `cumulativeDiffusionCLM`. -/
theorem cumulativeDiffusionCLM_def (G : SimpleGraph V) (n ℓ : V → V → ℝ) (R_C : ℝ) :
    cumulativeDiffusionCLM G n ℓ R_C =
      nsdLaplacianCLM (weightMatrix (cumulativeWeight G n ℓ R_C)) := rfl

/-- The cumulative NSD out-Laplacian matrix is Metzler whenever fiber counts `n` and lengths `ℓ`
are nonnegative on edges of `G`. -/
theorem isMetzler_cumulativeDiffusionMatrix {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y)
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ) :
    (nsdWeightedLaplacian (weightMatrix (cumulativeWeight G n ℓ R_C))).IsMetzler :=
  isMetzler_nsdWeightedLaplacian fun i j _ ↦
    weightMatrix_nonneg (cumulativeWeight_nonneg hn hℓ R_C) i j

/-- Negative semidefiniteness (dissipativity) of `cumulativeDiffusionCLM` for symmetric edgewise
nonnegative fiber counts `n` and lengths `ℓ`. -/
theorem inner_cumulativeDiffusionCLM_nonpos {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y)
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y)
    (hn_symm : ∀ x y, n x y = n y x) (hℓ_symm : ∀ x y, ℓ x y = ℓ y x)
    (R_C : ℝ) (x : EuclideanSpace ℝ V) :
    ⟪cumulativeDiffusionCLM G n ℓ R_C x, x⟫ ≤ 0 :=
  inner_nsdLaplacianCLM_nonpos
    (fun i j ↦ weightMatrix_nonneg (cumulativeWeight_nonneg hn hℓ R_C) i j)
    (isSymm_weightMatrix_iff.mpr (cumulativeWeight_symm G hn_symm hℓ_symm R_C)).isWeightBalanced x

/-- PSD weighted Laplacian matrix of the fiber-length structural connectome
$\mathcal{G}_{\textsc{l}}$. -/
noncomputable def structuralLaplacianL (G : SimpleGraph V) (ℓ : V → V → ℝ) : Matrix V V ℝ :=
  psdWeightedLaplacian (weightMatrix (structuralWeightL G ℓ))

/-- Definitional unfolding of `structuralLaplacianL`. -/
theorem structuralLaplacianL_def (G : SimpleGraph V) (ℓ : V → V → ℝ) :
    structuralLaplacianL G ℓ = psdWeightedLaplacian (weightMatrix (structuralWeightL G ℓ)) := rfl

/-- Symmetry of `structuralLaplacianL` when `ℓ` is symmetric. -/
theorem isSymm_structuralLaplacianL (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) : (structuralLaplacianL G ℓ).IsSymm :=
  (isSymm_psdWeightedLaplacian_iff _).mpr
    (isSymm_weightMatrix_iff.mpr (structuralWeightL_symm G hℓ))

/-- Hermiticity of `structuralLaplacianL` when `ℓ` is symmetric. -/
theorem isHermitian_structuralLaplacianL (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) : (structuralLaplacianL G ℓ).IsHermitian :=
  (isHermitian_psdWeightedLaplacian_iff _).mpr
    (isSymm_weightMatrix_iff.mpr (structuralWeightL_symm G hℓ))

/-- PSD weighted Laplacian matrix of the fiber-ratio structural connectome
$\mathcal{G}_{\textsc{nl}}$. -/
noncomputable def structuralLaplacianNL (G : SimpleGraph V) (n ℓ : V → V → ℝ) : Matrix V V ℝ :=
  psdWeightedLaplacian (weightMatrix (structuralWeightNL G n ℓ))

/-- Definitional unfolding of `structuralLaplacianNL`. -/
theorem structuralLaplacianNL_def (G : SimpleGraph V) (n ℓ : V → V → ℝ) :
    structuralLaplacianNL G n ℓ = psdWeightedLaplacian (weightMatrix (structuralWeightNL G n ℓ)) :=
  rfl

/-- Symmetry of `structuralLaplacianNL` when `n` and `ℓ` are symmetric. -/
theorem isSymm_structuralLaplacianNL (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) :
    (structuralLaplacianNL G n ℓ).IsSymm :=
  (isSymm_psdWeightedLaplacian_iff _).mpr
    (isSymm_weightMatrix_iff.mpr (structuralWeightNL_symm G hn hℓ))

/-- Hermiticity of `structuralLaplacianNL` when `n` and `ℓ` are symmetric. -/
theorem isHermitian_structuralLaplacianNL (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) :
    (structuralLaplacianNL G n ℓ).IsHermitian :=
  (isHermitian_psdWeightedLaplacian_iff _).mpr
    (isSymm_weightMatrix_iff.mpr (structuralWeightNL_symm G hn hℓ))

/-- Non-cumulative structural NSD diffusion operator $L_\tau$ on the fiber-length connectome
$\mathcal{G}_{\textsc{l}}$. -/
noncomputable def structuralDiffusionCLML (G : SimpleGraph V) (ℓ : V → V → ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  nsdLaplacianCLM (weightMatrix (structuralWeightL G ℓ))

/-- Definitional unfolding of `structuralDiffusionCLML`. -/
theorem structuralDiffusionCLML_def (G : SimpleGraph V) (ℓ : V → V → ℝ) :
    structuralDiffusionCLML G ℓ = nsdLaplacianCLM (weightMatrix (structuralWeightL G ℓ)) := rfl

/-- The fiber-length NSD out-Laplacian matrix is Metzler when `ℓ` is edgewise nonnegative. -/
theorem isMetzler_structuralDiffusionMatrixL {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) :
    (nsdWeightedLaplacian (weightMatrix (structuralWeightL G ℓ))).IsMetzler :=
  isMetzler_nsdWeightedLaplacian fun i j _ ↦
    weightMatrix_nonneg (structuralWeightL_nonneg hℓ) i j

/-- Negative semidefiniteness of `structuralDiffusionCLML` when `ℓ` is symmetric and edgewise
nonnegative. -/
theorem inner_structuralDiffusionCLML_nonpos {G : SimpleGraph V} {ℓ : V → V → ℝ}
    (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (hℓ_symm : ∀ x y, ℓ x y = ℓ y x)
    (x : EuclideanSpace ℝ V) : ⟪structuralDiffusionCLML G ℓ x, x⟫ ≤ 0 :=
  inner_nsdLaplacianCLM_nonpos (fun i j ↦ weightMatrix_nonneg (structuralWeightL_nonneg hℓ) i j)
    (isSymm_weightMatrix_iff.mpr (structuralWeightL_symm G hℓ_symm)).isWeightBalanced x

/-- Non-cumulative structural NSD diffusion operator $L_\tau$ on the fiber-ratio connectome
$\mathcal{G}_{\textsc{nl}}$. -/
noncomputable def structuralDiffusionCLMNL (G : SimpleGraph V) (n ℓ : V → V → ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  nsdLaplacianCLM (weightMatrix (structuralWeightNL G n ℓ))

/-- Definitional unfolding of `structuralDiffusionCLMNL`. -/
theorem structuralDiffusionCLMNL_def (G : SimpleGraph V) (n ℓ : V → V → ℝ) :
    structuralDiffusionCLMNL G n ℓ = nsdLaplacianCLM (weightMatrix (structuralWeightNL G n ℓ)) :=
  rfl

/-- The fiber-ratio NSD out-Laplacian matrix is Metzler when `n` and `ℓ` are edgewise
nonnegative. -/
theorem isMetzler_structuralDiffusionMatrixNL {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y) (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) :
    (nsdWeightedLaplacian (weightMatrix (structuralWeightNL G n ℓ))).IsMetzler :=
  isMetzler_nsdWeightedLaplacian fun i j _ ↦
    weightMatrix_nonneg (structuralWeightNL_nonneg hn hℓ) i j

/-- Negative semidefiniteness of `structuralDiffusionCLMNL` when `n, ℓ` are symmetric and edgewise
nonnegative. -/
theorem inner_structuralDiffusionCLMNL_nonpos {G : SimpleGraph V} {n ℓ : V → V → ℝ}
    (hn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ n x y) (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y)
    (hn_symm : ∀ x y, n x y = n y x) (hℓ_symm : ∀ x y, ℓ x y = ℓ y x) (x : EuclideanSpace ℝ V) :
    ⟪structuralDiffusionCLMNL G n ℓ x, x⟫ ≤ 0 :=
  inner_nsdLaplacianCLM_nonpos
    (fun i j ↦ weightMatrix_nonneg (structuralWeightNL_nonneg hn hℓ) i j)
    (isSymm_weightMatrix_iff.mpr (structuralWeightNL_symm G hn_symm hℓ_symm)).isWeightBalanced x

/-- Canonical orthogonal eigenvector matrix $U_{\textsc{l}}$ of the length-weighted structural
connectome Laplacian. -/
noncomputable def structuralFourierBasisL (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) : Matrix.unitaryGroup V ℝ :=
  standardLaplacianBasis (isHermitian_structuralLaplacianL G hℓ)

/-- Definitional unfolding of `structuralFourierBasisL`. -/
theorem structuralFourierBasisL_def (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) :
    structuralFourierBasisL G hℓ = standardLaplacianBasis (isHermitian_structuralLaplacianL G hℓ) :=
  rfl

/-- Canonical orthogonal eigenvector matrix $U_{\textsc{nl}}$ of the fiber-ratio structural
connectome Laplacian. -/
noncomputable def structuralFourierBasisNL (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) : Matrix.unitaryGroup V ℝ :=
  standardLaplacianBasis (isHermitian_structuralLaplacianNL G hn hℓ)

/-- Definitional unfolding of `structuralFourierBasisNL`. -/
theorem structuralFourierBasisNL_def (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) :
    structuralFourierBasisNL G hn hℓ =
      standardLaplacianBasis (isHermitian_structuralLaplacianNL G hn hℓ) := rfl

/-- `structuralFourierBasisL` diagonalizes `structuralLaplacianL`. -/
theorem isLaplacianEigenbasis_structuralFourierBasisL (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) :
    IsLaplacianEigenbasis (structuralLaplacianL G ℓ) (structuralFourierBasisL G hℓ)
      (isHermitian_structuralLaplacianL G hℓ).eigenvalues :=
  isLaplacianEigenbasis_standardLaplacianBasis _

/-- `structuralFourierBasisNL` diagonalizes `structuralLaplacianNL`. -/
theorem isLaplacianEigenbasis_structuralFourierBasisNL (G : SimpleGraph V) {n ℓ : V → V → ℝ}
    (hn : ∀ x y, n x y = n y x) (hℓ : ∀ x y, ℓ x y = ℓ y x) :
    IsLaplacianEigenbasis (structuralLaplacianNL G n ℓ) (structuralFourierBasisNL G hn hℓ)
      (isHermitian_structuralLaplacianNL G hn hℓ).eigenvalues :=
  isLaplacianEigenbasis_standardLaplacianBasis _

/-- Every eigenbasis `U` of the PSD Laplacian `psdWeightedLaplacian W` with eigenvalues `μ` is
simultaneously an eigenbasis of the NSD Laplacian `nsdWeightedLaplacian W` with eigenvalues `-μ`. -/
theorem isLaplacianEigenbasis_nsd_neg {W : Matrix V V ℝ} {U : Matrix.unitaryGroup V ℝ} {μ : V → ℝ}
    (h : IsLaplacianEigenbasis (psdWeightedLaplacian W) U μ) :
    IsLaplacianEigenbasis (nsdWeightedLaplacian W) U (-μ) := by
  rw [isLaplacianEigenbasis_iff] at h ⊢
  intro m
  rw [nsdWeightedLaplacian_eq_neg_psdWeightedLaplacian, Matrix.neg_mulVec, h m, Pi.neg_apply,
    neg_smul]

/-- Spectral graph convolution with kernel `k` in `structuralFourierBasisL` commutes with the
structural Laplacian linear map `Matrix.toEuclideanLin (structuralLaplacianL G ℓ)`. -/
theorem structuralLaplacianL_graphConv_comm (G : SimpleGraph V) {ℓ : V → V → ℝ}
    (hℓ : ∀ x y, ℓ x y = ℓ y x) (k w : EuclideanSpace ℝ V) :
    Matrix.toEuclideanLin (structuralLaplacianL G ℓ)
        (graphConv (structuralFourierBasisL G hℓ) k w) =
      graphConv (structuralFourierBasisL G hℓ) k
        (Matrix.toEuclideanLin (structuralLaplacianL G ℓ) w) :=
  toEuclideanLin_graphConv_comm (isLaplacianEigenbasis_structuralFourierBasisL G hℓ) k w

/-- Cumulative spectral graph convolution operator `K[w] = U (k_τ^ ⊙ w^)`. -/
noncomputable def cumulativeConvCLM (U : Matrix.unitaryGroup V ℝ) (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δ_K : ℝ) : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  graphConvCLM U (cumulativeKernelVec G ℓ R_C δ_K)

/-- Definitional unfolding of `cumulativeConvCLM`. -/
theorem cumulativeConvCLM_def (U : Matrix.unitaryGroup V ℝ) (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δ_K : ℝ) :
    cumulativeConvCLM U G ℓ R_C δ_K = graphConvCLM U (cumulativeKernelVec G ℓ R_C δ_K) := rfl

/-- $\ell^2$ operator-norm bound `‖cumulativeConvCLM U G ℓ R_C δ_K‖ ≤ √(|V|)` for `0 < δ_K`. -/
theorem norm_cumulativeConvCLM_le (U : Matrix.unitaryGroup V ℝ) (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C : ℝ) {δ_K : ℝ} (hδ : 0 < δ_K) :
    ‖cumulativeConvCLM U G ℓ R_C δ_K‖ ≤ Real.sqrt (Fintype.card V) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦ ?_
  rw [cumulativeConvCLM_def, graphConvCLM_apply]
  exact (norm_graphConv_le U (cumulativeKernelVec G ℓ R_C δ_K) w).trans
    (mul_le_mul_of_nonneg_right (norm_cumulativeKernelVec_le G ℓ R_C hδ) (norm_nonneg w))

/-- Non-cumulative spectral graph convolution operator built from the shortest-path kernel
$k_\tau^{\textsc{sp}}$. -/
noncomputable def shortestPathConvCLM (U : Matrix.unitaryGroup V ℝ) (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δtilde : ℝ) : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  graphConvCLM U (shortestPathKernelVec G ℓ R_C δtilde)

/-- Definitional unfolding of `shortestPathConvCLM`. -/
theorem shortestPathConvCLM_def (U : Matrix.unitaryGroup V ℝ) (G : SimpleGraph V)
    (ℓ : V → V → ℝ) (R_C δtilde : ℝ) :
    shortestPathConvCLM U G ℓ R_C δtilde = graphConvCLM U (shortestPathKernelVec G ℓ R_C δtilde) :=
  rfl

/-- $\ell^2$ operator-norm bound `‖shortestPathConvCLM U G ℓ R_C δtilde‖ ≤ √(|V|) * |V|` when
`ℓ` is edgewise nonnegative and `0 < δtilde`. -/
theorem norm_shortestPathConvCLM_le (U : Matrix.unitaryGroup V ℝ) {G : SimpleGraph V}
    {ℓ : V → V → ℝ} (hℓ : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ ℓ x y) (R_C : ℝ)
    {δtilde : ℝ} (hδ : 0 < δtilde) :
    ‖shortestPathConvCLM U G ℓ R_C δtilde‖ ≤ Real.sqrt (Fintype.card V) * (Fintype.card V : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) fun w ↦ ?_
  rw [shortestPathConvCLM_def, graphConvCLM_apply]
  exact (norm_graphConv_le U (shortestPathKernelVec G ℓ R_C δtilde) w).trans
    (mul_le_mul_of_nonneg_right (norm_shortestPathKernelVec_le hℓ R_C hδ) (norm_nonneg w))

end ConnectomeOperators

/-! ### 3. Steady States, `[0, 500]` Trajectory Witnesses, and Erratum 1 ODE Witness -/

section SteadyStatesAndWitnesses

/-- Any spatially constant vector `constVec c` lies in the kernel of `psdLaplacianCLM W`. -/
theorem psdLaplacianCLM_constVec {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (c : ℝ) : psdLaplacianCLM W (constVec c) = 0 := by
  ext i
  rw [psdLaplacianCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, psdWeightedLaplacian_def]
  change (W.outLaplacian *ᵥ (fun _ ↦ c)) i = 0
  rw [Matrix.outLaplacian_mulVec_const, Pi.zero_apply]

/-- A triple `(a₁, a₂, a₃)` solving the scalar $A\beta$ steady-state equations determines a
spatially uniform constant solution of the $A\beta$ subsystem for any Laplacian annihilating
constant vectors. -/
theorem isAbetaSolutionOn_constVec {V : Type*}
    (p : SpreadingRates) (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (hL1 : L_ab (constVec 1) = 0) (a b a₁ a₂ a₃ : ℝ)
    (heq1 : p.cu1 - p.alpha * (a₁ * (a₁ + a₂ + a₃)) - p.sigma1 * a₁ = 0)
    (heq2 : p.alpha / 2 * (a₁ * a₁) - p.alpha * (a₂ * (a₁ + a₂ + a₃)) - p.sigma2 * a₂ = 0)
    (heq3 : p.alpha / 2 * (2 * (a₁ * a₂) + 2 * (a₁ * a₃) + a₂ * a₂ + 2 * (a₂ * a₃)) -
      p.sigma3 * a₃ = 0) :
    IsAbetaSolutionOn p L_ab a b (fun _ ↦ constVec a₁) (fun _ ↦ constVec a₂)
      (fun _ ↦ constVec a₃) := by
  have hLc (c : ℝ) : L_ab (constVec c) = 0 := by
    have hsm : constVec (V := V) c = c • constVec 1 := by ext i; simp
    rw [hsm, map_smul, hL1, smul_zero]
  have hr1 : abetaRhs1 p L_ab (constVec (V := V) a₁) (constVec a₂) (constVec a₃) = 0 := by
    ext i
    have hLi : L_ab (constVec (V := V) a₁) i = 0 := by rw [hLc a₁, PiLp.zero_apply]
    rw [abetaRhs1_apply, hLi, mul_zero, neg_zero, zero_add, constVec_apply, constVec_apply,
      constVec_apply, heq1, mul_zero, PiLp.zero_apply]
  have hr2 : abetaRhs2 p L_ab (constVec (V := V) a₁) (constVec a₂) (constVec a₃) = 0 := by
    ext i
    have hLi : L_ab (constVec (V := V) a₂) i = 0 := by rw [hLc a₂, PiLp.zero_apply]
    rw [abetaRhs2_apply, hLi, mul_zero, neg_zero, zero_add, constVec_apply, constVec_apply,
      constVec_apply, heq2, mul_zero, PiLp.zero_apply]
  have hr3 : abetaRhs3 p (constVec (V := V) a₁) (constVec a₂) (constVec a₃) = 0 := by
    ext i
    rw [abetaRhs3_apply, constVec_apply, constVec_apply, constVec_apply, heq3, mul_zero,
      PiLp.zero_apply]
  refine (isAbetaSolutionOn_iff p L_ab a b _ _ _).mpr ⟨continuousOn_const, continuousOn_const,
    continuousOn_const, fun t _ ↦
      ⟨by simpa only [hr1, zero_apply] using
        (hasFDerivAt_const (constVec (V := V) a₁) t).hasDerivAt,
       by simpa only [hr2, zero_apply] using
        (hasFDerivAt_const (constVec (V := V) a₂) t).hasDerivAt,
       by simpa only [hr3, zero_apply] using
        (hasFDerivAt_const (constVec (V := V) a₃) t).hasDerivAt⟩⟩

/-- **Existence of a strictly positive spatially uniform $A\beta$ steady state above the
$\tau$-synergy threshold `U_w`**: under `stdSpreadingRates eps gamma3 cw` with `0 < eps` on any
finite graph `W_ab`, there exist scalars `a₁ ∈ (7/20, 11/31)`, `a₂ > U_w`, and `a₃ > 0` forming a
spatially constant steady state of the $A\beta$ subsystem on any interval `[a, b]` satisfying both
`IsAbetaSolutionOn` and the literal fast-timescale steady equation `HasDerivAt (fun _ ↦ eps •
constVec a₁) ... t`, with mass density strictly below `p.cu1 / p.sigmaMin`. -/
theorem exists_positive_uniform_abeta_eqm_std {V : Type*} [Fintype V] [DecidableEq V]
    (W_ab : Matrix V V ℝ) (a b : ℝ) {eps : ℝ} (heps : 0 < eps) (gamma3 cw : ℝ) :
    let p := stdSpreadingRates eps gamma3 cw
    ∃ a₁ a₂ a₃ : ℝ,
      7 / 20 < a₁ ∧ a₁ < 11 / 31 ∧ 0 < a₁ ∧ p.uw < a₂ ∧ 0 < a₃ ∧
        a₁ + a₂ + a₃ < p.cu1 / p.sigmaMin ∧
        IsAbetaSolutionOn p (psdLaplacianCLM W_ab) a b
          (fun _ ↦ constVec a₁) (fun _ ↦ constVec a₂) (fun _ ↦ constVec a₃) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt (fun _ ↦ eps • constVec (V := V) a₁)
            (eps • abetaRhs1 p (psdLaplacianCLM W_ab) (constVec a₁) (constVec a₂) (constVec a₃))
            t := by
  intro p
  let P : ℝ → ℝ := fun s ↦ 3 * s - 1 - s * (s + s ^ 3) ^ 2
  have hP_cont : ContinuousOn P (Icc (7 / 20 : ℝ) (11 / 31)) := by
    dsimp [P]; fun_prop
  have hP_lo : P (7 / 20 : ℝ) < 0 := by dsimp [P]; norm_num
  have hP_hi : (0 : ℝ) < P (11 / 31 : ℝ) := by dsimp [P]; norm_num
  have hzero_mem : (0 : ℝ) ∈ Icc (P (7 / 20)) (P (11 / 31)) := ⟨hP_lo.le, hP_hi.le⟩
  obtain ⟨s, hs_mem, hs_root⟩ :=
    intermediate_value_Icc (by norm_num : (7 / 20 : ℝ) ≤ 11 / 31) hP_cont hzero_mem
  have hs_gt : 7 / 20 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by linarith [h ▸ hs_root]
  have hs_lt : s < 11 / 31 := lt_of_le_of_ne hs_mem.2 fun h ↦ by linarith [h ▸ hs_root]
  have hs_pos : 0 < s := by linarith
  let T : ℝ := 1 / (2 * s) - 1
  let a₁ : ℝ := s
  let a₂ : ℝ := s ^ 3
  let a₃ : ℝ := T - a₁ - a₂
  have hsum_eq : a₁ + a₂ + a₃ = T := by dsimp [a₁, a₂, a₃]; ring
  have hT_gt : (9 : ℝ) / 22 < T := by
    dsimp [T]
    have h2s_pos : 0 < 2 * s := by linarith
    have h2s_lt : 2 * s < 22 / 31 := by linarith
    have hinv : (31 : ℝ) / 22 < 1 / (2 * s) := by
      rw [lt_div_iff₀ h2s_pos]
      nlinarith
    linarith
  have ha12_lt : a₁ + a₂ < 4 / 10 := by
    dsimp [a₁, a₂]
    have hcu : s ^ 3 < (11 / 31 : ℝ) ^ 3 := pow_lt_pow_left₀ hs_lt hs_pos.le (by norm_num)
    nlinarith
  have ha3_pos : 0 < a₃ := by
    dsimp [a₃]
    linarith
  have ha2_gt_uw : p.uw < a₂ := by
    have hcu : (7 / 20 : ℝ) ^ 3 < s ^ 3 := pow_lt_pow_left₀ hs_gt (by norm_num) (by norm_num)
    have huw : p.uw = 1 / 100 := stdSpreadingRates_uw eps gamma3 cw
    rw [huw]
    dsimp [a₂]
    linarith
  have hmass_lt : a₁ + a₂ + a₃ < p.cu1 / p.sigmaMin := by
    rw [hsum_eq, stdSpreadingRates_cu1, stdSpreadingRates_sigmaMin]
    have hT_lt : T < 1 / 2 := by
      dsimp [T]
      have h1 : 1 / (2 * s) < 1 / (7 / 10 : ℝ) := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    norm_num at hT_lt ⊢
    exact hT_lt
  have heq1 : p.cu1 - p.alpha * (a₁ * (a₁ + a₂ + a₃)) - p.sigma1 * a₁ = 0 := by
    rw [hsum_eq, stdSpreadingRates_cu1, stdSpreadingRates_alpha, stdSpreadingRates_sigma1]
    dsimp [a₁, T]
    field_simp [hs_pos.ne']
    ring
  have heq2 : p.alpha / 2 * (a₁ * a₁) - p.alpha * (a₂ * (a₁ + a₂ + a₃)) - p.sigma2 * a₂ = 0 := by
    rw [hsum_eq, stdSpreadingRates_alpha, stdSpreadingRates_sigma2]
    dsimp [a₁, a₂, T]
    field_simp [hs_pos.ne']
    ring
  have hP_val : 3 * s - 1 - s * (s + s ^ 3) ^ 2 = 0 := hs_root
  have htotal_eq : p.cu1 - (p.alpha / 2) * (a₁ + a₂) ^ 2 -
      (p.sigma1 * a₁ + p.sigma2 * a₂ + p.sigma3 * a₃) = 0 := by
    rw [stdSpreadingRates_cu1, stdSpreadingRates_alpha, stdSpreadingRates_sigma1,
      stdSpreadingRates_sigma2, stdSpreadingRates_sigma3]
    have hlin : (1 / 10 : ℝ) * a₁ + (1 / 10 : ℝ) * a₂ + (1 / 10 : ℝ) * a₃ =
        (1 / 10 : ℝ) * T := by rw [← hsum_eq]; ring
    rw [hlin]
    dsimp [a₁, a₂, T]
    have hsne : s ≠ 0 := hs_pos.ne'
    calc (1 / 20 : ℝ) - (1 / 10 : ℝ) / 2 * (s + s ^ 3) ^ 2 - (1 / 10 : ℝ) * (1 / (2 * s) - 1)
      _ = (3 * s - 1 - s * (s + s ^ 3) ^ 2) / (20 * s) := by
          field_simp [hsne]; ring
      _ = 0 := by rw [hP_val, zero_div]
  have heq3 : p.alpha / 2 * (2 * (a₁ * a₂) + 2 * (a₁ * a₃) + a₂ * a₂ + 2 * (a₂ * a₃)) -
      p.sigma3 * a₃ = 0 := by
    have had : (-(p.alpha * (a₁ * (a₁ + a₂ + a₃)))) +
        (p.alpha / 2 * (a₁ * a₁) - p.alpha * (a₂ * (a₁ + a₂ + a₃))) +
        (p.alpha / 2 * (2 * (a₁ * a₂) + 2 * (a₁ * a₃) + a₂ * a₂ + 2 * (a₂ * a₃))) =
        -(p.alpha / 2) * (a₁ + a₂) ^ 2 := by ring
    linarith
  have hsol := isAbetaSolutionOn_constVec p (psdLaplacianCLM W_ab) (psdLaplacianCLM_constVec W_ab 1)
    a b a₁ a₂ a₃ heq1 heq2 heq3
  refine ⟨a₁, a₂, a₃, hs_gt, hs_lt, hs_pos, ha2_gt_uw, ha3_pos, hmass_lt, hsol, fun t ht ↦ ?_⟩
  have hd := (hsol.2.2.2 t ht).1
  exact (hasDerivAt_smul_abeta_iff heps.ne').mpr (by rw [inv_smul_smul₀ heps.ne']; exact hd)

private theorem exists_tau_ne_zero_of_entorhinalSource {V : Type*} [Finite V] [DecidableEq V]
    {p : SpreadingRates} (hcw : 0 ≤ p.cw)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) {a b : ℝ} (hab : a < b)
    {u₂ w : ℝ → EuclideanSpace ℝ V} (v₀ : V)
    (hw_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt w (tauRhs p K (fun _ ↦ entorhinalSource {v₀}) t (u₂ t) (w t)) t) :
    ∃ t ∈ Ioo a b, w t ≠ 0 := by
  have := Fintype.ofFinite V
  by_contra! hzero
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have h_ev : w =ᶠ[𝓝 t₀] fun _ ↦ (0 : EuclideanSpace ℝ V) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht₀.1 ht₀.2) fun s hs ↦ hzero s hs
  have hd0 : HasDerivAt w 0 t₀ := (hasDerivAt_const t₀ 0).congr_of_eventuallyEq h_ev
  have huniq : tauRhs p K (fun _ ↦ entorhinalSource {v₀}) t₀ (u₂ t₀) (w t₀) = 0 :=
    (hw_deriv t₀ ht₀).unique hd0
  have hcoord := congrArg (fun x : EuclideanSpace ℝ V ↦ x v₀) huniq
  simp only [hzero t₀ ht₀, map_zero, tauRhs_apply, PiLp.zero_apply, mul_zero, zero_add,
    sub_zero, entorhinalSource_apply, Finset.mem_singleton_self, ↓reduceIte] at hcoord
  have hsyn : 0 ≤ p.cw * max (u₂ t₀ v₀ - p.uw) 0 := mul_nonneg hcw (le_max_right _ _)
  linarith

private lemma gronwallBound_nonneg {δ K ε x : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hx : 0 ≤ x) : 0 ≤ gronwallBound δ K ε x := by
  rw [gronwallBound]
  split_ifs with hK0
  · positivity
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp : 1 ≤ Real.exp (K * x) := Real.one_le_exp (mul_nonneg hK hx)
    exact add_nonneg (mul_nonneg hδ (Real.exp_pos _).le)
      (mul_nonneg (div_nonneg hε hK_pos.le) (sub_nonneg.mpr hexp))

private lemma gronwallBound_le_of_K_le {δ K₁ K₂ ε x : ℝ} (hδ : 0 ≤ δ) (hK₁ : 0 ≤ K₁)
    (hK : K₁ ≤ K₂) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound δ K₁ ε x ≤ gronwallBound δ K₂ ε x := by
  let f : ℝ → ℝ := gronwallBound δ K₁ ε
  have hf_cont : ContinuousOn f (Icc 0 x) := by
    by_cases h0 : K₁ = 0
    · simpa only [f, gronwallBound_K0, h0] using
        (by fun_prop : Continuous fun y ↦ δ + ε * y).continuousOn
    · simpa only [f, gronwallBound_of_K_ne_0 h0] using
        (by fun_prop : Continuous fun y ↦ δ * Real.exp (K₁ * y) +
          ε / K₁ * (Real.exp (K₁ * y) - 1)).continuousOn
  have hle := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun y ↦ K₁ * f y + ε)
    (δ := δ) (K := K₂) (ε := ε) (a := 0) (b := x) hf_cont
    (fun y _ r hr ↦ (hasDerivAt_gronwallBound δ K₁ ε y).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [f, gronwallBound_x0])
    (fun y hy ↦ by
      have hy_nn : 0 ≤ f y := gronwallBound_nonneg hδ hK₁ hε hy.1
      nlinarith)
    x ⟨hx, le_rfl⟩
  simpa only [f, sub_zero] using hle

/-- **Intended-domain `[0, 500]` cumulative-diffusion benchmark witness on `path3Graph`**: for any
`0 < eps` and nonnegative `(γ₃, C_w)` (covering the exact-match parameters `(0.002, 1.58)`), the
coupled spreading system with standard rates, proximity $A\beta$ Laplacian, cumulative NSD $\tau$
diffusion, entorhinal source at node `0`, and zero initial data has a unique solution on
`[stdInitialTime, stdFinalTime]`, nonnegative in **all four** compartments, obeying the exact $L^1$
$A\beta$ mass bound, and attaining a strictly nontrivial $\tau$ state. -/
theorem stdBenchmarkDiffusion_path3 {eps gamma3 cw : ℝ} (heps : 0 < eps)
    (hg3 : 0 ≤ gamma3) (hcw : 0 ≤ cw) :
    let p := stdSpreadingRates eps gamma3 cw
    let L_ab := proximityLaplacianCLM path3Graph path3Length stdProximityRadius stdProximityScale
    let K := cumulativeDiffusionCLM path3Graph path3Fibers path3Length stdCumulativeRadius
    let sw : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ entorhinalSource ({0} : Finset (Fin 3))
    ∃ u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSpreadingSolutionOn p L_ab K sw stdInitialTime stdFinalTime u₁ u₂ u₃ w ∧
      u₁ stdInitialTime = 0 ∧ u₂ stdInitialTime = 0 ∧ u₃ stdInitialTime = 0 ∧
      w stdInitialTime = 0 ∧
      (∀ t ∈ Icc stdInitialTime stdFinalTime, ∀ i : Fin 3,
        0 ≤ u₁ t i ∧ 0 ≤ u₂ t i ∧ 0 ≤ u₃ t i ∧ 0 ≤ w t i) ∧
      (∀ t ∈ Icc stdInitialTime stdFinalTime,
        totalAbetaMass (u₁ t) (u₂ t) (u₃ t) ≤
          (Fintype.card (Fin 3) : ℝ) * p.cu1 / p.sigmaMin) ∧
      (∃ t ∈ Ioo stdInitialTime stdFinalTime, w t ≠ 0) ∧
      (∀ v₁ v₂ v₃ z : ℝ → EuclideanSpace ℝ (Fin 3),
        IsSpreadingSolutionOn p L_ab K sw stdInitialTime stdFinalTime v₁ v₂ v₃ z →
        v₁ stdInitialTime = 0 → v₂ stdInitialTime = 0 → v₃ stdInitialTime = 0 →
        z stdInitialTime = 0 →
        EqOn v₁ u₁ (Icc stdInitialTime stdFinalTime) ∧
          EqOn v₂ u₂ (Icc stdInitialTime stdFinalTime) ∧
          EqOn v₃ u₃ (Icc stdInitialTime stdFinalTime) ∧
          EqOn z w (Icc stdInitialTime stdFinalTime)) := by
  intro p L_ab K sw
  have hp_adm : p.IsAdmissible :=
    (stdSpreadingRates_isAdmissible_iff eps gamma3 cw).mpr ⟨heps, hg3, hcw⟩
  let W_ab := weightMatrix (proximityWeight path3Graph path3Length
    stdProximityRadius stdProximityScale)
  have hWab_nn : ∀ i j, i ≠ j → 0 ≤ W_ab i j := fun i j _ ↦
    weightMatrix_proximityWeight_nonneg path3Graph path3Length
      stdProximityRadius stdProximityScale i j
  have hWab_bal : W_ab.IsWeightBalanced :=
    weightMatrix_proximityWeight_isWeightBalanced path3Graph path3Length_symm
      stdProximityRadius stdProximityScale
  have hL_eq : L_ab = psdLaplacianCLM W_ab := rfl
  obtain ⟨u₁, u₂, u₃, w, hsol, hu10, hu20, hu30, hw0, hu_nn, hu_mass, huniq⟩ :=
    existsUnique_spreading_sol_on_Icc hp_adm hWab_nn hWab_bal K stdInitialTime_le_stdFinalTime
      (continuousOn_const : ContinuousOn sw _) 0 0 0 0
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hWtau_nn : ∀ i j : Fin 3, i ≠ j →
      0 ≤ weightMatrix (cumulativeWeight path3Graph path3Fibers path3Length stdCumulativeRadius)
        i j := fun i j _ ↦
    weightMatrix_nonneg (cumulativeWeight_nonneg (fun _ _ h ↦ (path3Fibers_pos_of_adj h).le)
      (fun _ _ h ↦ (path3Length_pos_of_adj h).le) stdCumulativeRadius) i j
  have hw_nn : ∀ t ∈ Icc stdInitialTime stdFinalTime, ∀ i : Fin 3, 0 ≤ w t i :=
    tau_nonneg_of_nsdLaplacian (p := p) hg3 hcw hWtau_nn hsol.2.1 hsol.2.2
      (fun i ↦ by rw [hw0, PiLp.zero_apply])
      (fun t _ i ↦ entorhinalSource_nonneg _ i)
  refine ⟨u₁, u₂, u₃, w, hL_eq ▸ hsol, hu10, hu20, hu30, hw0,
    fun t ht i ↦ ⟨(hu_nn t ht i).1, (hu_nn t ht i).2.1, (hu_nn t ht i).2.2, hw_nn t ht i⟩,
    fun t ht ↦ ?_,
    exists_tau_ne_zero_of_entorhinalSource (p := p) hcw K stdInitialTime_lt_stdFinalTime 0 hsol.2.2,
    fun v₁ v₂ v₃ z hz hv1 hv2 hv3 hza ↦ huniq v₁ v₂ v₃ z (hL_eq ▸ hz) hv1 hv2 hv3 hza⟩
  have hmass0 : totalAbetaMass (0 : EuclideanSpace ℝ (Fin 3)) 0 0 = 0 := by
    rw [totalAbetaMass_def]; simp
  have hnonneg_eq : 0 ≤ (Fintype.card (Fin 3) : ℝ) * p.cu1 / p.sigmaMin := by
    rw [stdSpreadingRates_cu1, stdSpreadingRates_sigmaMin]; norm_num
  simpa only [hmass0, max_eq_right hnonneg_eq] using hu_mass t ht

/-- **Intended-domain `[0, 500]` spectral-convolution benchmark witness on `path3Graph`**: for any
orthogonal matrix `U : Matrix.unitaryGroup (Fin 3) ℝ` (in particular both
`structuralFourierBasisL` and `structuralFourierBasisNL`), any `0 < eps`, and nonnegative
`(γ₃, C_w)` (covering both the six-ROI exact-match parameters `(0.002, 1.58)` and ten-ROI
exact-match parameters `(0.009, 50)`), the coupled spreading system with `cumulativeConvCLM` admits
a unique global nontrivial solution on `[0, 500]` satisfying the explicit $\ell^2$ Grönwall bound
with spectral infinity norm bounded by `√3`. -/
theorem stdBenchmarkConv_path3 (U : Matrix.unitaryGroup (Fin 3) ℝ)
    {eps gamma3 cw : ℝ} (heps : 0 < eps) (hg3 : 0 ≤ gamma3) (hcw : 0 ≤ cw) :
    let p := stdSpreadingRates eps gamma3 cw
    let L_ab := proximityLaplacianCLM path3Graph path3Length stdProximityRadius stdProximityScale
    let K := cumulativeConvCLM U path3Graph path3Length stdCumulativeRadius stdKernelScale
    let sw : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ entorhinalSource ({0} : Finset (Fin 3))
    ∃ u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSpreadingSolutionOn p L_ab K sw stdInitialTime stdFinalTime u₁ u₂ u₃ w ∧
      u₁ stdInitialTime = 0 ∧ u₂ stdInitialTime = 0 ∧ u₃ stdInitialTime = 0 ∧
      w stdInitialTime = 0 ∧
      (∀ t ∈ Icc stdInitialTime stdFinalTime, ∀ i : Fin 3,
        0 ≤ u₁ t i ∧ 0 ≤ u₂ t i ∧ 0 ≤ u₃ t i) ∧
      (∃ t ∈ Ioo stdInitialTime stdFinalTime, w t ≠ 0) ∧
      (∀ t ∈ Icc stdInitialTime stdFinalTime,
        ‖w t‖ ≤ gronwallBound 0 (|p.gamma3| * Real.sqrt 3 + |p.sigma4|)
          (p.cw * ((3 : ℝ) * p.cu1 / p.sigmaMin) + 1) (t - stdInitialTime)) ∧
      (∀ v₁ v₂ v₃ z : ℝ → EuclideanSpace ℝ (Fin 3),
        IsSpreadingSolutionOn p L_ab K sw stdInitialTime stdFinalTime v₁ v₂ v₃ z →
        v₁ stdInitialTime = 0 → v₂ stdInitialTime = 0 → v₃ stdInitialTime = 0 →
        z stdInitialTime = 0 →
        EqOn v₁ u₁ (Icc stdInitialTime stdFinalTime) ∧
          EqOn v₂ u₂ (Icc stdInitialTime stdFinalTime) ∧
          EqOn v₃ u₃ (Icc stdInitialTime stdFinalTime) ∧
          EqOn z w (Icc stdInitialTime stdFinalTime)) := by
  intro p L_ab K sw
  have hp_adm : p.IsAdmissible :=
    (stdSpreadingRates_isAdmissible_iff eps gamma3 cw).mpr ⟨heps, hg3, hcw⟩
  let W_ab := weightMatrix (proximityWeight path3Graph path3Length
    stdProximityRadius stdProximityScale)
  have hWab_nn : ∀ i j, i ≠ j → 0 ≤ W_ab i j := fun i j _ ↦
    weightMatrix_proximityWeight_nonneg path3Graph path3Length
      stdProximityRadius stdProximityScale i j
  have hWab_bal : W_ab.IsWeightBalanced :=
    weightMatrix_proximityWeight_isWeightBalanced path3Graph path3Length_symm
      stdProximityRadius stdProximityScale
  have hL_eq : L_ab = psdLaplacianCLM W_ab := rfl
  obtain ⟨u₁, u₂, u₃, w, hsol, hu10, hu20, hu30, hw0, hu_nn, hu_mass, huniq⟩ :=
    existsUnique_spreading_sol_on_Icc hp_adm hWab_nn hWab_bal K stdInitialTime_le_stdFinalTime
      (continuousOn_const : ContinuousOn sw _) 0 0 0 0
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  let M : ℝ := (3 : ℝ) * p.cu1 / p.sigmaMin
  have hM_nn : 0 ≤ M := by
    dsimp [M]; rw [stdSpreadingRates_cu1, stdSpreadingRates_sigmaMin]; norm_num
  have hcw_p : 0 ≤ p.cw := hcw
  have hF : ∀ t ∈ Ioo stdInitialTime stdFinalTime,
      ‖p.cw • posPartVec (u₂ t - constVec p.uw) + sw t‖ ≤ p.cw * M + 1 := fun t ht ↦ by
    have ht' := Ioo_subset_Icc_self ht
    let z : EuclideanSpace ℝ (Fin 3) := posPartVec (u₂ t - constVec p.uw)
    have huw_nn : 0 ≤ p.uw := by rw [stdSpreadingRates_uw]; norm_num
    have hz_nn : ∀ i : Fin 3, 0 ≤ z i := fun i ↦ posPartVec_nonneg _ i
    have hz_le_u2 : ∀ i : Fin 3, z i ≤ u₂ t i := fun i ↦ by
      rw [posPartVec_apply, PiLp.sub_apply, constVec_apply]
      exact max_le (by linarith) (hu_nn t ht' i).2.1
    have hsum_z_le : ∑ i : Fin 3, z i ≤ M := by
      have hmass0 : totalAbetaMass (0 : EuclideanSpace ℝ (Fin 3)) 0 0 = 0 := by
        rw [totalAbetaMass_def]; simp
      have hm_t := hu_mass t ht'
      rw [hmass0, max_eq_right (by simpa [Fintype.card_fin] using hM_nn)] at hm_t
      calc ∑ i : Fin 3, z i
        _ ≤ ∑ i : Fin 3, (u₁ t i + u₂ t i + u₃ t i) :=
            Finset.sum_le_sum fun i _ ↦ by
              linarith [hz_le_u2 i, (hu_nn t ht' i).1, (hu_nn t ht' i).2.2]
        _ = totalAbetaMass (u₁ t) (u₂ t) (u₃ t) := (totalAbetaMass_def _ _ _).symm
        _ ≤ M := hm_t
    have hu2_norm : ‖z‖ ≤ M := by
      rw [← sq_le_sq₀ (norm_nonneg _) hM_nn, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hsum_z_3 : z 0 + z 1 + z 2 ≤ M := by simpa [Fin.sum_univ_three] using hsum_z_le
      have hz0 := hz_nn 0
      have hz1 := hz_nn 1
      have hz2 := hz_nn 2
      have hsq_le : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ (z 0 + z 1 + z 2) ^ 2 := by nlinarith
      exact hsq_le.trans (pow_le_pow_left₀ (by linarith) hsum_z_3 2)
    have hsw_norm : ‖sw t‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      simp [sw]
    have hpcw : p.cw = |p.cw| := (abs_of_nonneg hcw_p).symm
    calc ‖p.cw • z + sw t‖
      _ ≤ ‖p.cw • z‖ + ‖sw t‖ := norm_add_le _ _
      _ = |p.cw| * ‖z‖ + 1 := by rw [norm_smul, Real.norm_eq_abs, hsw_norm]
      _ ≤ p.cw * M + 1 := by
          rw [← hpcw]
          exact add_le_add (mul_le_mul_of_nonneg_left hu2_norm hcw_p) le_rfl
  let k : EuclideanSpace ℝ (Fin 3) :=
    cumulativeKernelVec path3Graph path3Length stdCumulativeRadius stdKernelScale
  let specSup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun m : Fin 3 ↦ |graphFourier U k m|
  have hspec_nn : 0 ≤ specSup := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun m : Fin 3 ↦ |graphFourier U k m|) (Finset.mem_univ (0 : Fin 3)))
  have hspec_le : specSup ≤ Real.sqrt 3 := by
    have hsup_norm : specSup ≤ ‖graphFourier U k‖ :=
      Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ by
        have hm_sq : |graphFourier U k m| ^ 2 ≤ ‖graphFourier U k‖ ^ 2 := by
          rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hm_sq
    have hk_le : ‖k‖ ≤ Real.sqrt 3 := by
      simpa only [k, Fintype.card_fin, Nat.cast_ofNat] using
        norm_cumulativeKernelVec_le path3Graph path3Length stdCumulativeRadius stdKernelScale_pos
    exact hsup_norm.trans ((norm_graphFourier U k).symm ▸ hk_le)
  have hK_eq : K = graphConvCLM U k := rfl
  have hgr := norm_tau_sol_le_of_graphConv p U k hsol.2.1 (hK_eq ▸ hsol.2.2) hF
  refine ⟨u₁, u₂, u₃, w, hL_eq ▸ hsol, hu10, hu20, hu30, hw0, hu_nn,
    exists_tau_ne_zero_of_entorhinalSource (p := p) hcw_p K stdInitialTime_lt_stdFinalTime 0
      hsol.2.2,
    fun t ht ↦ ?_,
    fun v₁ v₂ v₃ z hz hv1 hv2 hv3 hza ↦ huniq v₁ v₂ v₃ z (hL_eq ▸ hz) hv1 hv2 hv3 hza⟩
  have hgr_t : ‖w t‖ ≤ gronwallBound 0 (|p.gamma3| * specSup + |p.sigma4|) (p.cw * M + 1)
      (t - stdInitialTime) := by
    dsimp only [specSup]
    simpa only [hw0, norm_zero] using hgr t ht
  exact hgr_t.trans <| gronwallBound_le_of_K_le le_rfl
    (add_nonneg (mul_nonneg (abs_nonneg _) hspec_nn) (abs_nonneg _))
    (by gcongr) (add_nonneg (mul_nonneg hcw_p hM_nn) zero_le_one) (sub_nonneg.mpr ht.1)

/-- Connectome-instantiated $\tau$ spreading operator on `path3Graph` indexed by `(op, conn)`. -/
noncomputable def path3TauOp (op : OperatorKind) (conn : ConnectomeChoice) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  match op, conn with
  | .diffusion, .cumulative =>
    cumulativeDiffusionCLM path3Graph path3Fibers path3Length stdCumulativeRadius
  | .diffusion, .length =>
    structuralDiffusionCLML path3Graph path3Length
  | .diffusion, .numberOverLength =>
    structuralDiffusionCLMNL path3Graph path3Fibers path3Length
  | .cumulativeConvolution, .length =>
    cumulativeConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
      path3Graph path3Length stdCumulativeRadius stdKernelScale
  | .cumulativeConvolution, .numberOverLength =>
    cumulativeConvCLM (structuralFourierBasisNL path3Graph path3Fibers_symm path3Length_symm)
      path3Graph path3Length stdCumulativeRadius stdKernelScale
  | .cumulativeConvolution, .cumulative =>
    cumulativeConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
      path3Graph path3Length stdCumulativeRadius stdKernelScale
  | .shortestPathConvolution, .length =>
    shortestPathConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
      path3Graph path3Length stdCumulativeRadius stdSPKernelScale
  | .shortestPathConvolution, .numberOverLength =>
    shortestPathConvCLM (structuralFourierBasisNL path3Graph path3Fibers_symm path3Length_symm)
      path3Graph path3Length stdCumulativeRadius stdSPKernelScale
  | .shortestPathConvolution, .cumulative =>
    shortestPathConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
      path3Graph path3Length stdCumulativeRadius stdSPKernelScale

/-- Definitional unfolding of `path3TauOp`. -/
theorem path3TauOp_def (op : OperatorKind) (conn : ConnectomeChoice) :
    path3TauOp op conn = match op, conn with
      | .diffusion, .cumulative =>
        cumulativeDiffusionCLM path3Graph path3Fibers path3Length stdCumulativeRadius
      | .diffusion, .length =>
        structuralDiffusionCLML path3Graph path3Length
      | .diffusion, .numberOverLength =>
        structuralDiffusionCLMNL path3Graph path3Fibers path3Length
      | .cumulativeConvolution, .length =>
        cumulativeConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
          path3Graph path3Length stdCumulativeRadius stdKernelScale
      | .cumulativeConvolution, .numberOverLength =>
        cumulativeConvCLM (structuralFourierBasisNL path3Graph path3Fibers_symm path3Length_symm)
          path3Graph path3Length stdCumulativeRadius stdKernelScale
      | .cumulativeConvolution, .cumulative =>
        cumulativeConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
          path3Graph path3Length stdCumulativeRadius stdKernelScale
      | .shortestPathConvolution, .length =>
        shortestPathConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
          path3Graph path3Length stdCumulativeRadius stdSPKernelScale
      | .shortestPathConvolution, .numberOverLength =>
        shortestPathConvCLM (structuralFourierBasisNL path3Graph path3Fibers_symm path3Length_symm)
          path3Graph path3Length stdCumulativeRadius stdSPKernelScale
      | .shortestPathConvolution, .cumulative =>
        shortestPathConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
          path3Graph path3Length stdCumulativeRadius stdSPKernelScale := rfl

@[simp] theorem path3TauOp_diffusion_cumulative :
    path3TauOp .diffusion .cumulative =
      cumulativeDiffusionCLM path3Graph path3Fibers path3Length stdCumulativeRadius := rfl

@[simp] theorem path3TauOp_cumulativeConv_length :
    path3TauOp .cumulativeConvolution .length =
      cumulativeConvCLM (structuralFourierBasisL path3Graph path3Length_symm)
        path3Graph path3Length stdCumulativeRadius stdKernelScale := rfl

@[simp] theorem path3TauOp_cumulativeConv_numberOverLength :
    path3TauOp .cumulativeConvolution .numberOverLength =
      cumulativeConvCLM (structuralFourierBasisNL path3Graph path3Fibers_symm path3Length_symm)
        path3Graph path3Length stdCumulativeRadius stdKernelScale := rfl

/-- For every fast $A\beta$ timescale `0 < eps`, every exact-match (`HD = 0`) trial in
`table3SixROITrials` (either cumulative diffusion on `G_C` or cumulative convolution in
`structuralFourierBasisNL`) and `table4TenROITrials` (cumulative convolution in
`structuralFourierBasisL`) yields strictly positive `SpreadingRates` and admits nontrivial
`[0, 500]` coupled trajectories under the corresponding `path3TauOp t.operator t.connectome`
operator (with `τ` nonnegativity when `t.operator = .diffusion`). -/
theorem tables3And4_exact_benchmarks_path3 {eps : ℝ} (heps : 0 < eps) :
    (∀ t ∈ table3SixROITrials, hammingDist t.predicted refPatternTLOS = 0 →
      (stdSpreadingRates eps t.gamma3 t.cw).IsPositive ∧
        let p := stdSpreadingRates eps t.gamma3 t.cw
        let L_ab := proximityLaplacianCLM path3Graph path3Length
          stdProximityRadius stdProximityScale
        let K := path3TauOp t.operator t.connectome
        let sw : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ entorhinalSource ({0} : Finset (Fin 3))
        ∃ u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ (Fin 3),
          IsSpreadingSolutionOn p L_ab K sw stdInitialTime stdFinalTime u₁ u₂ u₃ w ∧
          (∀ s ∈ Icc stdInitialTime stdFinalTime, ∀ i : Fin 3,
            0 ≤ u₁ s i ∧ 0 ≤ u₂ s i ∧ 0 ≤ u₃ s i) ∧
          (t.operator = .diffusion →
            ∀ s ∈ Icc stdInitialTime stdFinalTime, ∀ i : Fin 3, 0 ≤ w s i) ∧
          (∃ s ∈ Ioo stdInitialTime stdFinalTime, w s ≠ 0)) ∧
    (∀ t ∈ table4TenROITrials, hammingDist t.predicted refPatternTFOLS = 0 →
      (stdSpreadingRates eps t.gamma3 t.cw).IsPositive ∧
        let p := stdSpreadingRates eps t.gamma3 t.cw
        let L_ab := proximityLaplacianCLM path3Graph path3Length
          stdProximityRadius stdProximityScale
        let K := path3TauOp t.operator t.connectome
        let sw : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ entorhinalSource ({0} : Finset (Fin 3))
        ∃ u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ (Fin 3),
          IsSpreadingSolutionOn p L_ab K sw stdInitialTime stdFinalTime u₁ u₂ u₃ w ∧
          (∀ s ∈ Icc stdInitialTime stdFinalTime, ∀ i : Fin 3,
            0 ≤ u₁ s i ∧ 0 ≤ u₂ s i ∧ 0 ≤ u₃ s i) ∧
          (∃ s ∈ Ioo stdInitialTime stdFinalTime, w s ≠ 0)) := by
  have hpos3 := (tables3To6_stdSpreadingRates_isPositive heps).1
  have hpos4 := (tables3To6_stdSpreadingRates_isPositive heps).2.1
  constructor
  · intro t ht hhd
    have hp := hpos3 t ht
    have hpm := (stdSpreadingRates_isPositive_iff eps t.gamma3 t.cw).mp hp
    rcases (table3_exact_matches t ht).mp hhd with ⟨hop, hconn⟩ | ⟨hop, hconn⟩
    · rw [hop, hconn, path3TauOp_diffusion_cumulative]
      obtain ⟨u₁, u₂, u₃, w, hsol, _, _, _, _, hnn, _, hw_nz, _⟩ :=
        stdBenchmarkDiffusion_path3 heps hpm.2.1.le hpm.2.2.le
      refine ⟨hp, u₁, u₂, u₃, w, hsol,
        fun s hs i ↦ ⟨(hnn s hs i).1, (hnn s hs i).2.1, (hnn s hs i).2.2.1⟩, ?_, hw_nz⟩
      intro hdiff s hs i
      cases hdiff
      exact (hnn s hs i).2.2.2
    · rw [hop, hconn, path3TauOp_cumulativeConv_numberOverLength]
      obtain ⟨u₁, u₂, u₃, w, hsol, _, _, _, _, hnn, hw_nz, _, _⟩ :=
        stdBenchmarkConv_path3
          (structuralFourierBasisNL path3Graph path3Fibers_symm path3Length_symm)
          heps hpm.2.1.le hpm.2.2.le
      refine ⟨hp, u₁, u₂, u₃, w, hsol, hnn, ?_, hw_nz⟩
      intro hdiff
      cases hdiff
  · intro t ht hhd
    have hp := hpos4 t ht
    have hpm := (stdSpreadingRates_isPositive_iff eps t.gamma3 t.cw).mp hp
    obtain ⟨hop, hconn⟩ := (table4_unique_exact_match.2 t ht).mp hhd
    rw [hop, hconn, path3TauOp_cumulativeConv_length]
    obtain ⟨u₁, u₂, u₃, w, hsol, _, _, _, _, hnn, hw_nz, _, _⟩ :=
      stdBenchmarkConv_path3 (structuralFourierBasisL path3Graph path3Length_symm)
        heps hpm.2.1.le hpm.2.2.le
    exact ⟨hp, u₁, u₂, u₃, w, hsol, hnn, hw_nz⟩

/-- **Erratum 1 dynamical ODE counterexample (`K_2`)**: starting from the nonnegative initial tau
vector `w₀ = ![0, 1]` on `K_2` (with zero $A\beta$ dimer profile, zero source, `γ₃ = 1`,
`C_w = 0`, `σ₄ = 0`), replacing Grigor'yan's NSD Laplacian by Shuman's PSD Laplacian
`psdLaplacianCLM W` produces a unique closed-form ODE trajectory
`w(t) = ![(1 - exp (2t))/2, (1 + exp (2t))/2]` that immediately becomes strictly negative at
node `0` for every `t > 0`, dynamically confirming why the toxic $\tau$ equation (`+γ₃ L_τ w`)
requires `nsdLaplacianCLM`. -/
theorem erratum_shuman_psd_tau_negativity_on_k2 {b : ℝ} (hb : 0 < b) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let p : SpreadingRates := { stdSpreadingRates 1 1 0 with sigma4 := 0 }
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![(1 - Real.exp (2 * t)) / 2, (1 + Real.exp (2 * t)) / 2]
    W.IsNonnegWeightMatrix ∧ W.IsSymm ∧ (∀ i : Fin 2, 0 ≤ w₀ i) ∧
      ContinuousOn w (Icc 0 b) ∧ w 0 = w₀ ∧
      (∀ t ∈ Ioo 0 b, HasDerivAt w (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t)) t) ∧
      (∀ z : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn z (Icc 0 b) → z 0 = w₀ →
        (∀ t ∈ Ioo 0 b, HasDerivAt z (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (z t)) t) →
        EqOn z w (Icc 0 b)) ∧
      (∀ t ∈ Ioc 0 b, w t 0 < 0) := by
  dsimp only
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let p : SpreadingRates := { stdSpreadingRates 1 1 0 with sigma4 := 0 }
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![(1 - Real.exp (2 * t)) / 2, (1 + Real.exp (2 * t)) / 2]
  have hW_nn : W.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [W, Matrix.of_apply]; split_ifs <;> norm_num
  have hW_sym : W.IsSymm := Matrix.ext fun i j ↦ by
    simp only [W, Matrix.transpose_apply, Matrix.of_apply, ne_comm]
  have hw0_nn : ∀ i : Fin 2, 0 ≤ w₀ i := fun i ↦ by fin_cases i <;> simp [w₀]
  have hw_cont : ContinuousOn w (Icc 0 b) := by
    have hpi : ContinuousOn (fun t i ↦ w t i) (Icc 0 b) := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · change ContinuousOn (fun t ↦ (1 - Real.exp (2 * t)) / 2) (Icc 0 b); fun_prop
      · change ContinuousOn (fun t ↦ (1 + Real.exp (2 * t)) / 2) (Icc 0 b); fun_prop
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp_continuousOn
      hpi
  have hw_init : w 0 = w₀ := by
    ext i
    fin_cases i
    · change (1 - Real.exp (2 * 0)) / 2 = 0; norm_num
    · change (1 + Real.exp (2 * 0)) / 2 = 1; norm_num
  have hw_deriv_all : ∀ t : ℝ,
      HasDerivAt w (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t)) t := by
    intro t
    have hW00 : W 0 0 = 0 := by simp [W]
    have hW01 : W 0 1 = 1 := by simp [W]
    have hW10 : W 1 0 = 1 := by simp [W]
    have hW11 : W 1 1 = 0 := by simp [W]
    have hw0t (s : ℝ) : w s 0 = (1 - Real.exp (2 * s)) / 2 := rfl
    have hw1t (s : ℝ) : w s 1 = (1 + Real.exp (2 * s)) / 2 := rfl
    have hrhs0 : tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t) 0 = -Real.exp (2 * t) := by
      rw [tauRhs_apply, PiLp.zero_apply]
      have hl0 : psdLaplacianCLM W (w t) 0 = -Real.exp (2 * t) := by
        rw [psdLaplacianCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, psdWeightedLaplacian_def,
          Matrix.outLaplacian_mulVec_apply, Fin.sum_univ_two, hW00, hW01, hw0t, hw1t]
        ring
      simp only [p, stdSpreadingRates_gamma3, stdSpreadingRates_cw, hl0]
      ring
    have hrhs1 : tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t) 1 = Real.exp (2 * t) := by
      rw [tauRhs_apply, PiLp.zero_apply]
      have hl1 : psdLaplacianCLM W (w t) 1 = Real.exp (2 * t) := by
        rw [psdLaplacianCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, psdWeightedLaplacian_def,
          Matrix.outLaplacian_mulVec_apply, Fin.sum_univ_two, hW10, hW11, hw0t, hw1t]
        ring
      simp only [p, stdSpreadingRates_gamma3, stdSpreadingRates_cw, hl1]
      ring
    have hpi : HasDerivAt (fun s i ↦ w s i)
        (fun i ↦ tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t) i) t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i <;> dsimp only
      · change HasDerivAt (fun s ↦ w s 0)
          (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t) 0) t
        rw [hrhs0]
        have hd := (((hasDerivAt_id' t).const_mul 2).exp.const_sub 1).div_const 2
        exact hd.congr_deriv (by ring)
      · change HasDerivAt (fun s ↦ w s 1)
          (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t) 1) t
        rw [hrhs1]
        have hd := (((hasDerivAt_id' t).const_mul 2).exp.const_add 1).div_const 2
        exact hd.congr_deriv (by ring)
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  have hw_deriv : ∀ t ∈ Ioo 0 b,
      HasDerivAt w (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (w t)) t :=
    fun t _ ↦ hw_deriv_all t
  obtain ⟨u, -, -, -, -, hu_uniq⟩ := existsUnique_tau_sol_on_Icc p (psdLaplacianCLM W) hb.le
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (Icc 0 b))
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) (Icc 0 b)) w₀
  have huniq : ∀ z : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn z (Icc 0 b) → z 0 = w₀ →
      (∀ t ∈ Ioo 0 b, HasDerivAt z (tauRhs p (psdLaplacianCLM W) (fun _ ↦ 0) t 0 (z t)) t) →
      EqOn z w (Icc 0 b) := fun z hz_cont hz_0 hz_d t ht ↦
    (hu_uniq z hz_cont hz_0 hz_d ht).trans (hu_uniq w hw_cont hw_init hw_deriv ht).symm
  have hneg : ∀ t ∈ Ioc 0 b, w t 0 < 0 := fun t ht ↦ by
    change (1 - Real.exp (2 * t)) / 2 < 0
    have hexp : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith [ht.1])
    linarith
  exact ⟨hW_nn, hW_sym, hw0_nn, hw_cont, hw_init, hw_deriv, huniq, hneg⟩

end SteadyStatesAndWitnesses

end Papers.arxiv_2603_18755
