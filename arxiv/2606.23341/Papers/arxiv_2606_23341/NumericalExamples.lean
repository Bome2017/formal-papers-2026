module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wang, Peter Benner, Jan Heiland,
   "Partial Observation of Linear Systems with the Mori-Zwanzig Formalism", arXiv:2606.23341,
   https://arxiv.org/abs/2606.23341, DOI: https://doi.org/10.1002/pamm.70222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2606_23341.LinearMoriZwanzig
public import Papers.arxiv_2606_23341.WaveQuadrature

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Numerical Examples: Damped Oscillator Chain, 2D Wave Equation, and Quadrature Error

This module formalizes the mathematical models, continuous Mori–Zwanzig (MZ) reductions, and
composite trapezoidal memory-quadrature error analysis in Section 5 of Wang, Benner, and Heiland,
*Partial Observation of Linear Systems with the Mori-Zwanzig Formalism* (`arXiv:2606.23341`,
`sections/numerical_examples.tex`), excluding empirical RK45 trajectory plots:

1. **Subset partition reindexing (`PartitionReindexing`)**:
   `Papers.arxiv_2606_23341.reindexPartitionMatrix`, `hasDerivAt_resolved_matrixMZ_split_equiv`,
   and `hasDerivAt_resolved_matrixMZ_timeDep_equiv`.
2. **Memory-integral quadrature (`MemoryQuadrature`)**:
   `Papers.arxiv_2606_23341.mzMemoryIntegrand`, trapezoidal convergence, and the $O(h^2)$ bound
   `M * t ^ 3 / (12 * n ^ 2)`.
3. **Benchmark 1 — Damped 5-oscillator chain (`OscillatorChain`)**: parameters (`N_s = 5`,
   `m_s = 3`, `m = 1`, `k = 1`, `c = 0.1`, `F_0 = 0.5`, `ω_f = 1.5`, `Δt = 0.01`, `T = 500`,
   `t_final = 5`), partition equivs, Dirichlet/Neumann matrices, $C^2$ periodic forcing, ODE
   well-posedness, exact 6-state MZ equations, and trapezoidal convergence and $O(h^2)$ bounds.
4. **Benchmark 2 — 2D damped wave equation (`Wave2DBenchmark`)**: `31 × 31` parameters (`L = 1`,
   `c = 0.5`, `γ = 0.5`, `T = 1`, `N_t = 10000`, `Δt = 10⁻⁴`), 3-quadrant partition (`736` obs /
   `225` unobs spatial; `1472` obs / `450` unobs states of `1922`), positivity, ODE well-posedness,
   vanishing unobserved initial velocity, 1472-state MZ equations, and trapezoidal $O(h^2)$ bounds.

## Main declarations

* `Papers.arxiv_2606_23341.reindexPartitionMatrix`,
  `Papers.arxiv_2606_23341.reindexPartitionMatrix_mulVec`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_split_equiv`,
  `Papers.arxiv_2606_23341.hasDerivAt_resolved_matrixMZ_timeDep_equiv`,
  `Papers.arxiv_2606_23341.mzMemoryIntegrand`,
  `Papers.arxiv_2606_23341.mzMemoryIntegrand_zero_forcing`,
  `Papers.arxiv_2606_23341.continuous_mzMemoryIntegrand`,
  `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec_mzMemory_timeDep`,
  `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec_mzMemory`,
  `Papers.arxiv_2606_23341.hasDerivAt_exp_smul_clm_apply`,
  `Papers.arxiv_2606_23341.norm_mzMemory_timeDep_sub_compositeTrapezoidalVec_le`,
  `Papers.arxiv_2606_23341.norm_mzMemory_sub_compositeTrapezoidalVec_le`.
* `Papers.arxiv_2606_23341.chainNumOsc`–`Papers.arxiv_2606_23341.chainTFinal`,
  `Papers.arxiv_2606_23341.chain_osc_partition`, `Papers.arxiv_2606_23341.chain_time_horizon`,
  `Papers.arxiv_2606_23341.chainStatePartitionEquiv`,
  `Papers.arxiv_2606_23341.chainStateFinPartitionEquiv`,
  `Papers.arxiv_2606_23341.chainDirichletMatrix`, `Papers.arxiv_2606_23341.chainNeumannMatrix`,
  `Papers.arxiv_2606_23341.chainForcing`, `Papers.arxiv_2606_23341.periodicChainForcingDeriv`,
  `Papers.arxiv_2606_23341.hasDerivAt_periodicChainForcing`,
  `Papers.arxiv_2606_23341.hasDerivAt_periodicChainForcing_deriv`,
  `Papers.arxiv_2606_23341.existsUnique_chainODE`,
  `Papers.arxiv_2606_23341.hasDerivAt_chain_resolved_mz`,
  `Papers.arxiv_2606_23341.hasDerivAt_chain_resolved_mz_fin`,
  `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec_chainMemory`,
  `Papers.arxiv_2606_23341.norm_chainMemory_sub_compositeTrapezoidalVec_le`,
  `Papers.arxiv_2606_23341.existsUnique_chainDirichlet_mz_witness`.
* `Papers.arxiv_2606_23341.waveNx`–`Papers.arxiv_2606_23341.waveGridY`,
  `Papers.arxiv_2606_23341.wave_time_horizon`, `Papers.arxiv_2606_23341.waveGridCard`,
  `Papers.arxiv_2606_23341.waveStateCard`, `Papers.arxiv_2606_23341.WaveUnobsSpatial`,
  `Papers.arxiv_2606_23341.WaveObsSpatial`, `Papers.arxiv_2606_23341.waveSpatialPartitionEquiv`,
  `Papers.arxiv_2606_23341.waveStatePartitionEquiv`,
  `Papers.arxiv_2606_23341.waveUnobsSpatialEquiv`,
  `Papers.arxiv_2606_23341.waveUnobsSpatial_iff_grid_lt_half`,
  `Papers.arxiv_2606_23341.card_waveUnobsSpatial`,
  `Papers.arxiv_2606_23341.card_waveObsSpatial`, `Papers.arxiv_2606_23341.card_waveObsState`,
  `Papers.arxiv_2606_23341.card_waveUnobsState`, `Papers.arxiv_2606_23341.waveObsFinEquiv`,
  `Papers.arxiv_2606_23341.waveUnobsFinEquiv`,
  `Papers.arxiv_2606_23341.waveStateFinPartitionEquiv`,
  `Papers.arxiv_2606_23341.waveBenchmarkLaplacian`,
  `Papers.arxiv_2606_23341.waveBenchmarkMatrix`, `Papers.arxiv_2606_23341.waveBenchmarkInit`,
  `Papers.arxiv_2606_23341.posDef_neg_waveBenchmarkLaplacian`,
  `Papers.arxiv_2606_23341.existsUnique_waveBenchmarkODE`,
  `Papers.arxiv_2606_23341.hasDerivAt_waveBenchmark_resolved_mz`,
  `Papers.arxiv_2606_23341.hasDerivAt_waveBenchmark_resolved_mz_fin`,
  `Papers.arxiv_2606_23341.tendsto_compositeTrapezoidalVec_waveMemory`,
  `Papers.arxiv_2606_23341.norm_waveMemory_sub_compositeTrapezoidalVec_le`,
  `Papers.arxiv_2606_23341.existsUnique_waveBenchmark_mz_witness`.

## Source correspondence

`sections/numerical_examples.tex`:
- Trapezoidal quadrature (`lines 3-9`): `mzMemoryIntegrand`,
  `tendsto_compositeTrapezoidalVec_mzMemory_timeDep`, `tendsto_compositeTrapezoidalVec_mzMemory`,
  `norm_mzMemory_timeDep_sub_compositeTrapezoidalVec_le`,
  `norm_mzMemory_sub_compositeTrapezoidalVec_le`.
- Damped 5-oscillator chain (`lines 12-23`): `chainNumOsc`–`chainTFinal`,
  `chainStatePartitionEquiv`, `chainDirichletMatrix`, `chainNeumannMatrix`, `chainForcing`,
  `existsUnique_chainODE`, `hasDerivAt_chain_resolved_mz`,
  `tendsto_compositeTrapezoidalVec_chainMemory`, `norm_chainMemory_sub_compositeTrapezoidalVec_le`.
- 2D damped wave equation (`lines 25-67`): `waveNx`–`waveGridY`, `WaveUnobsSpatial`,
  `WaveObsSpatial`, `waveSpatialPartitionEquiv`, `waveStatePartitionEquiv`, `card_waveUnobsSpatial`,
  `card_waveObsSpatial`, `waveBenchmarkLaplacian`, `waveBenchmarkMatrix`, `waveBenchmarkInit`,
  `posDef_neg_waveBenchmarkLaplacian`, `existsUnique_waveBenchmarkODE`,
  `hasDerivAt_waveBenchmark_resolved_mz`, `tendsto_compositeTrapezoidalVec_waveMemory`,
  `norm_waveMemory_sub_compositeTrapezoidalVec_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23341

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Subset Partition Reindexing for Matrix Mori–Zwanzig -/

section PartitionReindexing

/-- Reindex `A : Matrix α α ℝ` along `e : α ≃ ι₁ ⊕ ι₂` into resolved/unresolved blocks. -/
def reindexPartitionMatrix {α ι₁ ι₂ : Type*} (A : Matrix α α ℝ) (e : α ≃ ι₁ ⊕ ι₂) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ := A.submatrix e.symm e.symm

theorem reindexPartitionMatrix_def {α ι₁ ι₂ : Type*} (A : Matrix α α ℝ) (e : α ≃ ι₁ ⊕ ι₂) :
    reindexPartitionMatrix A e = A.submatrix e.symm e.symm := rfl

@[simp, grind =]
theorem reindexPartitionMatrix_apply {α ι₁ ι₂ : Type*} (A : Matrix α α ℝ)
    (e : α ≃ ι₁ ⊕ ι₂) (i j : ι₁ ⊕ ι₂) :
    reindexPartitionMatrix A e i j = A (e.symm i) (e.symm j) := rfl

/-- Matrix-vector action of `Papers.arxiv_2606_23341.reindexPartitionMatrix`. -/
theorem reindexPartitionMatrix_mulVec {α ι₁ ι₂ : Type*} [Fintype α] [Fintype ι₁] [Fintype ι₂]
    (A : Matrix α α ℝ) (e : α ≃ ι₁ ⊕ ι₂) (v : ι₁ ⊕ ι₂ → ℝ) :
    reindexPartitionMatrix A e *ᵥ v = (A *ᵥ (v ∘ e)) ∘ e.symm := by
  rw [reindexPartitionMatrix_def]
  simpa only [Equiv.symm_symm] using Matrix.submatrix_mulVec_equiv A v e.symm e.symm

private lemma hasDerivAt_comp_symm {α β : Type*} (e : α ≃ β) {f : ℝ → (α → ℝ)} {v : α → ℝ}
    {τ : ℝ} (hf : HasDerivAt f v τ) :
    HasDerivAt (fun s ↦ f s ∘ e.symm) (v ∘ e.symm) τ :=
  hasDerivAt_pi.mpr fun j ↦ (hasDerivAt_pi.mp hf) (e.symm j)

private lemma hasDerivAt_reindexPartition_comp {α ι₁ ι₂ : Type*}
    [Fintype α] [Fintype ι₁] [Fintype ι₂]
    (A : Matrix α α ℝ) (e : α ≃ ι₁ ⊕ ι₂) {b x : ℝ → (α → ℝ)}
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b τ) τ) (τ : ℝ) :
    HasDerivAt (fun s ↦ x s ∘ e.symm)
      (reindexPartitionMatrix A e *ᵥ (x τ ∘ e.symm) + (b τ ∘ e.symm)) τ := by
  refine (hasDerivAt_comp_symm e (hx τ)).congr_deriv ?_
  ext j
  have hcomp : (x τ ∘ e.symm) ∘ e = x τ := by ext a; simp
  have hmv : (reindexPartitionMatrix A e *ᵥ (x τ ∘ e.symm)) j = (A *ᵥ x τ) (e.symm j) := by
    rw [reindexPartitionMatrix_mulVec, hcomp]; rfl
  simp [hmv]

/-- **Split-memory Mori–Zwanzig equation under an arbitrary state-partition equivalence**. -/
theorem hasDerivAt_resolved_matrixMZ_split_equiv {α ι₁ ι₂ : Type*}
    [Fintype α] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix α α ℝ) (e : α ≃ ι₁ ⊕ ι₂) (b x₀ : α → ℝ) {x : ℝ → (α → ℝ)}
    (hx0 : x 0 = x₀) (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ e.symm ∘ Sum.inl)
      ((reindexPartitionMatrix A e).toBlocks₁₁ *ᵥ (x t ∘ e.symm ∘ Sum.inl) +
        (b ∘ e.symm ∘ Sum.inl) + (reindexPartitionMatrix A e).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (t • (reindexPartitionMatrix A e).toBlocks₂₂) *ᵥ
            (x₀ ∘ e.symm ∘ Sum.inr)) +
        ((∫ s in (0 : ℝ)..t, linearMemoryKernelMatrix (reindexPartitionMatrix A e) s *ᵥ
            (x (t - s) ∘ e.symm ∘ Sum.inl)) +
          ∫ s in (0 : ℝ)..t, (reindexPartitionMatrix A e).toBlocks₁₂ *ᵥ
            (NormedSpace.exp (s • (reindexPartitionMatrix A e).toBlocks₂₂) *ᵥ
              (b ∘ e.symm ∘ Sum.inr)))) t :=
  hasDerivAt_resolved_matrixMZ_split (reindexPartitionMatrix A e) (b ∘ e.symm) (x₀ ∘ e.symm)
    (by ext j; simp [hx0]) (hasDerivAt_reindexPartition_comp A e hx) t

/-- **Time-dependent Mori–Zwanzig equation under an arbitrary state-partition equivalence**. -/
theorem hasDerivAt_resolved_matrixMZ_timeDep_equiv {α ι₁ ι₂ : Type*}
    [Fintype α] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix α α ℝ) (e : α ≃ ι₁ ⊕ ι₂) {b : ℝ → (α → ℝ)} (hb : Continuous b)
    (x₀ : α → ℝ) {x : ℝ → (α → ℝ)} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b τ) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ e.symm ∘ Sum.inl)
      ((reindexPartitionMatrix A e).toBlocks₁₁ *ᵥ (x t ∘ e.symm ∘ Sum.inl) +
        (b t ∘ e.symm ∘ Sum.inl) + (reindexPartitionMatrix A e).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (t • (reindexPartitionMatrix A e).toBlocks₂₂) *ᵥ
            (x₀ ∘ e.symm ∘ Sum.inr)) +
        ∫ s in (0 : ℝ)..t, (reindexPartitionMatrix A e).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (s • (reindexPartitionMatrix A e).toBlocks₂₂) *ᵥ
            ((reindexPartitionMatrix A e).toBlocks₂₁ *ᵥ (x (t - s) ∘ e.symm ∘ Sum.inl) +
              (b (t - s) ∘ e.symm ∘ Sum.inr)))) t :=
  hasDerivAt_resolved_matrixMZ_timeDep (reindexPartitionMatrix A e)
    (continuous_pi fun j ↦ (continuous_apply (e.symm j)).comp hb)
    (x₀ ∘ e.symm) (by ext j; simp [hx0]) (hasDerivAt_reindexPartition_comp A e hx) t

end PartitionReindexing

/-! ### 2. Quadrature Convergence and $O(h^2)$ Error Bound for MZ Memory Integrals -/

section MemoryQuadrature

/-- Memory integrand `s ↦ A₁₂ *ᵥ (exp (s • A₂₂) *ᵥ (A₂₁ *ᵥ x₁(t - s) + b₂(t - s)))` on
`Fin m₁ ⊕ Fin m₂`. -/
noncomputable def mzMemoryIntegrand {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (b : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (t s : ℝ) : Fin m₁ → ℝ :=
  A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ
    (A.toBlocks₂₁ *ᵥ (x (t - s) ∘ Sum.inl) + (b (t - s) ∘ Sum.inr)))

theorem mzMemoryIntegrand_def {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (b : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (t : ℝ) :
    mzMemoryIntegrand A b x t = fun s ↦ A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ
      (A.toBlocks₂₁ *ᵥ (x (t - s) ∘ Sum.inl) + (b (t - s) ∘ Sum.inr))) := rfl

@[simp, grind =]
theorem mzMemoryIntegrand_apply {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (b : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (t s : ℝ) :
    mzMemoryIntegrand A b x t s = A.toBlocks₁₂ *ᵥ (NormedSpace.exp (s • A.toBlocks₂₂) *ᵥ
      (A.toBlocks₂₁ *ᵥ (x (t - s) ∘ Sum.inl) + (b (t - s) ∘ Sum.inr))) := rfl

/-- Reduction of `Papers.arxiv_2606_23341.mzMemoryIntegrand` to `linearMemoryKernelMatrix` for
`b = 0`. -/
theorem mzMemoryIntegrand_zero_forcing {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)) (t s : ℝ) :
    mzMemoryIntegrand A 0 x t s = linearMemoryKernelMatrix A s *ᵥ (x (t - s) ∘ Sum.inl) := by
  simp [mzMemoryIntegrand_apply, linearMemoryKernelMatrix_mulVec]

/-- Continuity of `s ↦ mzMemoryIntegrand A b x t s` for continuous `b` and `x`. -/
theorem continuous_mzMemoryIntegrand {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    {b x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)} (hb : Continuous b) (hx : Continuous x) (t : ℝ) :
    Continuous (mzMemoryIntegrand A b x t) := by
  let T₁₂ := (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
  let T₂₁ := (Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap
  let T₂₂ := (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap
  have heq : mzMemoryIntegrand A b x t = fun s ↦
      T₁₂ (NormedSpace.exp (s • T₂₂) (T₂₁ (x (t - s) ∘ Sum.inl) + (b (t - s) ∘ Sum.inr))) := by
    funext s
    rw [mzMemoryIntegrand_apply, ← Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec]
    rfl
  rw [heq]
  have hx_inl : Continuous (fun s : ℝ ↦ x (t - s) ∘ Sum.inl) :=
    continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp
      (hx.comp (continuous_const.sub continuous_id))
  have hb_inr : Continuous (fun s : ℝ ↦ b (t - s) ∘ Sum.inr) :=
    continuous_pi fun j ↦ (continuous_apply (Sum.inr j)).comp
      (hb.comp (continuous_const.sub continuous_id))
  exact T₁₂.continuous.comp ((differentiable_exp_smul_const ℝ T₂₂).continuous.clm_apply
    ((T₂₁.continuous.comp hx_inl).add hb_inr))

/-- **Asymptotic trapezoidal convergence for the time-dependent linear MZ memory integral**. -/
theorem tendsto_compositeTrapezoidalVec_mzMemory_timeDep {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    {b x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)} (hb : Continuous b)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b τ) τ) (t : ℝ) :
    Tendsto (fun n ↦ compositeTrapezoidalVec (mzMemoryIntegrand A b x t) 0 t n) atTop
      (nhds (∫ s in (0 : ℝ)..t, mzMemoryIntegrand A b x t s)) :=
  tendsto_compositeTrapezoidalVec (continuous_mzMemoryIntegrand A hb
    (continuous_iff_continuousAt.mpr fun τ ↦ (hx τ).continuousAt) t).continuousOn

/-- **Asymptotic trapezoidal convergence for the autonomous linear MZ memory integral**. -/
theorem tendsto_compositeTrapezoidalVec_mzMemory {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (b₀ : Fin m₁ ⊕ Fin m₂ → ℝ) {x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)}
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b₀) τ) (t : ℝ) :
    Tendsto (fun n ↦ compositeTrapezoidalVec (mzMemoryIntegrand A (fun _ ↦ b₀) x t) 0 t n) atTop
      (nhds (∫ s in (0 : ℝ)..t, mzMemoryIntegrand A (fun _ ↦ b₀) x t s)) :=
  tendsto_compositeTrapezoidalVec_mzMemory_timeDep A continuous_const hx t

/-- Product-rule derivative formula for `τ ↦ exp (τ • B) (v τ)`. -/
theorem hasDerivAt_exp_smul_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) {v : ℝ → E} {v' : E} {s : ℝ}
    (hv : HasDerivAt v v' s) :
    HasDerivAt (fun τ ↦ NormedSpace.exp (τ • B) (v τ))
      (NormedSpace.exp (s • B) (B (v s) + v')) s := by
  refine ((hasDerivAt_exp_smul_const B s).clm_apply hv).congr_deriv ?_
  simp [map_add]

/-- **Composite trapezoidal $O(h^2)$ error bound for the time-dependent linear MZ memory integral**:
for $C^2$ forcing `b` and `0 ≤ t`, there exists `M ≥ 0` bounding the `n`-panel trapezoidal error on
`[0, t]` by `M * t ^ 3 / (12 * n ^ 2)`. -/
theorem norm_mzMemory_timeDep_sub_compositeTrapezoidalVec_le {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    {b b' b'' x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)}
    (hb' : ∀ τ, HasDerivAt b (b' τ) τ) (hb'' : ∀ τ, HasDerivAt b' (b'' τ) τ)
    (hb₂Cont : Continuous b'') (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b τ) τ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ M ≥ 0, ∀ {n : ℕ}, 0 < n →
      ‖(∫ s in (0 : ℝ)..t, mzMemoryIntegrand A b x t s) -
          compositeTrapezoidalVec (mzMemoryIntegrand A b x t) 0 t n‖ ≤
        M * t ^ 3 / (12 * (n : ℝ) ^ 2) := by
  let T := (Matrix.mulVecLin A).toContinuousLinearMap
  let T₁₂ := (Matrix.mulVecLin A.toBlocks₁₂).toContinuousLinearMap
  let T₂₁ := (Matrix.mulVecLin A.toBlocks₂₁).toContinuousLinearMap
  let T₂₂ := (Matrix.mulVecLin A.toBlocks₂₂).toContinuousLinearMap
  let π₁ := (ContinuousLinearMap.fst ℝ (Fin m₁ → ℝ) (Fin m₂ → ℝ)).comp
    (sumFunEquivProd (Fin m₁) (Fin m₂)).toContinuousLinearMap
  let π₂ := (ContinuousLinearMap.snd ℝ (Fin m₁ → ℝ) (Fin m₂ → ℝ)).comp
    (sumFunEquivProd (Fin m₁) (Fin m₂)).toContinuousLinearMap
  let x' : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ) := fun τ ↦ A *ᵥ x τ + b τ
  let x'' : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ) := fun τ ↦ A *ᵥ x' τ + b' τ
  let u : ℝ → (Fin m₂ → ℝ) := fun s ↦ T₂₁ (π₁ (x (t - s))) + π₂ (b (t - s))
  let u' : ℝ → (Fin m₂ → ℝ) := fun s ↦ -(T₂₁ (π₁ (x' (t - s))) + π₂ (b' (t - s)))
  let u'' : ℝ → (Fin m₂ → ℝ) := fun s ↦ T₂₁ (π₁ (x'' (t - s))) + π₂ (b'' (t - s))
  let g : ℝ → (Fin m₂ → ℝ) := fun s ↦ NormedSpace.exp (s • T₂₂) (u s)
  let g' : ℝ → (Fin m₂ → ℝ) := fun s ↦ NormedSpace.exp (s • T₂₂) (T₂₂ (u s) + u' s)
  let g'' : ℝ → (Fin m₂ → ℝ) :=
    fun s ↦ NormedSpace.exp (s • T₂₂) (T₂₂ (T₂₂ (u s) + u' s) + (T₂₂ (u' s) + u'' s))
  have hx' : ∀ τ, HasDerivAt x' (x'' τ) τ :=
    fun τ ↦ (T.hasFDerivAt.comp_hasDerivAt τ (hx τ)).add (hb' τ)
  have hsub : ∀ s : ℝ, HasDerivAt (fun τ ↦ t - τ) (-1 : ℝ) s :=
    fun s ↦ ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (zero_sub 1)
  have hu : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦ by
    have h1 := (T₂₁.comp π₁).hasFDerivAt.comp_hasDerivAt s ((hx (t - s)).scomp s (hsub s))
    have h2 := π₂.hasFDerivAt.comp_hasDerivAt s ((hb' (t - s)).scomp s (hsub s))
    refine (h1.add h2).congr_deriv ?_
    dsimp only [u', x']
    rw [ContinuousLinearMap.comp_apply, neg_one_smul, neg_one_smul, map_neg, map_neg, map_neg]
    abel
  have hu' : ∀ s : ℝ, HasDerivAt u' (u'' s) s := fun s ↦ by
    have h1 := (T₂₁.comp π₁).hasFDerivAt.comp_hasDerivAt s ((hx' (t - s)).scomp s (hsub s))
    have h2 := π₂.hasFDerivAt.comp_hasDerivAt s ((hb'' (t - s)).scomp s (hsub s))
    refine ((h1.add h2).neg).congr_deriv ?_
    dsimp only [u'']
    rw [ContinuousLinearMap.comp_apply, neg_one_smul, neg_one_smul, map_neg, map_neg, map_neg]
    abel
  have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ hasDerivAt_exp_smul_clm_apply T₂₂ (hu s)
  have hg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s := fun s ↦
    hasDerivAt_exp_smul_clm_apply T₂₂ ((T₂₂.hasFDerivAt.comp_hasDerivAt s (hu s)).add (hu' s))
  have hf_eq : mzMemoryIntegrand A b x t = fun s ↦ T₁₂ (g s) := by
    funext s; rw [mzMemoryIntegrand_apply, ← Dynamics.Semigroup.exp_smul_mulVecLin_eq_exp_mulVec]
    rfl
  have hf₁ : ∀ s ∈ Icc 0 t, HasDerivAt (mzMemoryIntegrand A b x t) (T₁₂ (g' s)) s := fun s _ ↦ by
    rw [hf_eq]; exact T₁₂.hasFDerivAt.comp_hasDerivAt s (hg s)
  have hf₂ : ∀ s ∈ Icc 0 t, HasDerivAt (fun s ↦ T₁₂ (g' s)) (T₁₂ (g'' s)) s :=
    fun s _ ↦ T₁₂.hasFDerivAt.comp_hasDerivAt s (hg' s)
  have hb_c : Continuous b := continuous_iff_continuousAt.mpr fun τ ↦ (hb' τ).continuousAt
  have hb'_c : Continuous b' := continuous_iff_continuousAt.mpr fun τ ↦ (hb'' τ).continuousAt
  have hx_c : Continuous x := continuous_iff_continuousAt.mpr fun τ ↦ (hx τ).continuousAt
  have hu_c : Continuous u :=
    ((T₂₁.comp π₁).continuous.comp (hx_c.comp (continuous_const.sub continuous_id))).add
      (π₂.continuous.comp (hb_c.comp (continuous_const.sub continuous_id)))
  have hu'_c : Continuous u' := (((T₂₁.comp π₁).continuous.comp (((T.continuous.comp hx_c).add
      hb_c).comp (continuous_const.sub continuous_id))).add
    (π₂.continuous.comp (hb'_c.comp (continuous_const.sub continuous_id)))).neg
  have hu''_c : Continuous u'' := ((T₂₁.comp π₁).continuous.comp
      (((T.continuous.comp ((T.continuous.comp hx_c).add hb_c)).add hb'_c).comp
        (continuous_const.sub continuous_id))).add
    (π₂.continuous.comp (hb₂Cont.comp (continuous_const.sub continuous_id)))
  have hf₂_c : Continuous (fun s ↦ T₁₂ (g'' s)) := T₁₂.continuous.comp
    ((differentiable_exp_smul_const ℝ T₂₂).continuous.clm_apply ((T₂₂.continuous.comp
      ((T₂₂.continuous.comp hu_c).add hu'_c)).add ((T₂₂.continuous.comp hu'_c).add hu''_c)))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf₂_c.norm.continuousOn
  have hM_le : ∀ s ∈ Icc 0 t, ‖T₁₂ (g'' s)‖ ≤ M := fun s hs ↦ hM (Set.mem_image_of_mem _ hs)
  refine ⟨M, (norm_nonneg (T₁₂ (g'' 0))).trans (hM_le 0 ⟨le_rfl, ht⟩), fun {n} hn ↦ ?_⟩
  simpa only [sub_zero] using
    norm_integral_sub_compositeTrapezoidalVec_le ht hn hf₁ hf₂ (hf₂_c.intervalIntegrable 0 t) hM_le

/-- **Unconditional $O(h^2)$ composite trapezoidal error bound for the autonomous linear MZ memory
integral**. -/
theorem norm_mzMemory_sub_compositeTrapezoidalVec_le {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ)
    (b₀ : Fin m₁ ⊕ Fin m₂ → ℝ) {x : ℝ → (Fin m₁ ⊕ Fin m₂ → ℝ)}
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + b₀) τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ M ≥ 0, ∀ {n : ℕ}, 0 < n →
      ‖(∫ s in (0 : ℝ)..t, mzMemoryIntegrand A (fun _ ↦ b₀) x t s) -
          compositeTrapezoidalVec (mzMemoryIntegrand A (fun _ ↦ b₀) x t) 0 t n‖ ≤
        M * t ^ 3 / (12 * (n : ℝ) ^ 2) :=
  norm_mzMemory_timeDep_sub_compositeTrapezoidalVec_le A
    (b' := 0) (b'' := 0) (fun τ ↦ hasDerivAt_const τ b₀) (fun τ ↦ hasDerivAt_const τ 0)
    continuous_const hx ht

end MemoryQuadrature

/-! ### 3. Benchmark 1: Damped 5-Oscillator Chain -/

section OscillatorChain

/-- Number of oscillators `N_s = 5` in the damped oscillator chain benchmark. -/
def chainNumOsc : ℕ := 5
/-- Number of observed oscillators `m_s = 3` (`6` observed states). -/
def chainObservedOsc : ℕ := 3
/-- Number of unobserved oscillators `N_s - m_s = 2` (`4` unobserved states). -/
def chainUnobservedOsc : ℕ := 2
/-- Partition count identity `3 + 2 = 5`. -/
theorem chain_osc_partition : chainObservedOsc + chainUnobservedOsc = chainNumOsc := rfl
/-- Uniform oscillator mass `m = 1.0` kg. -/
def chainMass : ℝ := 1
/-- Uniform spring constant `k = 1.0` N/m. -/
def chainStiffness : ℝ := 1
/-- Uniform damping coefficient `c = 0.1` N s/m. -/
def chainDamping : ℝ := 0.1
/-- External periodic forcing amplitude `F_0 = 0.5` N. -/
def chainForceAmp : ℝ := 0.5
/-- External periodic forcing angular frequency `ω_f = 1.5` rad/s. -/
def chainForceFreq : ℝ := 1.5
/-- Time step `Δt = 0.01` s. -/
def chainDt : ℝ := 0.01
/-- Number of integration time steps `T = 500`. -/
def chainNumSteps : ℕ := 500
/-- Final simulation time `t_final = 5.0` s. -/
def chainTFinal : ℝ := 5

/-- Consistency of time step, step count, and final time: `500 * 0.01 = 5`. -/
theorem chain_time_horizon : (chainNumSteps : ℝ) * chainDt = chainTFinal := by
  norm_num [chainNumSteps, chainDt, chainTFinal]

/-- State-space partition equivalence splitting `Fin 5 ⊕ Fin 5` into `Fin 3 ⊕ Fin 3` (observed)
and `Fin 2 ⊕ Fin 2` (unobserved). -/
def chainStatePartitionEquiv :
    (Fin chainNumOsc ⊕ Fin chainNumOsc) ≃
      (Fin chainObservedOsc ⊕ Fin chainObservedOsc) ⊕
        (Fin chainUnobservedOsc ⊕ Fin chainUnobservedOsc) where
  toFun := Sum.elim
    (fun i ↦ if h : i.1 < 3 then Sum.inl (Sum.inl ⟨i.1, h⟩) else
      Sum.inr (Sum.inl ⟨i.1 - 3, by have hlt : i.1 < 5 := i.isLt; change i.1 - 3 < 2; omega⟩))
    (fun i ↦ if h : i.1 < 3 then Sum.inl (Sum.inr ⟨i.1, h⟩) else
      Sum.inr (Sum.inr ⟨i.1 - 3, by have hlt : i.1 < 5 := i.isLt; change i.1 - 3 < 2; omega⟩))
  invFun := Sum.elim
    (Sum.elim
      (fun i ↦ Sum.inl ⟨i.1, by have hlt : i.1 < 3 := i.isLt; change i.1 < 5; omega⟩)
      (fun i ↦ Sum.inr ⟨i.1, by have hlt : i.1 < 3 := i.isLt; change i.1 < 5; omega⟩))
    (Sum.elim
      (fun j ↦ Sum.inl ⟨j.1 + 3, by have hlt : j.1 < 2 := j.isLt; change j.1 + 3 < 5; omega⟩)
      (fun j ↦ Sum.inr ⟨j.1 + 3, by have hlt : j.1 < 2 := j.isLt; change j.1 + 3 < 5; omega⟩))
  left_inv x := by
    rcases x with i | i <;> dsimp <;> split_ifs with h
    · rfl
    · exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rfl
    · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv y := by
    rcases y with (i | i) | (j | j) <;> dsimp
    · have hlt : i.1 < 3 := i.isLt; simp [hlt]
    · have hlt : i.1 < 3 := i.isLt; simp [hlt]
    · congr 2
    · congr 2

@[simp, grind =]
theorem chainStatePartitionEquiv_apply (x : Fin chainNumOsc ⊕ Fin chainNumOsc) :
    chainStatePartitionEquiv x =
      Sum.elim
        (fun i ↦ if h : i.1 < 3 then Sum.inl (Sum.inl ⟨i.1, h⟩) else
          Sum.inr (Sum.inl ⟨i.1 - 3, by have hlt : i.1 < 5 := i.isLt; change i.1 - 3 < 2; omega⟩))
        (fun i ↦ if h : i.1 < 3 then Sum.inl (Sum.inr ⟨i.1, h⟩) else
          Sum.inr (Sum.inr ⟨i.1 - 3, by have hlt : i.1 < 5 := i.isLt; change i.1 - 3 < 2; omega⟩))
        x := rfl

@[simp, grind =]
theorem chainStatePartitionEquiv_symm_apply
    (y : (Fin chainObservedOsc ⊕ Fin chainObservedOsc) ⊕
      (Fin chainUnobservedOsc ⊕ Fin chainUnobservedOsc)) :
    chainStatePartitionEquiv.symm y =
      Sum.elim
        (Sum.elim
          (fun i ↦ Sum.inl ⟨i.1, by have hlt : i.1 < 3 := i.isLt; change i.1 < 5; omega⟩)
          (fun i ↦ Sum.inr ⟨i.1, by have hlt : i.1 < 3 := i.isLt; change i.1 < 5; omega⟩))
        (Sum.elim
          (fun j ↦ Sum.inl ⟨j.1 + 3, by have hlt : j.1 < 2 := j.isLt; change j.1 + 3 < 5; omega⟩)
          (fun j ↦ Sum.inr ⟨j.1 + 3, by have hlt : j.1 < 2 := j.isLt; change j.1 + 3 < 5; omega⟩))
        y := rfl

/-- Flattened `Fin 6 ⊕ Fin 4` state-partition equivalence for the 5-oscillator chain. -/
def chainStateFinPartitionEquiv : (Fin chainNumOsc ⊕ Fin chainNumOsc) ≃ Fin 6 ⊕ Fin 4 :=
  chainStatePartitionEquiv.trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

@[simp, grind =]
theorem chainStateFinPartitionEquiv_apply (x : Fin chainNumOsc ⊕ Fin chainNumOsc) :
    chainStateFinPartitionEquiv x =
      Equiv.sumCongr finSumFinEquiv finSumFinEquiv (chainStatePartitionEquiv x) := rfl

@[simp, grind =]
theorem chainStateFinPartitionEquiv_symm_apply (y : Fin 6 ⊕ Fin 4) :
    chainStateFinPartitionEquiv.symm y =
      chainStatePartitionEquiv.symm ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).symm y) := rfl

/-- First-order state-space matrix for the grounded 5-oscillator chain (`poissonTridiag 5`). -/
noncomputable def chainDirichletMatrix :
    Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ :=
  dampedSecondOrderMatrix chainMass chainStiffness chainDamping
    (Matrix.poissonTridiag chainNumOsc) 1

theorem chainDirichletMatrix_def :
    chainDirichletMatrix = dampedSecondOrderMatrix chainMass chainStiffness chainDamping
      (Matrix.poissonTridiag chainNumOsc) 1 := rfl

/-- First-order state-space matrix for the free 5-oscillator chain (`neumannLaplacian1D 5`). -/
noncomputable def chainNeumannMatrix :
    Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ :=
  dampedSecondOrderMatrix chainMass chainStiffness chainDamping
    (Matrix.neumannLaplacian1D chainNumOsc) 1

theorem chainNeumannMatrix_def :
    chainNeumannMatrix = dampedSecondOrderMatrix chainMass chainStiffness chainDamping
      (Matrix.neumannLaplacian1D chainNumOsc) 1 := rfl

/-- Prescribed periodic forcing `f_i(t) = F_0 sin(ω_f t + φ_i)` for the 5-oscillator chain. -/
noncomputable def chainForcing (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ) :
    ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ) :=
  periodicChainForcing chainMass chainForceAmp chainForceFreq forced φ

theorem chainForcing_def (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ) :
    chainForcing forced φ =
      periodicChainForcing chainMass chainForceAmp chainForceFreq forced φ := rfl

@[simp, grind =]
theorem chainForcing_apply (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    (t : ℝ) (s : Fin chainNumOsc ⊕ Fin chainNumOsc) :
    chainForcing forced φ t s =
      periodicChainForcing chainMass chainForceAmp chainForceFreq forced φ t s := rfl

/-- Continuity of `Papers.arxiv_2606_23341.chainForcing forced φ`. -/
theorem continuous_chainForcing (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ) :
    Continuous (chainForcing forced φ) :=
  continuous_periodicChainForcing chainMass chainForceAmp chainForceFreq forced φ

/-- `-chainDirichletMatrix.toBlocks₂₁` is symmetric positive definite. -/
theorem posDef_neg_chainDirichletMatrix_toBlocks₂₁ :
    (-chainDirichletMatrix.toBlocks₂₁).PosDef :=
  posDef_neg_dampedSecondOrder_toBlocks₂₁_poissonTridiag
    (by norm_num [chainMass]) (by norm_num [chainStiffness]) chainDamping 1

/-- `-chainNeumannMatrix.toBlocks₂₁` is symmetric positive semidefinite. -/
theorem posSemidef_neg_chainNeumannMatrix_toBlocks₂₁ :
    (-chainNeumannMatrix.toBlocks₂₁).PosSemidef :=
  posSemidef_neg_dampedSecondOrder_toBlocks₂₁_neumann
    (by norm_num [chainMass]) (by norm_num [chainStiffness]) chainDamping 1

/-- `-chainDirichletMatrix.toBlocks₂₂` is symmetric positive definite. -/
theorem posDef_neg_chainDirichletMatrix_toBlocks₂₂ :
    (-chainDirichletMatrix.toBlocks₂₂).PosDef :=
  posDef_neg_dampedSecondOrder_toBlocks₂₂_one
    (by norm_num [chainMass]) (by norm_num [chainDamping]) chainStiffness _

/-- `-chainNeumannMatrix.toBlocks₂₂` is symmetric positive definite. -/
theorem posDef_neg_chainNeumannMatrix_toBlocks₂₂ :
    (-chainNeumannMatrix.toBlocks₂₂).PosDef :=
  posDef_neg_dampedSecondOrder_toBlocks₂₂_one
    (by norm_num [chainMass]) (by norm_num [chainDamping]) chainStiffness _

/-- First time derivative of `Papers.arxiv_2606_23341.periodicChainForcing`. -/
noncomputable def periodicChainForcingDeriv {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (0 : Fin n → ℝ)
    (fun i ↦ if forced i then (F₀ / m) * ωf * Real.cos (ωf * t + φ i) else 0)

theorem periodicChainForcingDeriv_def {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) :
    periodicChainForcingDeriv m F₀ ωf forced φ t = Sum.elim (0 : Fin n → ℝ)
      (fun i ↦ if forced i then (F₀ / m) * ωf * Real.cos (ωf * t + φ i) else 0) := rfl

@[simp, grind =]
theorem periodicChainForcingDeriv_apply {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) (s : Fin n ⊕ Fin n) :
    periodicChainForcingDeriv m F₀ ωf forced φ t s = Sum.elim (0 : Fin n → ℝ)
      (fun i ↦ if forced i then (F₀ / m) * ωf * Real.cos (ωf * t + φ i) else 0) s := rfl

private lemma hasDerivAt_linearPhase (ωf φ₀ t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ωf * τ + φ₀) ωf t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ωf).add_const φ₀

/-- Explicit first time derivative of `Papers.arxiv_2606_23341.periodicChainForcing`. -/
theorem hasDerivAt_periodicChainForcing {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (periodicChainForcing m F₀ ωf forced φ)
      (periodicChainForcingDeriv m F₀ ωf forced φ t) t := by
  refine hasDerivAt_pi.mpr fun s ↦ ?_
  rcases s with i | i
  · simp only [periodicChainForcing_apply, periodicChainForcingDeriv_apply, Sum.elim_inl]
    exact hasDerivAt_const t (0 : ℝ)
  · by_cases hi : forced i
    · simp only [periodicChainForcing_apply, periodicChainForcingDeriv_apply, Sum.elim_inr, hi,
        ↓reduceIte]
      exact (((Real.hasDerivAt_sin (ωf * t + φ i)).comp t
        (hasDerivAt_linearPhase ωf (φ i) t)).const_mul (F₀ / m)).congr_deriv (by ring)
    · simp only [periodicChainForcing_apply, periodicChainForcingDeriv_apply, Sum.elim_inr, hi,
        Bool.false_eq_true, ↓reduceIte]; exact hasDerivAt_const t (0 : ℝ)

/-- Explicit second time derivative of `Papers.arxiv_2606_23341.periodicChainForcing`, satisfying
`b''(t) = -(ω_f ^ 2) • b(t)`. -/
theorem hasDerivAt_periodicChainForcing_deriv {n : ℕ} (m F₀ ωf : ℝ) (forced : Fin n → Bool)
    (φ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (periodicChainForcingDeriv m F₀ ωf forced φ)
      (-(ωf ^ 2) • periodicChainForcing m F₀ ωf forced φ t) t := by
  refine hasDerivAt_pi.mpr fun s ↦ ?_
  rcases s with i | i
  · simp only [periodicChainForcingDeriv_apply, periodicChainForcing_apply, Pi.smul_apply,
      Sum.elim_inl, smul_eq_mul, Pi.zero_apply, mul_zero]; exact hasDerivAt_const t (0 : ℝ)
  · by_cases hi : forced i
    · simp only [periodicChainForcingDeriv_apply, periodicChainForcing_apply, Pi.smul_apply,
        Sum.elim_inr, hi, ↓reduceIte, smul_eq_mul]
      exact (((Real.hasDerivAt_cos (ωf * t + φ i)).comp t
        (hasDerivAt_linearPhase ωf (φ i) t)).const_mul ((F₀ / m) * ωf)).congr_deriv (by ring)
    · simp only [periodicChainForcingDeriv_apply, periodicChainForcing_apply, Pi.smul_apply,
        Sum.elim_inr, hi, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_zero]
      exact hasDerivAt_const t (0 : ℝ)

/-- Global existence and uniqueness for any 5-oscillator chain matrix `A` with periodic forcing. -/
theorem existsUnique_chainODE
    (A : Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ)
    (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    (x₀ : Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ) :
    ∃! x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ),
      x 0 = x₀ ∧ ∀ t, HasDerivAt x (A *ᵥ x t + chainForcing forced φ t) t :=
  existsUnique_timeDepLinearODE_matrix A (continuous_chainForcing forced φ) x₀
/-- Global existence and uniqueness for the grounded Dirichlet 5-oscillator chain. -/
theorem existsUnique_chainDirichletODE (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    (x₀ : Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ) :
    ∃! x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ),
      x 0 = x₀ ∧ ∀ t, HasDerivAt x (chainDirichletMatrix *ᵥ x t + chainForcing forced φ t) t :=
  existsUnique_chainODE chainDirichletMatrix forced φ x₀
/-- Global existence and uniqueness for the free Neumann 5-oscillator chain. -/
theorem existsUnique_chainNeumannODE (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    (x₀ : Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ) :
    ∃! x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ),
      x 0 = x₀ ∧ ∀ t, HasDerivAt x (chainNeumannMatrix *ᵥ x t + chainForcing forced φ t) t :=
  existsUnique_chainODE chainNeumannMatrix forced φ x₀

/-- **Exact 6-state MZ equation on `(Fin 3 ⊕ Fin 3)` for the damped 5-oscillator chain**. -/
theorem hasDerivAt_chain_resolved_mz
    (A : Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ)
    (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    (x₀ : Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ)
    {x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ)} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + chainForcing forced φ τ) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ chainStatePartitionEquiv.symm ∘ Sum.inl)
      ((reindexPartitionMatrix A chainStatePartitionEquiv).toBlocks₁₁ *ᵥ
          (x t ∘ chainStatePartitionEquiv.symm ∘ Sum.inl) +
        (chainForcing forced φ t ∘ chainStatePartitionEquiv.symm ∘ Sum.inl) +
        (reindexPartitionMatrix A chainStatePartitionEquiv).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (t • (reindexPartitionMatrix A chainStatePartitionEquiv).toBlocks₂₂) *ᵥ
            (x₀ ∘ chainStatePartitionEquiv.symm ∘ Sum.inr)) +
        ∫ s in (0 : ℝ)..t, (reindexPartitionMatrix A chainStatePartitionEquiv).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (s • (reindexPartitionMatrix A chainStatePartitionEquiv).toBlocks₂₂) *ᵥ
            ((reindexPartitionMatrix A chainStatePartitionEquiv).toBlocks₂₁ *ᵥ
                (x (t - s) ∘ chainStatePartitionEquiv.symm ∘ Sum.inl) +
              (chainForcing forced φ (t - s) ∘ chainStatePartitionEquiv.symm ∘ Sum.inr)))) t :=
  hasDerivAt_resolved_matrixMZ_timeDep_equiv A chainStatePartitionEquiv
    (continuous_chainForcing forced φ) x₀ hx0 hx t

/-- **Exact `Fin 6`-indexed MZ equation for the damped 5-oscillator chain**. -/
theorem hasDerivAt_chain_resolved_mz_fin
    (A : Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ)
    (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    (x₀ : Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ)
    {x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ)} (hx0 : x 0 = x₀)
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + chainForcing forced φ τ) τ) (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm ∘ Sum.inl)
      ((reindexPartitionMatrix A chainStateFinPartitionEquiv).toBlocks₁₁ *ᵥ
          (x t ∘ chainStateFinPartitionEquiv.symm ∘ Sum.inl) +
        (chainForcing forced φ t ∘ chainStateFinPartitionEquiv.symm ∘ Sum.inl) +
        (reindexPartitionMatrix A chainStateFinPartitionEquiv).toBlocks₁₂ *ᵥ (NormedSpace.exp
            (t • (reindexPartitionMatrix A chainStateFinPartitionEquiv).toBlocks₂₂) *ᵥ
          (x₀ ∘ chainStateFinPartitionEquiv.symm ∘ Sum.inr)) +
        ∫ s in (0 : ℝ)..t, mzMemoryIntegrand (reindexPartitionMatrix A chainStateFinPartitionEquiv)
          (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
          (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) t s) t :=
  hasDerivAt_resolved_matrixMZ_timeDep_equiv A chainStateFinPartitionEquiv
    (continuous_chainForcing forced φ) x₀ hx0 hx t

/-- **Trapezoidal quadrature convergence for the 5-oscillator chain MZ memory integral**. -/
theorem tendsto_compositeTrapezoidalVec_chainMemory
    (A : Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ)
    (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    {x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ)}
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + chainForcing forced φ τ) τ) (t : ℝ) :
    Tendsto (fun n ↦ compositeTrapezoidalVec (mzMemoryIntegrand
        (reindexPartitionMatrix A chainStateFinPartitionEquiv)
        (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
        (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) t) 0 t n) atTop
      (nhds (∫ s in (0 : ℝ)..t, mzMemoryIntegrand
        (reindexPartitionMatrix A chainStateFinPartitionEquiv)
        (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
        (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) t s)) :=
  tendsto_compositeTrapezoidalVec_mzMemory_timeDep
    (reindexPartitionMatrix A chainStateFinPartitionEquiv)
    (continuous_pi fun j ↦ (continuous_apply (chainStateFinPartitionEquiv.symm j)).comp
      (continuous_chainForcing forced φ))
    (hasDerivAt_reindexPartition_comp A chainStateFinPartitionEquiv hx) t

/-- **$O(h^2)$ composite trapezoidal error bound for the 5-oscillator chain MZ memory integral**. -/
theorem norm_chainMemory_sub_compositeTrapezoidalVec_le
    (A : Matrix (Fin chainNumOsc ⊕ Fin chainNumOsc) (Fin chainNumOsc ⊕ Fin chainNumOsc) ℝ)
    (forced : Fin chainNumOsc → Bool) (φ : Fin chainNumOsc → ℝ)
    {x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ)}
    (hx : ∀ τ, HasDerivAt x (A *ᵥ x τ + chainForcing forced φ τ) τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ M ≥ 0, ∀ {n : ℕ}, 0 < n →
      ‖(∫ s in (0 : ℝ)..t, mzMemoryIntegrand (reindexPartitionMatrix A chainStateFinPartitionEquiv)
            (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
            (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) t s) -
          compositeTrapezoidalVec (mzMemoryIntegrand
            (reindexPartitionMatrix A chainStateFinPartitionEquiv)
            (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
            (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) t) 0 t n‖ ≤
        M * t ^ 3 / (12 * (n : ℝ) ^ 2) :=
  norm_mzMemory_timeDep_sub_compositeTrapezoidalVec_le
    (reindexPartitionMatrix A chainStateFinPartitionEquiv)
    (fun τ ↦ hasDerivAt_comp_symm chainStateFinPartitionEquiv
      (hasDerivAt_periodicChainForcing chainMass chainForceAmp chainForceFreq forced φ τ))
    (fun τ ↦ hasDerivAt_comp_symm chainStateFinPartitionEquiv
      (hasDerivAt_periodicChainForcing_deriv chainMass chainForceAmp chainForceFreq forced φ τ))
    (continuous_pi fun j ↦ (continuous_apply (chainStateFinPartitionEquiv.symm j)).comp
      ((continuous_chainForcing forced φ).const_smul (-(chainForceFreq ^ 2))))
    (hasDerivAt_reindexPartition_comp A chainStateFinPartitionEquiv hx) ht

/-- Non-degenerate joint benchmark witness for the grounded damped 5-oscillator chain with forcing
on oscillators `0` and `2`, verifying simultaneous ODE existence/uniqueness, exact 6-state MZ
evolution, and the `O(h^2)` trapezoidal quadrature error bound on `[0, chainTFinal]`. -/
theorem existsUnique_chainDirichlet_mz_witness :
    let forced : Fin chainNumOsc → Bool := fun i ↦ decide (i.1 = 0 ∨ i.1 = 2)
    let φ : Fin chainNumOsc → ℝ := fun i ↦ (i.1 : ℝ) * 0.25
    let x₀ : Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ :=
      Sum.elim (fun i ↦ if i.1 = 0 then 1 else 0) (fun i ↦ if i.1 = 4 then -0.5 else 0)
    ∃! x : ℝ → (Fin chainNumOsc ⊕ Fin chainNumOsc → ℝ),
      x 0 = x₀ ∧
        (∀ t, HasDerivAt x (chainDirichletMatrix *ᵥ x t + chainForcing forced φ t) t) ∧
        (∀ t, HasDerivAt (fun τ ↦ x τ ∘ chainStatePartitionEquiv.symm ∘ Sum.inl)
          ((reindexPartitionMatrix chainDirichletMatrix chainStatePartitionEquiv).toBlocks₁₁ *ᵥ
              (x t ∘ chainStatePartitionEquiv.symm ∘ Sum.inl) +
            (chainForcing forced φ t ∘ chainStatePartitionEquiv.symm ∘ Sum.inl) +
            (reindexPartitionMatrix chainDirichletMatrix chainStatePartitionEquiv).toBlocks₁₂ *ᵥ
              (NormedSpace.exp (t •
                  (reindexPartitionMatrix chainDirichletMatrix
                    chainStatePartitionEquiv).toBlocks₂₂) *ᵥ
                (x₀ ∘ chainStatePartitionEquiv.symm ∘ Sum.inr)) +
            ∫ s in (0 : ℝ)..t,
              (reindexPartitionMatrix chainDirichletMatrix chainStatePartitionEquiv).toBlocks₁₂ *ᵥ
                (NormedSpace.exp (s •
                    (reindexPartitionMatrix chainDirichletMatrix
                      chainStatePartitionEquiv).toBlocks₂₂) *ᵥ
                  ((reindexPartitionMatrix chainDirichletMatrix
                      chainStatePartitionEquiv).toBlocks₂₁ *ᵥ
                      (x (t - s) ∘ chainStatePartitionEquiv.symm ∘ Sum.inl) +
                    (chainForcing forced φ (t - s) ∘
                      chainStatePartitionEquiv.symm ∘ Sum.inr)))) t) ∧
        (∃ M ≥ 0, ∀ {n : ℕ}, 0 < n →
          ‖(∫ s in (0 : ℝ)..chainTFinal,
              mzMemoryIntegrand
                (reindexPartitionMatrix chainDirichletMatrix chainStateFinPartitionEquiv)
                (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
                (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) chainTFinal s) -
              compositeTrapezoidalVec
                (mzMemoryIntegrand
                  (reindexPartitionMatrix chainDirichletMatrix chainStateFinPartitionEquiv)
                  (fun τ ↦ chainForcing forced φ τ ∘ chainStateFinPartitionEquiv.symm)
                  (fun τ ↦ x τ ∘ chainStateFinPartitionEquiv.symm) chainTFinal)
                0 chainTFinal n‖ ≤
            M * chainTFinal ^ 3 / (12 * (n : ℝ) ^ 2)) := by
  intro forced φ x₀
  obtain ⟨x, ⟨hx0, hx⟩, huniq⟩ := existsUnique_chainDirichletODE forced φ x₀
  refine ⟨x, ⟨hx0, hx, fun t ↦ hasDerivAt_chain_resolved_mz chainDirichletMatrix forced φ x₀
    hx0 hx t, ?_⟩, fun y ⟨hy0, hy, _, _⟩ ↦ huniq y ⟨hy0, hy⟩⟩
  exact norm_chainMemory_sub_compositeTrapezoidalVec_le chainDirichletMatrix forced φ hx
    (by norm_num [chainTFinal])

end OscillatorChain

/-! ### 4. Benchmark 2: 2D Damped Wave Equation on `31 × 31` Grid -/

section Wave2DBenchmark

/-- Number of interior grid points `n_x = 31` along the x-axis. -/
def waveNx : ℕ := 31
/-- Number of interior grid points `n_y = 31` along the y-axis. -/
def waveNy : ℕ := 31
/-- Domain length `L_x = 1.0`. -/
def waveLx : ℝ := 1
/-- Domain length `L_y = 1.0`. -/
def waveLy : ℝ := 1
/-- Wave propagation speed `c = 0.5`. -/
def waveSpeed : ℝ := 0.5
/-- Wave damping coefficient `γ = 0.5`. -/
def waveDamping : ℝ := 0.5
/-- Final simulation time `T = 1.0`. -/
def waveTFinal : ℝ := 1
/-- Number of integration time steps `N_t = 10000`. -/
def waveNumSteps : ℕ := 10000
/-- Time step `Δt = 10⁻⁴`. -/
def waveDt : ℝ := 1e-4
/-- Uniform interior grid spacing `h_x = L_x / (n_x + 1)` (`1 / 32`). -/
noncomputable def waveGridStepX : ℝ := waveLx / (waveNx + 1 : ℝ)
/-- Uniform interior grid spacing `h_y = L_y / (n_y + 1)` (`1 / 32`). -/
noncomputable def waveGridStepY : ℝ := waveLy / (waveNy + 1 : ℝ)
/-- Interior x-coordinate grid node `(i + 1) * h_x`. -/
noncomputable def waveGridX (i : Fin waveNx) : ℝ := ((i.1 + 1 : ℕ) : ℝ) * waveGridStepX
/-- Interior y-coordinate grid node `(j + 1) * h_y`. -/
noncomputable def waveGridY (j : Fin waveNy) : ℝ := ((j.1 + 1 : ℕ) : ℝ) * waveGridStepY

/-- Consistency of time step, step count, and final time: `10000 * 10⁻⁴ = 1`. -/
theorem wave_time_horizon : (waveNumSteps : ℝ) * waveDt = waveTFinal := by
  norm_num [waveNumSteps, waveDt, waveTFinal]

/-- Spatial grid cardinality `n = 31 * 31 = 961`. -/
theorem waveGridCard : Fintype.card (Fin waveNy × Fin waveNx) = 961 := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  norm_num [waveNy, waveNx]

/-- Total first-order wave state dimension `2n = 1922`. -/
theorem waveStateCard :
    Fintype.card ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) = 1922 := by
  rw [Fintype.card_sum, waveGridCard]

/-- Unobserved lower-left spatial quadrant `{ (iy, ix) | iy < 15 ∧ ix < 15 }` on the `31 × 31`
grid, corresponding to `(0, 0.5) × (0, 0.5)`. -/
abbrev WaveUnobsSpatial := {p : Fin waveNy × Fin waveNx // p.1.1 < 15 ∧ p.2.1 < 15}

/-- Observed three-quadrant spatial region `¬ (iy < 15 ∧ ix < 15)` on the `31 × 31` grid. -/
abbrev WaveObsSpatial := {p : Fin waveNy × Fin waveNx // ¬ (p.1.1 < 15 ∧ p.2.1 < 15)}

/-- Equivalence showing `WaveUnobsSpatial` selects precisely the interior nodes with
`waveGridY p.1 < 0.5` and `waveGridX p.2 < 0.5`. -/
theorem waveUnobsSpatial_iff_grid_lt_half (p : Fin waveNy × Fin waveNx) :
    (p.1.1 < 15 ∧ p.2.1 < 15) ↔ waveGridY p.1 < 0.5 ∧ waveGridX p.2 < 0.5 := by
  have hy : p.1.1 < 15 ↔ waveGridY p.1 < 0.5 := by
    dsimp only [waveGridY, waveGridStepY, waveLy, waveNy]
    have hnat : p.1.1 < 15 ↔ ((p.1.1 + 1 : ℕ) : ℝ) < 16 := by
      exact_mod_cast show p.1.1 < 15 ↔ p.1.1 + 1 < 16 by omega
    rw [hnat]
    norm_num
    constructor <;> intro h <;> linarith
  have hx : p.2.1 < 15 ↔ waveGridX p.2 < 0.5 := by
    dsimp only [waveGridX, waveGridStepX, waveLx, waveNx]
    have hnat : p.2.1 < 15 ↔ ((p.2.1 + 1 : ℕ) : ℝ) < 16 := by
      exact_mod_cast show p.2.1 < 15 ↔ p.2.1 + 1 < 16 by omega
    rw [hnat]
    norm_num
    constructor <;> intro h <;> linarith
  exact and_congr hy hx

/-- Spatial grid partition equivalence separating the 3 observed quadrants from 1 unobserved. -/
def waveSpatialPartitionEquiv :
    (Fin waveNy × Fin waveNx) ≃ WaveObsSpatial ⊕ WaveUnobsSpatial where
  toFun p := if h : p.1.1 < 15 ∧ p.2.1 < 15 then Sum.inr ⟨p, h⟩ else Sum.inl ⟨p, h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv p := by by_cases h : p.1.1 < 15 ∧ p.2.1 < 15 <;> simp [h]
  right_inv q := by rcases q with ⟨p, hp⟩ | ⟨p, hp⟩ <;> simp [hp]

@[simp, grind =]
theorem waveSpatialPartitionEquiv_apply (p : Fin waveNy × Fin waveNx) :
    waveSpatialPartitionEquiv p =
      if h : p.1.1 < 15 ∧ p.2.1 < 15 then Sum.inr ⟨p, h⟩ else Sum.inl ⟨p, h⟩ := rfl

@[simp, grind =]
theorem waveSpatialPartitionEquiv_symm_apply (q : WaveObsSpatial ⊕ WaveUnobsSpatial) :
    waveSpatialPartitionEquiv.symm q = Sum.elim Subtype.val Subtype.val q := rfl

/-- First-order wave state partition equivalence separating observed and unobserved displacements
and velocities. -/
def waveStatePartitionEquiv :
    ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) ≃
      (WaveObsSpatial ⊕ WaveObsSpatial) ⊕ (WaveUnobsSpatial ⊕ WaveUnobsSpatial) where
  toFun := Sum.elim
    (fun p ↦ if h : p.1.1 < 15 ∧ p.2.1 < 15 then Sum.inr (Sum.inl ⟨p, h⟩)
      else Sum.inl (Sum.inl ⟨p, h⟩))
    (fun p ↦ if h : p.1.1 < 15 ∧ p.2.1 < 15 then Sum.inr (Sum.inr ⟨p, h⟩)
      else Sum.inl (Sum.inr ⟨p, h⟩))
  invFun := Sum.elim
    (Sum.elim (fun p ↦ Sum.inl p.1) (fun p ↦ Sum.inr p.1))
    (Sum.elim (fun p ↦ Sum.inl p.1) (fun p ↦ Sum.inr p.1))
  left_inv x := by rcases x with p | p <;> by_cases h : p.1.1 < 15 ∧ p.2.1 < 15 <;> simp [h]
  right_inv y := by rcases y with (⟨p, hp⟩ | ⟨p, hp⟩) | (⟨p, hp⟩ | ⟨p, hp⟩) <;> simp [hp]

@[simp, grind =]
theorem waveStatePartitionEquiv_apply
    (x : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) :
    waveStatePartitionEquiv x =
      Sum.elim
        (fun p ↦ if h : p.1.1 < 15 ∧ p.2.1 < 15 then Sum.inr (Sum.inl ⟨p, h⟩)
          else Sum.inl (Sum.inl ⟨p, h⟩))
        (fun p ↦ if h : p.1.1 < 15 ∧ p.2.1 < 15 then Sum.inr (Sum.inr ⟨p, h⟩)
          else Sum.inl (Sum.inr ⟨p, h⟩)) x := rfl

@[simp, grind =]
theorem waveStatePartitionEquiv_symm_apply
    (y : (WaveObsSpatial ⊕ WaveObsSpatial) ⊕ (WaveUnobsSpatial ⊕ WaveUnobsSpatial)) :
    waveStatePartitionEquiv.symm y =
      Sum.elim
        (Sum.elim (fun p ↦ Sum.inl p.1) (fun p ↦ Sum.inr p.1))
        (Sum.elim (fun p ↦ Sum.inl p.1) (fun p ↦ Sum.inr p.1)) y := rfl

/-- Explicit index bijection between `WaveUnobsSpatial` and `Fin 15 × Fin 15`. -/
def waveUnobsSpatialEquiv : WaveUnobsSpatial ≃ Fin 15 × Fin 15 where
  toFun p := (⟨p.1.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2⟩)
  invFun q :=
    ⟨(⟨q.1.1, by have := q.1.isLt; dsimp only [waveNy]; omega⟩,
      ⟨q.2.1, by have := q.2.isLt; dsimp only [waveNx]; omega⟩), ⟨q.1.isLt, q.2.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact number of unobserved spatial nodes: `15 * 15 = 225`. -/
theorem card_waveUnobsSpatial : Fintype.card WaveUnobsSpatial = 225 := by
  rw [Fintype.card_congr waveUnobsSpatialEquiv, Fintype.card_prod, Fintype.card_fin]
/-- Exact number of observed spatial nodes across three quadrants: `961 - 225 = 736`. -/
theorem card_waveObsSpatial : Fintype.card WaveObsSpatial = 736 := by
  have hsum : Fintype.card (Fin waveNy × Fin waveNx) =
      Fintype.card WaveObsSpatial + Fintype.card WaveUnobsSpatial := by
    rw [Fintype.card_congr waveSpatialPartitionEquiv, Fintype.card_sum]
  rw [waveGridCard, card_waveUnobsSpatial] at hsum; omega
/-- Exact number of observed position-and-velocity states: `2 * 736 = 1472`. -/
theorem card_waveObsState : Fintype.card (WaveObsSpatial ⊕ WaveObsSpatial) = 1472 := by
  rw [Fintype.card_sum, card_waveObsSpatial]
/-- Exact number of unobserved position-and-velocity states: `2 * 225 = 450`. -/
theorem card_waveUnobsState : Fintype.card (WaveUnobsSpatial ⊕ WaveUnobsSpatial) = 450 := by
  rw [Fintype.card_sum, card_waveUnobsSpatial]
/-- Canonical equivalence identifying the `1472` observed wave states with `Fin 1472`. -/
noncomputable def waveObsFinEquiv : (WaveObsSpatial ⊕ WaveObsSpatial) ≃ Fin 1472 :=
  Fintype.equivFinOfCardEq card_waveObsState
/-- Canonical equivalence identifying the `450` unobserved wave states with `Fin 450`. -/
noncomputable def waveUnobsFinEquiv : (WaveUnobsSpatial ⊕ WaveUnobsSpatial) ≃ Fin 450 :=
  Fintype.equivFinOfCardEq card_waveUnobsState
/-- Flattened `Fin 1472 ⊕ Fin 450` partition equivalence for the 2D damped wave state space. -/
noncomputable def waveStateFinPartitionEquiv :
    ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) ≃ Fin 1472 ⊕ Fin 450 :=
  waveStatePartitionEquiv.trans (Equiv.sumCongr waveObsFinEquiv waveUnobsFinEquiv)
@[simp, grind =]
theorem waveStateFinPartitionEquiv_apply
    (x : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) :
    waveStateFinPartitionEquiv x =
      Equiv.sumCongr waveObsFinEquiv waveUnobsFinEquiv (waveStatePartitionEquiv x) := rfl
@[simp, grind =]
theorem waveStateFinPartitionEquiv_symm_apply (y : Fin 1472 ⊕ Fin 450) :
    waveStateFinPartitionEquiv.symm y =
      waveStatePartitionEquiv.symm ((Equiv.sumCongr waveObsFinEquiv waveUnobsFinEquiv).symm y) :=
  rfl

/-- Five-point discrete Dirichlet Laplacian on the `31 × 31` unit-square grid. -/
noncomputable def waveBenchmarkLaplacian :
    Matrix (Fin waveNy × Fin waveNx) (Fin waveNy × Fin waveNx) ℝ :=
  dirichletLaplacian2D waveNy waveNx waveGridStepY waveGridStepX
theorem waveBenchmarkLaplacian_def :
    waveBenchmarkLaplacian = dirichletLaplacian2D waveNy waveNx waveGridStepY waveGridStepX := rfl
/-- First-order damped 2D wave state matrix `[[0, I], [c² L, -γ I]]` on `1922` states. -/
noncomputable def waveBenchmarkMatrix :
    Matrix ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx))
      ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) ℝ :=
  waveFirstOrderMatrix waveNy waveNx waveGridStepY waveGridStepX waveSpeed waveDamping
theorem waveBenchmarkMatrix_def :
    waveBenchmarkMatrix =
      waveFirstOrderMatrix waveNy waveNx waveGridStepY waveGridStepX waveSpeed waveDamping := rfl
/-- Initial state `(u₀, 0)` for the 2D damped wave benchmark. -/
noncomputable def waveBenchmarkInit :
    (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ :=
  Sum.elim (gaussianPulse2D waveGridX waveGridY) 0
theorem waveBenchmarkInit_def :
    waveBenchmarkInit = Sum.elim (gaussianPulse2D waveGridX waveGridY) 0 := rfl
@[simp, grind =]
theorem waveBenchmarkInit_apply
    (x : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx)) :
    waveBenchmarkInit x = Sum.elim (gaussianPulse2D waveGridX waveGridY) 0 x := rfl
/-- `-waveBenchmarkLaplacian` is symmetric positive definite. -/
theorem posDef_neg_waveBenchmarkLaplacian : (-waveBenchmarkLaplacian).PosDef :=
  posDef_neg_dirichletLaplacian2D waveNy waveNx
    (by norm_num [waveGridStepY, waveLy, waveNy]) (by norm_num [waveGridStepX, waveLx, waveNx])
/-- `-waveBenchmarkMatrix.toBlocks₂₁` is symmetric positive definite. -/
theorem posDef_neg_waveBenchmarkMatrix_toBlocks₂₁ :
    (-waveBenchmarkMatrix.toBlocks₂₁).PosDef := by
  rw [waveBenchmarkMatrix_def, waveFirstOrderMatrix_toBlocks₂₁, ← smul_neg]
  exact posDef_neg_waveBenchmarkLaplacian.smul (by norm_num [waveSpeed])
/-- `-waveBenchmarkMatrix.toBlocks₂₂` is symmetric positive definite. -/
theorem posDef_neg_waveBenchmarkMatrix_toBlocks₂₂ :
    (-waveBenchmarkMatrix.toBlocks₂₂).PosDef := by
  rw [waveBenchmarkMatrix_def, waveFirstOrderMatrix_toBlocks₂₂, neg_neg]
  exact Matrix.PosDef.one.smul (by norm_num [waveDamping])
/-- Bounds on initial displacement and vanishing initial velocity in `waveBenchmarkInit`. -/
theorem waveBenchmarkInit_bounds (p : Fin waveNy × Fin waveNx) :
    0 < waveBenchmarkInit (Sum.inl p) ∧
      waveBenchmarkInit (Sum.inl p) ≤ 1 ∧ waveBenchmarkInit (Sum.inr p) = 0 :=
  ⟨gaussianPulse2D_pos waveGridX waveGridY p, gaussianPulse2D_le_one waveGridX waveGridY p, rfl⟩
/-- Unobserved restriction of `waveBenchmarkInit` under `waveStatePartitionEquiv`. -/
theorem waveBenchmarkInit_unobs_eq :
    waveBenchmarkInit ∘ waveStatePartitionEquiv.symm ∘ Sum.inr =
      Sum.elim (fun p : WaveUnobsSpatial ↦ gaussianPulse2D waveGridX waveGridY p.1) 0 := by
  ext (p | p) <;> rfl
/-- Global existence and uniqueness for the `1922`-state 2D damped wave ODE. -/
theorem existsUnique_waveBenchmarkODE :
    ∃! x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ),
      x 0 = waveBenchmarkInit ∧ ∀ t, HasDerivAt x (waveBenchmarkMatrix *ᵥ x t) t := by
  simpa only [add_zero] using
    existsUnique_affineLinearODE_matrix waveBenchmarkMatrix 0 waveBenchmarkInit

private lemma hasDerivAt_waveBenchmark_fin_comp
    {x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ)}
    (hx : ∀ τ, HasDerivAt x (waveBenchmarkMatrix *ᵥ x τ) τ) (τ : ℝ) :
    HasDerivAt (fun s ↦ x s ∘ waveStateFinPartitionEquiv.symm)
      (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv *ᵥ
          (x τ ∘ waveStateFinPartitionEquiv.symm) + 0) τ :=
  hasDerivAt_reindexPartition_comp waveBenchmarkMatrix waveStateFinPartitionEquiv
    (b := (0 : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ)))
    (fun s ↦ by simpa only [Pi.zero_apply, add_zero] using hx s) τ

/-- **Exact 1472-state resolved MZ equation for the 2D damped wave benchmark** with vanishing
unobserved initial velocity in the noise term. -/
theorem hasDerivAt_waveBenchmark_resolved_mz
    {x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ)}
    (hx0 : x 0 = waveBenchmarkInit) (hx : ∀ τ, HasDerivAt x (waveBenchmarkMatrix *ᵥ x τ) τ)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ waveStatePartitionEquiv.symm ∘ Sum.inl)
      ((reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv).toBlocks₁₁ *ᵥ
          (x t ∘ waveStatePartitionEquiv.symm ∘ Sum.inl) +
        (reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (t •
              (reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv).toBlocks₂₂) *ᵥ
            Sum.elim (fun p : WaveUnobsSpatial ↦ gaussianPulse2D waveGridX waveGridY p.1) 0) +
        ∫ s in (0 : ℝ)..t, linearMemoryKernelMatrix
            (reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv) s *ᵥ
          (x (t - s) ∘ waveStatePartitionEquiv.symm ∘ Sum.inl)) t := by
  have hmz := hasDerivAt_resolved_matrixMZ_split_equiv waveBenchmarkMatrix
    waveStatePartitionEquiv 0 waveBenchmarkInit hx0
    (fun τ ↦ by simpa only [add_zero] using hx τ) t
  refine hmz.congr_deriv ?_
  rw [show (0 : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ) ∘
      waveStatePartitionEquiv.symm ∘ Sum.inl = 0 from rfl,
    show (0 : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ) ∘
      waveStatePartitionEquiv.symm ∘ Sum.inr = 0 from rfl, waveBenchmarkInit_unobs_eq]
  simp only [Matrix.mulVec_zero, add_zero, intervalIntegral.integral_zero]

/-- **Exact `Fin 1472`-indexed MZ equation for the 2D damped wave benchmark**. -/
theorem hasDerivAt_waveBenchmark_resolved_mz_fin
    {x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ)}
    (hx0 : x 0 = waveBenchmarkInit) (hx : ∀ τ, HasDerivAt x (waveBenchmarkMatrix *ᵥ x τ) τ)
    (t : ℝ) :
    HasDerivAt (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm ∘ Sum.inl)
      ((reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv).toBlocks₁₁ *ᵥ
          (x t ∘ waveStateFinPartitionEquiv.symm ∘ Sum.inl) +
        (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv).toBlocks₁₂ *ᵥ
          (NormedSpace.exp (t •
              (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv).toBlocks₂₂) *ᵥ
            (waveBenchmarkInit ∘ waveStateFinPartitionEquiv.symm ∘ Sum.inr)) +
        ∫ s in (0 : ℝ)..t,
          mzMemoryIntegrand (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
            0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t s) t := by
  have hmz := hasDerivAt_resolved_matrixMZ_split_equiv waveBenchmarkMatrix
    waveStateFinPartitionEquiv 0 waveBenchmarkInit hx0
    (fun τ ↦ by simpa only [add_zero] using hx τ) t
  refine hmz.congr_deriv ?_
  have hint :
      (fun s ↦ linearMemoryKernelMatrix
          (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv) s *ᵥ
          (x (t - s) ∘ waveStateFinPartitionEquiv.symm ∘ Sum.inl)) =
        mzMemoryIntegrand (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
          0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t := by
    funext s
    exact (mzMemoryIntegrand_zero_forcing
      (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
      (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t s).symm
  rw [show (0 : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ) ∘
      waveStateFinPartitionEquiv.symm ∘ Sum.inl = 0 from rfl,
    show (0 : (Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ) ∘
      waveStateFinPartitionEquiv.symm ∘ Sum.inr = 0 from rfl, hint]
  simp only [Matrix.mulVec_zero, add_zero, intervalIntegral.integral_zero]

/-- **Trapezoidal quadrature convergence for the 2D damped wave MZ memory integral**. -/
theorem tendsto_compositeTrapezoidalVec_waveMemory
    {x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ)}
    (hx : ∀ τ, HasDerivAt x (waveBenchmarkMatrix *ᵥ x τ) τ) (t : ℝ) :
    Tendsto (fun n ↦ compositeTrapezoidalVec
        (mzMemoryIntegrand (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
          0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t) 0 t n) atTop
      (nhds (∫ s in (0 : ℝ)..t, mzMemoryIntegrand
        (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
        0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t s)) :=
  tendsto_compositeTrapezoidalVec_mzMemory
    (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv) 0
    (hasDerivAt_waveBenchmark_fin_comp hx) t

/-- **$O(h^2)$ composite trapezoidal error bound for the 2D damped wave MZ memory integral**. -/
theorem norm_waveMemory_sub_compositeTrapezoidalVec_le
    {x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ)}
    (hx : ∀ τ, HasDerivAt x (waveBenchmarkMatrix *ᵥ x τ) τ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ M ≥ 0, ∀ {n : ℕ}, 0 < n →
      ‖(∫ s in (0 : ℝ)..t, mzMemoryIntegrand
          (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
          0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t s) -
          compositeTrapezoidalVec (mzMemoryIntegrand
            (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
            0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) t) 0 t n‖ ≤
        M * t ^ 3 / (12 * (n : ℝ) ^ 2) :=
  norm_mzMemory_sub_compositeTrapezoidalVec_le
    (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv) 0
    (hasDerivAt_waveBenchmark_fin_comp hx) ht

/-- Non-degenerate joint benchmark witness for the `31 × 31` 2D damped wave equation, verifying
simultaneous ODE existence/uniqueness, exact 1472-state MZ evolution, and the `O(h^2)`
trapezoidal quadrature error bound on `[0, waveTFinal]`. -/
theorem existsUnique_waveBenchmark_mz_witness :
    ∃! x : ℝ → ((Fin waveNy × Fin waveNx) ⊕ (Fin waveNy × Fin waveNx) → ℝ),
      x 0 = waveBenchmarkInit ∧
        (∀ t, HasDerivAt x (waveBenchmarkMatrix *ᵥ x t) t) ∧
        (∀ t, HasDerivAt (fun τ ↦ x τ ∘ waveStatePartitionEquiv.symm ∘ Sum.inl)
          ((reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv).toBlocks₁₁ *ᵥ
              (x t ∘ waveStatePartitionEquiv.symm ∘ Sum.inl) +
            (reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv).toBlocks₁₂ *ᵥ
              (NormedSpace.exp (t •
                  (reindexPartitionMatrix waveBenchmarkMatrix
                    waveStatePartitionEquiv).toBlocks₂₂) *ᵥ
                Sum.elim
                  (fun p : WaveUnobsSpatial ↦ gaussianPulse2D waveGridX waveGridY p.1) 0) +
            ∫ s in (0 : ℝ)..t, linearMemoryKernelMatrix
                (reindexPartitionMatrix waveBenchmarkMatrix waveStatePartitionEquiv) s *ᵥ
              (x (t - s) ∘ waveStatePartitionEquiv.symm ∘ Sum.inl)) t) ∧
        (∃ M ≥ 0, ∀ {n : ℕ}, 0 < n →
          ‖(∫ s in (0 : ℝ)..waveTFinal, mzMemoryIntegrand
              (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
              0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) waveTFinal s) -
              compositeTrapezoidalVec (mzMemoryIntegrand
                (reindexPartitionMatrix waveBenchmarkMatrix waveStateFinPartitionEquiv)
                0 (fun τ ↦ x τ ∘ waveStateFinPartitionEquiv.symm) waveTFinal)
                0 waveTFinal n‖ ≤
            M * waveTFinal ^ 3 / (12 * (n : ℝ) ^ 2)) := by
  obtain ⟨x, ⟨hx0, hx⟩, huniq⟩ := existsUnique_waveBenchmarkODE
  refine ⟨x, ⟨hx0, hx, fun t ↦ hasDerivAt_waveBenchmark_resolved_mz hx0 hx t, ?_⟩,
    fun y ⟨hy0, hy, _, _⟩ ↦ huniq y ⟨hy0, hy⟩⟩
  exact norm_waveMemory_sub_compositeTrapezoidalVec_le hx (by norm_num [waveTFinal])

end Wave2DBenchmark

end Papers.arxiv_2606_23341

end
