module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew LeDuc, "An RKHS Framework for Fixed
   Effects in Permanental Process Models", arXiv:2608.17908, https://arxiv.org/abs/2608.17908.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import Papers.arxiv_2608_17908.KernelIntegral

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import PaperLib.NumericalAnalysis.Approximation.Kernel

/-!
# Resolvent $A = c K + \gamma I$ and Baseline Equivalent Kernel $r_0$

Formalization of the resolvent $A = c K + \gamma I$ and baseline equivalent kernel $r_0$ from
Section 2.2 and Section 2.3 of `arXiv:2608.17908v3`:

1. **Resolvent on $L^2(\Omega, \mu)$ and $C(\Omega)$**: `shiftedKernelEquiv` ($A = c K + \gamma I$),
   its continuous-function inverse `shiftedKernelContInvCLM` ($A^{-1} : C(\Omega) \to C(\Omega)$),
   and compatibility with `ContinuousMap.toLp`.
2. **Baseline equivalent kernel $R_0$ and $r_0$**: `equivKernelZeroCLM` ($R_0 = K A^{-1}$),
   `equivKernelZeroCont` ($r_0$), symmetry, positive semidefiniteness, integral-operator
   identification, function-space coincidence with $\mathcal{H}_K$, and the exact norm identity
   $\|u\|_{R_0}^2 = c \|u\|_{L^2}^2 + \gamma \|u\|_K^2$.

## Main declarations

* `Papers.arxiv_2608_17908.shiftedKernelEquiv`,
  `Papers.arxiv_2608_17908.shiftedKernelContInvCLM`,
  `Papers.arxiv_2608_17908.toLp_shiftedKernelContInvCLM`.
* `Papers.arxiv_2608_17908.equivKernelZeroCLM`,
  `Papers.arxiv_2608_17908.equivKernelZeroCLM_eq_sub`,
  `Papers.arxiv_2608_17908.isPositive_equivKernelZeroCLM`,
  `Papers.arxiv_2608_17908.isSelfAdjoint_equivKernelZeroCLM`.
* `Papers.arxiv_2608_17908.equivKernelZeroCont`,
  `Papers.arxiv_2608_17908.equivKernelZeroCont_eq_inner_rkhs`,
  `Papers.arxiv_2608_17908.equivKernelZeroCont_symm`,
  `Papers.arxiv_2608_17908.equivKernelZeroCont_posSemidef`,
  `Papers.arxiv_2608_17908.kernelContCLM_equivKernelZeroCont`,
  `Papers.arxiv_2608_17908.kernelLpCLM_equivKernelZeroCont`,
  `Papers.arxiv_2608_17908.exists_coe_eq_equivKernelZeroCont_iff`,
  `Papers.arxiv_2608_17908.norm_sq_equivKernelZeroCont_eq`.

## Source correspondence

* `arXiv:2608.17908v3`:
  - Section 2.2 (Eq. (2.6)): `equivKernelZeroCLM`, `equivKernelZeroCont`,
    `exists_coe_eq_equivKernelZeroCont_iff`, `norm_sq_equivKernelZeroCont_eq`.
  - Section 2.3 (Proposition 2.1 proof): `shiftedKernelEquiv`,
    `shiftedKernelContInvCLM`, `equivKernelZeroCLM_eq_sub`,
    `c_kernelContCLM_add_gamma_shiftedKernelContInvCLM`.
-/

namespace Papers.arxiv_2608_17908

public section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace Matrix

noncomputable section

section ResolventAndR0

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

/-- The shifted boundedly invertible operator `A = c • K + γ • I` on `Lp ℝ 2 μ` for `0 < c`,
`0 < γ`, and positive semidefinite `k : C(Ω × Ω, ℝ)`. -/
def shiftedKernelEquiv (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    Lp ℝ 2 μ ≃L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.posAddSmulEquiv (c • kernelLpCLM k μ)
    ((isPositive_kernelLpCLM μ k hk).smul_of_nonneg hc.le) hγ

/-- Unfolding formula for `shiftedKernelEquiv`. -/
theorem shiftedKernelEquiv_def (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    shiftedKernelEquiv c γ k hk μ hc hγ =
      ContinuousLinearMap.posAddSmulEquiv (c • kernelLpCLM k μ)
        ((isPositive_kernelLpCLM μ k hk).smul_of_nonneg hc.le) hγ := by
  rfl

/-- Evaluation formula for `shiftedKernelEquiv`. -/
@[simp, grind =]
theorem shiftedKernelEquiv_apply (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (h : Lp ℝ 2 μ) :
    shiftedKernelEquiv c γ k hk μ hc hγ h = c • kernelLpCLM k μ h + γ • h := by
  rw [shiftedKernelEquiv_def, ContinuousLinearMap.posAddSmulEquiv_apply, smul_apply]

/-- Positivity of `shiftedKernelEquiv c γ k hk μ hc hγ` on `Lp ℝ 2 μ`. -/
theorem isPositive_shiftedKernelEquiv (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    (shiftedKernelEquiv c γ k hk μ hc hγ).toContinuousLinearMap.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u w
    change ⟪shiftedKernelEquiv c γ k hk μ hc hγ u, w⟫_ℝ =
      ⟪u, shiftedKernelEquiv c γ k hk μ hc hγ w⟫_ℝ
    simp only [shiftedKernelEquiv_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    have hsym := (isSelfAdjoint_kernelLpCLM μ k hk).isSymmetric u w
    change ⟪kernelLpCLM k μ u, w⟫_ℝ = ⟪u, kernelLpCLM k μ w⟫_ℝ at hsym
    rw [hsym, real_inner_comm w u]
  · rw [RCLike.nonneg_iff, RCLike.re_to_real]
    refine ⟨?_, rfl⟩
    change 0 ≤ ⟪shiftedKernelEquiv c γ k hk μ hc hγ v, v⟫_ℝ
    rw [shiftedKernelEquiv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hKv : 0 ≤ c * ⟪kernelLpCLM k μ v, v⟫_ℝ :=
      mul_nonneg hc.le ((isPositive_kernelLpCLM μ k hk).re_inner_nonneg_left v)
    positivity

/-- Lower coercivity of `shiftedKernelEquiv`: `γ * ‖v‖^2 ≤ ⟪A v, v⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_shiftedKernelEquiv (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (v : Lp ℝ 2 μ) :
    γ * ‖v‖ ^ 2 ≤ ⟪shiftedKernelEquiv c γ k hk μ hc hγ v, v⟫_ℝ := by
  have hKv : 0 ≤ c * ⟪kernelLpCLM k μ v, v⟫_ℝ := by
    have hpos := (isPositive_kernelLpCLM μ k hk).smul_of_nonneg hc.le
    simpa [smul_apply, real_inner_smul_left] using hpos.re_inner_nonneg_left v
  rw [shiftedKernelEquiv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith

/-- Self-adjointness of `(shiftedKernelEquiv c γ k hk μ hc hγ).symm`. -/
theorem isSelfAdjoint_shiftedKernelEquiv_symm (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    IsSelfAdjoint (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap :=
  ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm (c • kernelLpCLM k μ)
    ((isPositive_kernelLpCLM μ k hk).smul_of_nonneg hc.le) hγ

/-- Strict coercivity of the inverse resolvent `A⁻¹`:
there exists `m > 0` such that `m * ‖v‖^2 ≤ ⟪A⁻¹ v, v⟫_ℝ` for all `v : Lp ℝ 2 μ`. -/
theorem exists_pos_mul_norm_sq_le_inner_shiftedKernelEquiv_symm (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    ∃ m > 0, ∀ v : Lp ℝ 2 μ,
      m * ‖v‖ ^ 2 ≤ ⟪(shiftedKernelEquiv c γ k hk μ hc hγ).symm v, v⟫_ℝ := by
  by_cases hnt : Nontrivial (Lp ℝ 2 μ)
  · have := hnt
    set A := shiftedKernelEquiv c γ k hk μ hc hγ
    have hA_pos : 0 < ‖A.toContinuousLinearMap‖ := by
      obtain ⟨v, hv⟩ := exists_ne (0 : Lp ℝ 2 μ)
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : γ * ‖v‖ ^ 2 ≤ ‖A v‖ * ‖v‖ := by
        calc γ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ :=
              mul_norm_sq_le_inner_shiftedKernelEquiv c γ k hk μ hc hγ v
          _ ≤ |⟪A v, v⟫_ℝ| := le_abs_self _
          _ ≤ ‖A v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      have h2 : γ * ‖v‖ ≤ ‖A v‖ := by nlinarith
      have h3 : ‖A v‖ ≤ ‖A.toContinuousLinearMap‖ * ‖v‖ := A.toContinuousLinearMap.le_opNorm v
      nlinarith
    refine ⟨γ / ‖A.toContinuousLinearMap‖ ^ 2, by positivity, fun v ↦ ?_⟩
    set u := A.symm v
    have huv : v = A u := (A.apply_symm_apply v).symm
    have hv_le : ‖v‖ ≤ ‖A.toContinuousLinearMap‖ * ‖u‖ := by
      rw [huv]
      exact A.toContinuousLinearMap.le_opNorm u
    have hv_sq : ‖v‖ ^ 2 ≤ ‖A.toContinuousLinearMap‖ ^ 2 * ‖u‖ ^ 2 := by
      calc ‖v‖ ^ 2 ≤ (‖A.toContinuousLinearMap‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hv_le 2
        _ = ‖A.toContinuousLinearMap‖ ^ 2 * ‖u‖ ^ 2 := by ring
    have hcoer := mul_norm_sq_le_inner_shiftedKernelEquiv c γ k hk μ hc hγ u
    have hinner : ⟪A.symm v, v⟫_ℝ = ⟪A u, u⟫_ℝ := by
      rw [huv, real_inner_comm, A.symm_apply_apply]
    rw [hinner, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hA_pos)]
    calc γ * ‖v‖ ^ 2 ≤ γ * (‖A.toContinuousLinearMap‖ ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv_sq hγ.le
      _ = (γ * ‖u‖ ^ 2) * ‖A.toContinuousLinearMap‖ ^ 2 := by ring
      _ ≤ ⟪A u, u⟫_ℝ * ‖A.toContinuousLinearMap‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoer (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨1, one_pos, fun v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]

/-- Continuous-function realization of `A⁻¹ : C(Ω, ℝ) →L[ℝ] C(Ω, ℝ)` given by
`g ↦ γ⁻¹ • (g - c • kernelContCLM k μ (A⁻¹ (g.toLp 2 μ ℝ)))`. -/
def shiftedKernelContInvCLM (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    C(Ω, ℝ) →L[ℝ] C(Ω, ℝ) :=
  γ⁻¹ • (ContinuousLinearMap.id ℝ C(Ω, ℝ) -
    c • ((kernelContCLM k μ).comp
      ((shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap.comp
        (ContinuousMap.toLp 2 μ ℝ))))

/-- Unfolding formula for `shiftedKernelContInvCLM`. -/
theorem shiftedKernelContInvCLM_def (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (g : C(Ω, ℝ)) :
    shiftedKernelContInvCLM c γ k hk μ hc hγ g =
      γ⁻¹ • (g - c • kernelContCLM k μ
        ((shiftedKernelEquiv c γ k hk μ hc hγ).symm (g.toLp 2 μ ℝ))) := by
  rfl

/-- Pointwise evaluation of `shiftedKernelContInvCLM`. -/
@[simp, grind =]
theorem shiftedKernelContInvCLM_apply (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (g : C(Ω, ℝ)) (s : Ω) :
    shiftedKernelContInvCLM c γ k hk μ hc hγ g s =
      γ⁻¹ * (g s - c * kernelContCLM k μ
        ((shiftedKernelEquiv c γ k hk μ hc hγ).symm (g.toLp 2 μ ℝ)) s) := by
  rw [shiftedKernelContInvCLM_def]
  simp

/-- Embedding `shiftedKernelContInvCLM ... g` into $L^2(\Omega, \mu)$ recovers
`(shiftedKernelEquiv ...).symm (g.toLp 2 μ ℝ)`. -/
theorem toLp_shiftedKernelContInvCLM (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (g : C(Ω, ℝ)) :
    (shiftedKernelContInvCLM c γ k hk μ hc hγ g).toLp 2 μ ℝ =
      (shiftedKernelEquiv c γ k hk μ hc hγ).symm (g.toLp 2 μ ℝ) := by
  set A := shiftedKernelEquiv c γ k hk μ hc hγ
  set h : Lp ℝ 2 μ := A.symm (g.toLp 2 μ ℝ)
  have hA : c • kernelLpCLM k μ h + γ • h = g.toLp 2 μ ℝ := by
    have h1 : A h = g.toLp 2 μ ℝ := A.apply_symm_apply _
    rwa [shiftedKernelEquiv_apply] at h1
  rw [shiftedKernelContInvCLM_def, map_smul, map_sub, map_smul, toLp_kernelContCLM]
  have hsub : g.toLp 2 μ ℝ - c • kernelLpCLM k μ h = γ • h := by
    rw [← hA]; abel
  rw [hsub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]

/-- Fundamental resolvent relation in `C(Ω, ℝ)`:
`c • kernelContCLM k μ (A⁻¹ (g.toLp 2 μ ℝ)) + γ • shiftedKernelContInvCLM ... g = g`. -/
theorem c_kernelContCLM_add_gamma_shiftedKernelContInvCLM (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (g : C(Ω, ℝ)) :
    c • kernelContCLM k μ ((shiftedKernelEquiv c γ k hk μ hc hγ).symm (g.toLp 2 μ ℝ)) +
      γ • shiftedKernelContInvCLM c γ k hk μ hc hγ g = g := by
  rw [shiftedKernelContInvCLM_def, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  abel

/-- Baseline equivalent kernel operator `R₀ = K ∘L (c K + γ I)⁻¹` on `Lp ℝ 2 μ`. -/
def equivKernelZeroCLM (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (kernelLpCLM k μ).comp (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap

/-- Unfolding formula for `equivKernelZeroCLM`. -/
theorem equivKernelZeroCLM_def (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    equivKernelZeroCLM c γ k hk μ hc hγ =
      (kernelLpCLM k μ).comp
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap := by
  rfl

/-- Evaluation formula for `equivKernelZeroCLM`. -/
@[simp, grind =]
theorem equivKernelZeroCLM_apply (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (h : Lp ℝ 2 μ) :
    equivKernelZeroCLM c γ k hk μ hc hγ h =
      kernelLpCLM k μ ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h) := by
  rfl

/-- Algebraic resolvent identity `R₀ = c⁻¹ • (1 - γ • A⁻¹)`. -/
theorem equivKernelZeroCLM_eq_sub (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    equivKernelZeroCLM c γ k hk μ hc hγ =
      c⁻¹ • (1 - γ • (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap) := by
  ext1 h
  set A := shiftedKernelEquiv c γ k hk μ hc hγ
  set u := A.symm h
  have hA : c • kernelLpCLM k μ u + γ • u = h := by
    have h1 := A.apply_symm_apply h
    rwa [shiftedKernelEquiv_apply] at h1
  have hsub : h - γ • u = c • kernelLpCLM k μ u := by
    rw [← hA]; abel
  rw [equivKernelZeroCLM_apply]
  simp only [smul_apply, sub_apply, one_apply_eq_self]
  change kernelLpCLM k μ u = c⁻¹ • (h - γ • u)
  rw [hsub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-- The baseline equivalent kernel operator `equivKernelZeroCLM` is positive on `Lp ℝ 2 μ`. -/
theorem isPositive_equivKernelZeroCLM (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    (equivKernelZeroCLM c γ k hk μ hc hγ).IsPositive := by
  have hpos := ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm
    (c • kernelLpCLM k μ) ((isPositive_kernelLpCLM μ k hk).smul_of_nonneg hc.le) hγ
  have hmul : equivKernelZeroCLM c γ k hk μ hc hγ =
      c⁻¹ • ((c • kernelLpCLM k μ).comp
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm.toContinuousLinearMap) := by
    ext h
    simp [equivKernelZeroCLM_apply, smul_smul, inv_mul_cancel₀ hc.ne']
  rw [hmul]
  exact hpos.smul_of_nonneg (inv_nonneg.mpr hc.le)

/-- The baseline equivalent kernel operator `equivKernelZeroCLM` is self-adjoint on
`Lp ℝ 2 μ`. -/
theorem isSelfAdjoint_equivKernelZeroCLM (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    IsSelfAdjoint (equivKernelZeroCLM c γ k hk μ hc hγ) :=
  (isPositive_equivKernelZeroCLM c γ k hk μ hc hγ).isSelfAdjoint

/-- Continuity of the kernel function `(s, t) ↦ (A⁻¹ k(s, ·))(t)`. -/
theorem continuous_equivKernelZeroCont (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    Continuous (fun p : Ω × Ω ↦ shiftedKernelContInvCLM c γ k hk μ hc hγ (k.curry p.1) p.2) := by
  have heq : (fun p : Ω × Ω ↦ shiftedKernelContInvCLM c γ k hk μ hc hγ (k.curry p.1) p.2) =
      fun p : Ω × Ω ↦ γ⁻¹ * (k p - c * ⟪(k.curry p.2).toLp 2 μ ℝ,
        (shiftedKernelEquiv c γ k hk μ hc hγ).symm ((k.curry p.1).toLp 2 μ ℝ)⟫_ℝ) := by
    ext p
    rw [shiftedKernelContInvCLM_apply, ContinuousMap.curry_apply, kernelContCLM_apply_eq_inner]
  rw [heq]
  have hcur : Continuous (fun s : Ω ↦ (k.curry s).toLp 2 μ ℝ) :=
    (ContinuousMap.toLp 2 μ ℝ).continuous.comp k.curry.continuous
  have hfst : Continuous (fun p : Ω × Ω ↦
      (shiftedKernelEquiv c γ k hk μ hc hγ).symm ((k.curry p.1).toLp 2 μ ℝ)) :=
    (shiftedKernelEquiv c γ k hk μ hc hγ).symm.continuous.comp (hcur.comp continuous_fst)
  have hsnd : Continuous (fun p : Ω × Ω ↦ (k.curry p.2).toLp 2 μ ℝ) :=
    hcur.comp continuous_snd
  exact continuous_const.mul (k.continuous.sub (continuous_const.mul (hsnd.inner hfst)))

/-- Continuous baseline equivalent kernel `r₀ : C(Ω × Ω, ℝ)` defined by
`(s, t) ↦ (A⁻¹ k(s, ·))(t)`. -/
def equivKernelZeroCont (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    C(Ω × Ω, ℝ) :=
  ⟨fun p ↦ shiftedKernelContInvCLM c γ k hk μ hc hγ (k.curry p.1) p.2,
    continuous_equivKernelZeroCont c γ k hk μ hc hγ⟩

/-- Unfolding formula for `equivKernelZeroCont`. -/
theorem equivKernelZeroCont_def (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    equivKernelZeroCont c γ k hk μ hc hγ =
      ⟨fun p ↦ shiftedKernelContInvCLM c γ k hk μ hc hγ (k.curry p.1) p.2,
        continuous_equivKernelZeroCont c γ k hk μ hc hγ⟩ := by
  rfl

/-- Pointwise evaluation of `equivKernelZeroCont`. -/
@[simp, grind =]
theorem equivKernelZeroCont_apply (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (s t : Ω) :
    equivKernelZeroCont c γ k hk μ hc hγ (s, t) =
      shiftedKernelContInvCLM c γ k hk μ hc hγ (k.curry s) t := by
  rfl

omit [SecondCountableTopology Ω] in
/-- Positivity of `c • (S* ∘ S)` on any RKHS `H_K` for `0 < c`. -/
theorem isPositive_smul_adjoint_comp_rkhsToLpCLM {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) {c : ℝ} (hc : 0 < c) :
    (c • ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint.comp
      (rkhsToLpCLM (H_K := H_K) μ hk_eq))).IsPositive :=
  (isPositive_adjoint_comp (rkhsToLpCLM (H_K := H_K) μ hk_eq)).smul_of_nonneg hc.le

/-- Operator representation of `equivKernelZeroCont` in any RKHS `H_K` with kernel `k`:
`equivKernelZeroCont c γ k hk μ hc hγ (s, t) = ⟪kerFun H_K t 1, B_K⁻¹ (kerFun H_K s 1)⟫_ℝ`
where `B_K = c (S* S) + γ I`. -/
theorem equivKernelZeroCont_eq_inner_rkhs {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (s t : Ω) :
    equivKernelZeroCont c γ k hk μ hc hγ (s, t) =
      ⟪RKHS.kerFun H_K t 1,
        (ContinuousLinearMap.posAddSmulEquiv
          (c • ((rkhsToLpCLM (H_K := H_K) μ hk_eq).adjoint.comp
            (rkhsToLpCLM (H_K := H_K) μ hk_eq)))
          (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ).symm
          (RKHS.kerFun H_K s 1)⟫_ℝ := by
  set S := rkhsToLpCLM (H_K := H_K) μ hk_eq
  set T_K := S.adjoint.comp S
  set B_K := ContinuousLinearMap.posAddSmulEquiv (c • T_K)
    (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ
  set A := shiftedKernelEquiv c γ k hk μ hc hγ
  have hS_ker (x : Ω) : S (RKHS.kerFun H_K x 1) = (k.curry x).toLp 2 μ ℝ := by
    rw [rkhsToLpCLM_apply, rkhsToContCLM_kerFun_one hk_eq x]
  have h_intertwine : A.toContinuousLinearMap.comp S = S.comp B_K.toContinuousLinearMap := by
    ext1 g
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change A (S g) = S (B_K g)
    rw [shiftedKernelEquiv_apply, ContinuousLinearMap.posAddSmulEquiv_apply, smul_apply,
      map_add, map_smul, map_smul, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc,
      rkhsToLpCLM_comp_adjoint (H_K := H_K) μ hk_eq]
  have h_symm_intertwine (u : H_K) : A.symm (S u) = S (B_K.symm u) := by
    apply A.injective
    rw [A.apply_symm_apply]
    have h := congrArg (fun T : H_K →L[ℝ] Lp ℝ 2 μ ↦ T (B_K.symm u)) h_intertwine
    simpa [ContinuousLinearMap.comp_apply] using h.symm
  have h_inv_inner : kernelContCLM k μ (A.symm ((k.curry s).toLp 2 μ ℝ)) t =
      ⟪RKHS.kerFun H_K t 1, T_K (B_K.symm (RKHS.kerFun H_K s 1))⟫_ℝ := by
    rw [kernelContCLM_apply_eq_inner, ← hS_ker t, ← hS_ker s, h_symm_intertwine,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hk_inner : k (s, t) = ⟪RKHS.kerFun H_K t 1, RKHS.kerFun H_K s 1⟫_ℝ := by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, RKHS.kerFun_apply, hk_eq,
      symm_of_scalar_rkhs_kernel_eq hk_eq]
  set w := B_K.symm (RKHS.kerFun H_K s 1)
  have hB_eq : c • T_K w + γ • w = RKHS.kerFun H_K s 1 := by
    have h1 := B_K.apply_symm_apply (RKHS.kerFun H_K s 1)
    rwa [ContinuousLinearMap.posAddSmulEquiv_apply, smul_apply] at h1
  have h_solve : γ⁻¹ • (RKHS.kerFun H_K s 1 - c • T_K w) = w := by
    have hsub : RKHS.kerFun H_K s 1 - c • T_K w = γ • w := by
      rw [← hB_eq]; abel
    rw [hsub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  rw [equivKernelZeroCont_apply, shiftedKernelContInvCLM_apply, ContinuousMap.curry_apply,
    h_inv_inner, hk_inner]
  calc γ⁻¹ * (⟪RKHS.kerFun H_K t 1, RKHS.kerFun H_K s 1⟫_ℝ -
          c * ⟪RKHS.kerFun H_K t 1, T_K w⟫_ℝ)
      = ⟪RKHS.kerFun H_K t 1, γ⁻¹ • (RKHS.kerFun H_K s 1 - c • T_K w)⟫_ℝ := by
          rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    _ = ⟪RKHS.kerFun H_K t 1, w⟫_ℝ := by rw [h_solve]

/-- Symmetry of `equivKernelZeroCont`. -/
theorem equivKernelZeroCont_symm (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (s t : Ω) :
    equivKernelZeroCont c γ k hk μ hc hγ (s, t) =
      equivKernelZeroCont c γ k hk μ hc hγ (t, s) := by
  let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
  rw [equivKernelZeroCont_eq_inner_rkhs c γ k hk μ hc hγ hk.rkhs_kernel_one s t,
    equivKernelZeroCont_eq_inner_rkhs c γ k hk μ hc hγ hk.rkhs_kernel_one t s]
  have hsym := ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm
    (c • ((rkhsToLpCLM (H_K := hk.KolmogorovSpace) μ hk.rkhs_kernel_one).adjoint.comp
      (rkhsToLpCLM (H_K := hk.KolmogorovSpace) μ hk.rkhs_kernel_one)))
    (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk.rkhs_kernel_one hc) hγ
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsym
  rw [real_inner_comm]
  exact hsym _ _

private lemma equivKernelZeroCont_eq_inner_phi {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) (s t : Ω) :
    let S := rkhsToLpCLM (H_K := H_K) μ hk_eq
    let B_K := ContinuousLinearMap.posAddSmulEquiv (c • (S.adjoint.comp S))
      (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ
    let Φ : H_K →L[ℝ] WithLp 2 (Lp ℝ 2 μ × H_K) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) H_K).symm.toContinuousLinearMap.comp
        ((Real.sqrt c • S).prod (Real.sqrt γ • ContinuousLinearMap.id ℝ H_K))
    equivKernelZeroCont c γ k hk μ hc hγ (s, t) =
      ⟪Φ (B_K.symm (RKHS.kerFun H_K t 1)), Φ (B_K.symm (RKHS.kerFun H_K s 1))⟫_ℝ := by
  intro S B_K Φ
  have hΦ_inner (g₁ g₂ : H_K) : ⟪Φ g₁, Φ g₂⟫_ℝ = ⟪g₁, B_K g₂⟫_ℝ := by
    have hΦg (g : H_K) : Φ g = WithLp.toLp 2 (Real.sqrt c • S g, Real.sqrt γ • g) := rfl
    rw [hΦg g₁, hΦg g₂, WithLp.prod_inner_apply]
    simp only [real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, Real.mul_self_sqrt hc.le, Real.mul_self_sqrt hγ.le]
    rw [ContinuousLinearMap.posAddSmulEquiv_apply, smul_apply,
      ContinuousLinearMap.comp_apply, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
  have hsym := ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm
    (c • (S.adjoint.comp S)) (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsym
  rw [equivKernelZeroCont_eq_inner_rkhs c γ k hk μ hc hγ hk_eq s t, real_inner_comm]
  have h1 : ⟪B_K.symm (RKHS.kerFun H_K s 1), RKHS.kerFun H_K t 1⟫_ℝ =
      ⟪RKHS.kerFun H_K s 1, B_K.symm (RKHS.kerFun H_K t 1)⟫_ℝ := hsym _ _
  rw [h1, real_inner_comm,
    hΦ_inner (B_K.symm (RKHS.kerFun H_K t 1)) (B_K.symm (RKHS.kerFun H_K s 1)),
    B_K.apply_symm_apply]

/-- The continuous baseline equivalent kernel `equivKernelZeroCont` is positive semidefinite. -/
theorem equivKernelZeroCont_posSemidef (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    Matrix.PosSemidef (fun s t ↦ equivKernelZeroCont c γ k hk μ hc hγ (s, t)) := by
  let : RKHS ℝ hk.KolmogorovSpace Ω ℝ := hk.rkhs
  let S := rkhsToLpCLM (H_K := hk.KolmogorovSpace) μ hk.rkhs_kernel_one
  let B_K := ContinuousLinearMap.posAddSmulEquiv (c • (S.adjoint.comp S))
    (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk.rkhs_kernel_one hc) hγ
  let Φ : hk.KolmogorovSpace →L[ℝ] WithLp 2 (Lp ℝ 2 μ × hk.KolmogorovSpace) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ)
        hk.KolmogorovSpace).symm.toContinuousLinearMap.comp
      ((Real.sqrt c • S).prod (Real.sqrt γ • ContinuousLinearMap.id ℝ hk.KolmogorovSpace))
  refine TauCeti.posSemidef_of_inner_eq
    (Φ₀ := fun s ↦ Φ (B_K.symm (RKHS.kerFun hk.KolmogorovSpace s 1))) fun s t ↦ ?_
  rw [equivKernelZeroCont_symm c γ k hk μ hc hγ s t]
  exact (equivKernelZeroCont_eq_inner_phi c γ k hk μ hc hγ hk.rkhs_kernel_one t s).symm

/-- Integral operator identity for `equivKernelZeroCont`:
`kernelContCLM (equivKernelZeroCont c γ k hk μ hc hγ) μ h = kernelContCLM k μ (A⁻¹ h)`. -/
theorem kernelContCLM_equivKernelZeroCont (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) (h : Lp ℝ 2 μ) :
    kernelContCLM (equivKernelZeroCont c γ k hk μ hc hγ) μ h =
      kernelContCLM k μ ((shiftedKernelEquiv c γ k hk μ hc hγ).symm h) := by
  ext s
  have hcur : (equivKernelZeroCont c γ k hk μ hc hγ).curry s =
      shiftedKernelContInvCLM c γ k hk μ hc hγ (k.curry s) := by
    ext t; rfl
  have hsym := isSelfAdjoint_shiftedKernelEquiv_symm c γ k hk μ hc hγ
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsym
  rw [kernelContCLM_apply_eq_inner, hcur, toLp_shiftedKernelContInvCLM,
    kernelContCLM_apply_eq_inner]
  exact hsym ((k.curry s).toLp 2 μ ℝ) h

/-- The $L^2(\Omega, \mu)$ integral operator of `equivKernelZeroCont` equals
`equivKernelZeroCLM`. -/
theorem kernelLpCLM_equivKernelZeroCont (c γ : ℝ) (k : C(Ω × Ω, ℝ))
    (hk : Matrix.PosSemidef fun s t ↦ k (s, t)) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hc : 0 < c) (hγ : 0 < γ) :
    kernelLpCLM (equivKernelZeroCont c γ k hk μ hc hγ) μ =
      equivKernelZeroCLM c γ k hk μ hc hγ := by
  ext h
  rw [← toLp_kernelContCLM, kernelContCLM_equivKernelZeroCont, toLp_kernelContCLM,
    equivKernelZeroCLM_apply]

omit [SecondCountableTopology Ω] in
private lemma isClosed_range_phi {H_K : Type*} [NormedAddCommGroup H_K]
    [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {k : C(Ω × Ω, ℝ)}
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t)) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    let S := rkhsToLpCLM (H_K := H_K) μ hk_eq
    let Φ : H_K →L[ℝ] WithLp 2 (Lp ℝ 2 μ × H_K) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) H_K).symm.toContinuousLinearMap.comp
        ((Real.sqrt c • S).prod (Real.sqrt γ • ContinuousLinearMap.id ℝ H_K))
    IsClosed (LinearMap.range (Φ : H_K →ₗ[ℝ] WithLp 2 (Lp ℝ 2 μ × H_K)) :
      Set (WithLp 2 (Lp ℝ 2 μ × H_K))) ∧
    (∀ g : H_K, ‖Φ g‖ ^ 2 = c * ‖S g‖ ^ 2 + γ * ‖g‖ ^ 2) ∧
    Function.Injective Φ := by
  intro S Φ
  have hnorm_sq (g : H_K) : ‖Φ g‖ ^ 2 = c * ‖S g‖ ^ 2 + γ * ‖g‖ ^ 2 := by
    have hΦg : Φ g = WithLp.toLp 2 (Real.sqrt c • S g, Real.sqrt γ • g) := rfl
    rw [hΦg, WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.sqrt c • S g‖ ^ 2 + ‖Real.sqrt γ • g‖ ^ 2 = c * ‖S g‖ ^ 2 + γ * ‖g‖ ^ 2
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt hγ.le]
  have hanti : AntilipschitzWith (Real.sqrt γ)⁻¹.toNNReal Φ := by
    refine AddMonoidHomClass.antilipschitz_of_bound Φ fun g ↦ ?_
    have hsq : Real.sqrt γ * ‖g‖ ≤ ‖Φ g‖ := by
      refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
      rw [mul_pow, Real.sq_sqrt hγ.le, hnorm_sq]
      linarith [mul_nonneg hc.le (sq_nonneg ‖S g‖)]
    have hpos_sq : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hr : ‖g‖ ≤ (Real.sqrt γ)⁻¹ * ‖Φ g‖ := by
      rw [inv_mul_eq_div, le_div_iff₀' hpos_sq]
      exact hsq
    simpa [Real.toNNReal_coe] using hr
  refine ⟨hanti.isClosed_range Φ.uniformContinuous, hnorm_sq, hanti.injective⟩

private lemma exists_linearEquiv_equivKernelZeroCont {H_K H_R0 : Type*}
    [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    [NormedAddCommGroup H_R0] [InnerProductSpace ℝ H_R0] [CompleteSpace H_R0] [RKHS ℝ H_R0 Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr0_eq : ∀ s t, RKHS.kernel H_R0 s t 1 = equivKernelZeroCont c γ k hk μ hc hγ (s, t)) :
    ∃ U : H_R0 ≃ₗ[ℝ] H_K, (∀ u s, U u s = u s) ∧
      ∀ u : H_R0, ‖u‖ ^ 2 = c * ‖rkhsToLpCLM (H_K := H_K) μ hk_eq (U u)‖ ^ 2 + γ * ‖U u‖ ^ 2 := by
  let S := rkhsToLpCLM (H_K := H_K) μ hk_eq
  let B_K := ContinuousLinearMap.posAddSmulEquiv (c • (S.adjoint.comp S))
    (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ
  let Φ : H_K →L[ℝ] WithLp 2 (Lp ℝ 2 μ × H_K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ) H_K).symm.toContinuousLinearMap.comp
      ((Real.sqrt c • S).prod (Real.sqrt γ • ContinuousLinearMap.id ℝ H_K))
  obtain ⟨hclosed, hnorm_sq, hinj⟩ := isClosed_range_phi μ hk_eq hc hγ
  let W : Submodule ℝ (WithLp 2 (Lp ℝ 2 μ × H_K)) := LinearMap.range (Φ : H_K →ₗ[ℝ] _)
  have : IsClosed (W : Set (WithLp 2 (Lp ℝ 2 μ × H_K))) := hclosed
  have : CompleteSpace W := this.completeSpace_coe
  let Φ_range : H_K →L[ℝ] W := Φ.codRestrict W fun g ↦ ⟨g, rfl⟩
  have hΦ_ker : Φ_range.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact fun g₁ g₂ h ↦ hinj (congrArg Subtype.val h)
  have hΦ_surj : Φ_range.range = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨_, g, hg⟩ _
    exact ⟨g, Subtype.ext hg⟩
  let eΦ : H_K ≃L[ℝ] W := ContinuousLinearEquiv.ofBijective Φ_range hΦ_ker hΦ_surj
  let L : W →L[ℝ] (Ω → ℝ) := (RKHS.coeCLM (H := H_K) ℝ).comp eΦ.symm.toContinuousLinearMap
  have hL_inj : Function.Injective L :=
    (RKHS.coeCLM_injective (H := H_K) (𝕜 := ℝ)).comp eΦ.symm.injective
  let : RKHS ℝ W Ω ℝ := ⟨L, hL_inj⟩
  have hrW_eval (w : W) (s : Ω) : w s = (eΦ.symm w) s := rfl
  have hker_W (s : Ω) : RKHS.kerFun (↥W) s 1 = eΦ (B_K.symm (RKHS.kerFun H_K s 1)) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    obtain ⟨g, rfl⟩ := eΦ.surjective w
    rw [RKHS.kerFun_inner, hrW_eval, eΦ.symm_apply_apply]
    have hinner : ⟪eΦ (B_K.symm (RKHS.kerFun H_K s 1)), eΦ g⟫_ℝ =
        ⟪B_K.symm (RKHS.kerFun H_K s 1), B_K g⟫_ℝ := by
      change ⟪Φ (B_K.symm (RKHS.kerFun H_K s 1)), Φ g⟫_ℝ = _
      have hΦg (x : H_K) : Φ x = WithLp.toLp 2 (Real.sqrt c • S x, Real.sqrt γ • x) := rfl
      rw [hΦg, hΦg, WithLp.prod_inner_apply]
      simp only [real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc, Real.mul_self_sqrt hc.le, Real.mul_self_sqrt hγ.le]
      rw [ContinuousLinearMap.posAddSmulEquiv_apply, smul_apply,
        ContinuousLinearMap.comp_apply, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    rw [hinner]
    have hsym := ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm
      (c • (S.adjoint.comp S)) (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsym
    have hsym' := hsym (RKHS.kerFun H_K s 1) (B_K g)
    change ⟪B_K.symm (RKHS.kerFun H_K s 1), B_K g⟫_ℝ =
      ⟪RKHS.kerFun H_K s 1, B_K.symm (B_K g)⟫_ℝ at hsym'
    rw [hsym', B_K.symm_apply_apply, RKHS.kerFun_inner]
  have h_ker_eq : RKHS.kernel H_R0 = RKHS.kernel (↥W) := by
    ext s t
    rw [hr0_eq s t, ← RKHS.kerFun_apply (H := ↥W) t (1 : ℝ) s, hker_W t, hrW_eval,
      eΦ.symm_apply_apply, equivKernelZeroCont_eq_inner_rkhs c γ k hk μ hc hγ hk_eq s t]
    have hrhs : (B_K.symm (RKHS.kerFun H_K t 1)) s =
        ⟪RKHS.kerFun H_K s 1, B_K.symm (RKHS.kerFun H_K t 1)⟫_ℝ := by
      rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
    rw [hrhs]
    have hsym := ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm
      (c • (S.adjoint.comp S)) (isPositive_smul_adjoint_comp_rkhsToLpCLM μ hk_eq hc) hγ
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hsym
    have hsym' := hsym (RKHS.kerFun H_K s 1) (RKHS.kerFun H_K t 1)
    change ⟪B_K.symm (RKHS.kerFun H_K s 1), RKHS.kerFun H_K t 1⟫_ℝ =
      ⟪RKHS.kerFun H_K s 1, B_K.symm (RKHS.kerFun H_K t 1)⟫_ℝ at hsym'
    change ⟪RKHS.kerFun H_K t 1, B_K.symm (RKHS.kerFun H_K s 1)⟫_ℝ = _
    rw [real_inner_comm, hsym']
  let eqv : H_R0 ≃ₗᵢ[ℝ] W := RKHS.equiv h_ker_eq
  refine ⟨eqv.toLinearEquiv.trans eΦ.symm.toLinearEquiv, fun u s ↦ ?_, fun u ↦ ?_⟩
  · have hcoe := RKHS.coe_equiv h_ker_eq u
    have h1 := congrFun hcoe s
    change (eΦ.symm (eqv u)) s = u s
    rw [← hrW_eval (eqv u) s, h1]
  · have hnorm : ‖u‖ = ‖eqv u‖ := (eqv.norm_map u).symm
    rw [hnorm]
    have hg : eqv u = eΦ (eΦ.symm (eqv u)) := (eΦ.apply_symm_apply _).symm
    have hnn : ‖eqv u‖ ^ 2 = ‖Φ (eΦ.symm (eqv u))‖ ^ 2 := by
      conv_lhs => rw [hg]
      rfl
    rw [hnn, hnorm_sq]
    rfl

/-- Function-space equality between `H_K` and any RKHS `H_{R_0}` with kernel
`equivKernelZeroCont c γ k hk μ hc hγ`: they contain the exact same functions on `Ω`. -/
theorem exists_coe_eq_equivKernelZeroCont_iff {H_K H_R0 : Type*}
    [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    [NormedAddCommGroup H_R0] [InnerProductSpace ℝ H_R0] [CompleteSpace H_R0] [RKHS ℝ H_R0 Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr0_eq : ∀ s t, RKHS.kernel H_R0 s t 1 = equivKernelZeroCont c γ k hk μ hc hγ (s, t))
    (f : Ω → ℝ) :
    (∃ u : H_R0, ⇑u = f) ↔ (∃ g : H_K, ⇑g = f) := by
  obtain ⟨U, hU_coe, _⟩ := exists_linearEquiv_equivKernelZeroCont c γ k hk μ hc hγ hk_eq hr0_eq
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨U u, funext fun s ↦ (hU_coe u s).trans (congrFun hu s)⟩,
    fun ⟨g, hg⟩ ↦ ⟨U.symm g, funext fun s ↦ ?_⟩⟩
  calc (U.symm g) s = U (U.symm g) s := (hU_coe (U.symm g) s).symm
    _ = g s := by rw [U.apply_symm_apply]
    _ = f s := congrFun hg s

/-- **Baseline equivalent-kernel norm identity**: for `u : H_{R_0}` and `g : H_K` representing
the same function on `Ω`, `‖u‖ ^ 2 = c * ‖rkhsToLpCLM μ hk_eq g‖ ^ 2 + γ * ‖g‖ ^ 2`. -/
theorem norm_sq_equivKernelZeroCont_eq {H_K H_R0 : Type*}
    [NormedAddCommGroup H_K] [InnerProductSpace ℝ H_K] [CompleteSpace H_K] [RKHS ℝ H_K Ω ℝ]
    [NormedAddCommGroup H_R0] [InnerProductSpace ℝ H_R0] [CompleteSpace H_R0] [RKHS ℝ H_R0 Ω ℝ]
    (c γ : ℝ) (k : C(Ω × Ω, ℝ)) (hk : Matrix.PosSemidef fun s t ↦ k (s, t))
    (μ : Measure Ω) [IsFiniteMeasure μ] (hc : 0 < c) (hγ : 0 < γ)
    (hk_eq : ∀ s t, RKHS.kernel H_K s t 1 = k (s, t))
    (hr0_eq : ∀ s t, RKHS.kernel H_R0 s t 1 = equivKernelZeroCont c γ k hk μ hc hγ (s, t))
    {u : H_R0} {g : H_K} (hfg : ∀ s, u s = g s) :
    ‖u‖ ^ 2 = c * ‖rkhsToLpCLM (H_K := H_K) μ hk_eq g‖ ^ 2 + γ * ‖g‖ ^ 2 := by
  obtain ⟨U, hU_coe, hU_norm⟩ :=
    exists_linearEquiv_equivKernelZeroCont c γ k hk μ hc hγ hk_eq hr0_eq
  have hUg : U u = g := RKHS.ext fun s ↦ (hU_coe u s).trans (hfg s)
  rw [← hUg]
  exact hU_norm u

end ResolventAndR0

end

end

end Papers.arxiv_2608_17908
